import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s34879 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 13690830888) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 9150621008329054142554) (lf 44535120453641) (lf 44535120453641)) (node (lf 1099004218327990436) (lf 666609717644263436) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 79791760605869319544422404) (lf 3252619) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532859376786292772) (lf 8043600165833586163756) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731147) (lf 1103496267982045206) (lf 7449731147) (lf 7449731147)) (node (lf 16040911023) (lf 8191246162823429537812) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 13422362631) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091763) (lf 125358016593996) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023575) (lf 1103492972668338246) (lf 2023575) (lf 2023575)) (node (lf 16712130745) (lf 999887088542007322) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416393367) (lf 1026943869403299936) (lf 12416393367) (lf 12416393367)) (node (lf 860289795624386718) (lf 9371981919621785370682) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008927827197329612) (lf 6493992579054663139336) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3244303) (lf 936849888703545382) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1138823) (lf 3244369) (lf 1138823) (lf 1138823)) (node (lf 56628540153895) (lf 1026922976333217832) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 855758703843328008) (lf 1663051) (lf 1663051)) (node (lf 1108016365720846534) (lf 87970326315020) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 846773498580123788) (lf 7822338316140471222316) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750395977) (lf 134703463268422) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 6272631657866327261206) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 15301959780) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 126458870415456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1646745) (lf 8190984947447971807240) (lf 1646745) (lf 1646745)) (node (lf 2089087) (lf 101166479573034) (lf 2089087) (lf 2089087))) (node (node (lf 120409073868947) (lf 83567179005976) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 1144050653250650176) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862815) (lf 8191102041038283653128) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293467) (lf 101166479114282) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 1008918473160097832) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 747674512212148236) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282128667113555558440) (lf 7674521155976508391444) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 385041) (lf 1116976279532273688) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 136351656640566) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 1103512761596231716) (lf 15101206673) (lf 15101206673)) (node (lf 1859763) (lf 7674638250666331865110) (lf 1859763) (lf 1859763))) (node (node (lf 116558232961156) (lf 1144014370239397942) (lf 116558232961156) (lf 116558232961156)) (node (lf 105016045559963) (lf 1026920777310011446) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357895706) (lf 828744803935240200) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153061708313116862) (lf 936856485370658884) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 4228112407) (lf 119856968712216) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 8486484168583169130568) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321425) (lf 936849886690279432) (lf 15101321425) (lf 15101321425)) (node (lf 3162411) (lf 104465953521726) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 1144050653250650152) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 1103473178103300116) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639370194458083372) (lf 936836693356052500) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1433735) (lf 136348502523944) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 15033172032) (lf 11879702701) (lf 11879702701)) (node (lf 12544308438262509879316) (lf 104465953677374) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986798647) (lf 7674755344256643710998) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 954873081225707592) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 1026922976333267002) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321755) (lf 7674539163777948139528) (lf 6510321755) (lf 6510321755)) (node (lf 3449251) (lf 7453277329477995986980) (lf 3449251) (lf 3449251))) (node (node (lf 88521290481808) (lf 8486403077401597247512) (lf 88521290481808) (lf 88521290481808)) (node (lf 56629748359235) (lf 9150593979034708475980) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369789603) (lf 936823496263729160) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 130854232637544) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 55528088969251) (lf 15301640232) (lf 55528088969251) (lf 55528088969251)) (node (lf 57729259970569) (lf 9371981940512506298464) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029942616103) (lf 6493929530858903093260) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 900799099506311300) (lf 3449251) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292645) (lf 7379535393577343860780) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 134700913082394) (lf 14027448523) (lf 14027448523)) (node (lf 17248936145) (lf 936830093333495828) (lf 17248936145) (lf 17248936145))) (node (node (lf 11879587985) (lf 13691347020) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 119860995244116) (lf 105015777091735) (lf 105015777091735)) (node (lf 14966907031) (lf 134703731245130) (lf 14966907031) (lf 14966907031)) (node (lf 1007707) (lf 855785094605422618) (lf 1007707) (lf 1007707))) (node (node (lf 10268876937) (lf 1035953267681312868) (lf 10268876937) (lf 10268876937)) (node (lf 1144019320927797406) (lf 981894675969933376) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332690034719) (lf 7453223270889304653832) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162391) (lf 7305766428382346068006) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 109955995140136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175256455500754599946) (lf 1103496267042521096) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076870067985174806694) (lf 7010510422517748121612) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 9150593961442522431532) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502292496) (lf 16442982504) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811091) (lf 7674584207470803320854) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 16644104312) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 136354743648356) (lf 16644513974) (lf 16644513974)) (node (lf 15101239449) (lf 6493920521460625080328) (lf 15101239449) (lf 15101239449)) (node (lf 14093884496544902529086) (lf 891809493980594224) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 981886983751221386) (lf 1035911484024356888) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235375299) (lf 8412634141893413404744) (lf 15235375299) (lf 15235375299)) (node (lf 140202699612367) (lf 7231889363602151653384) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440925) (lf 891813893100847152) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128485) (lf 1035944469373550632) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 1103486371706159116) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040878283) (lf 7305604288900155785236) (lf 16040878283) (lf 16040878283))) (node (node (lf 647199) (lf 327691) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 112162668904506) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 134701315325990) (lf 5704933443) (lf 5704933443)) (node (lf 991349) (lf 936849887629803542) (lf 991349) (lf 991349))) (node (node (lf 84022336846697872777953286) (lf 981886982677020730) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 7822320307239519846454) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610379350171) (lf 7674521149379438624776) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249067233) (lf 108862389420102) (lf 17249067233) (lf 17249067233))) (node (node (lf 10805829783) (lf 136349643374616) (lf 10805829783) (lf 10805829783)) (node (lf 125907571875973) (lf 8486511190180933402696) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101305041) (lf 7453340364479616499720) (lf 15101305041) (lf 15101305041)) (node (lf 3391789) (lf 999906881764573252) (lf 3391789) (lf 3391789)))) (node (node (node (lf 581639) (lf 3228009) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 109962706092076) (lf 12550758563) (lf 12550758563)) (node (lf 990906280989769924) (lf 1103489670777962516) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13503584176538181550126) (lf 6494001592850987663380) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695919) (lf 11543085067) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 17046683712) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 134704134553680) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 936831192845123606) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 1008916276754251848) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956063) (lf 7822320309438543102010) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 765699906710355976) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 7453376408669798318116) (lf 3178761) (lf 3178761))) (node (node (lf 1008894837821472912) (lf 9371900836136794882072) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12027736546106405347334) (lf 9371972922318135263308) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1859747) (lf 720657313635139596) (lf 1859747) (lf 1859747)) (node (lf 3309887) (lf 891820485338775620) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548883) (lf 3260747) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 837769590141796392) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 1103458883646619656) (lf 110514274869385) (lf 110514274869385)) (node (lf 108203214755541699262988326) (lf 738678309214519308) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 106507) (lf 3187075) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 981879282807078956) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 134701181567012) (lf 13893198023) (lf 13893198023)) (node (lf 17181819088) (lf 7674539171474529533974) (lf 17181819088) (lf 17181819088))) (node (node (lf 1204243) (lf 14228217940) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 136353669906516) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843413) (lf 5534653800828964536328) (lf 1843413) (lf 1843413)) (node (lf 1711434936395595868) (lf 747687708834709540) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12416458905) (lf 1144039659006836836) (lf 12416458905) (lf 12416458905)) (node (lf 175926223028272) (lf 1144024264971190336) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913288357932668928030) (lf 6272640657369000624136) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293463) (lf 891803992664358950) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 139646432968744) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980291) (lf 666609718516678668) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755017) (lf 891813890684928012) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552835717) (lf 83565568262155) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 12214337590) (lf 3154468903) (lf 3154468903)) (node (lf 14027448521) (lf 134702523777060) (lf 14027448521) (lf 14027448521)) (node (lf 2023669) (lf 7674593214670058078230) (lf 2023669) (lf 2023669))) (node (node (lf 5704425491) (lf 17046683659) (lf 5704425491) (lf 5704425491)) (node (lf 16644513944) (lf 139654620758136) (lf 16644513944) (lf 16644513944)) (node (lf 15101141145) (lf 7453151213295266594824) (lf 15101141145) (lf 15101141145)) (node (lf 141304358887647) (lf 108864000491590) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 156136825372692) (lf 7527046284777389129752) (lf 156136825372692) (lf 156136825372692)) (node (lf 55530505183301) (lf 8043735289215570313288) (lf 55530505183301) (lf 55530505183301)) (node (lf 9371954918371161129118) (lf 828759097586614280) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162407) (lf 7674737344151785357360) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 10920940892388331929608) (lf 1026943867054456872) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 100344827939109294114947140) (lf 1103496267310956556) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15973761226) (lf 747685509006147604) (lf 15973761226) (lf 15973761226))) (node (node (lf 1187975) (lf 102263909990440) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 125356808634426) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 1103489672254357546) (lf 14295916691) (lf 14295916691)) (node (lf 2007269) (lf 8191210135125922136086) (lf 2007269) (lf 2007269))) (node (node (lf 10256632915856606773254) (lf 1144016569262653498) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855787295844221098) (lf 9371846809433940754486) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245001371) (lf 720660611901636616) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 828753601907441700) (lf 3162371) (lf 3162371))) (node (node (lf 12819095707) (lf 7379517368183718068248) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 9371972920119112007752) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101206689) (lf 7453367386077380771848) (lf 15101206689) (lf 15101206689)) (node (lf 3244337) (lf 936857586492899398) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3162479) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 123156845821996) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989720716) (lf 134700107366420) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1958063) (lf 792714905257377812) (lf 1958063) (lf 1958063))) (node (node (lf 3288473613) (lf 1026915282369413164) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 123158724870216) (lf 12550824099) (lf 12550824099)) (node (lf 1827027) (lf 1103489673596534846) (lf 1827027) (lf 1827027)) (node (lf 2023655) (lf 738678310154043418) (lf 2023655) (lf 2023655))) (node (node (lf 88520954929301) (lf 1144024265575612488) (lf 88520954929301) (lf 88520954929301)) (node (lf 96114251522628260181950494) (lf 9371846811632964010042) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 761941) (lf 882793497022201864) (lf 761941) (lf 761941)) (node (lf 3293449) (lf 828755801064947750) (lf 3293449) (lf 3293449))) (node (node (lf 2885984291) (lf 837764092583575592) (lf 2885984291) (lf 2885984291)) (node (lf 15503777987) (lf 9371927890719907987540) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076773038304280644) (lf 6493920523659648335884) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440961) (lf 936857581124190278) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 1144014369366392872) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455598217) (lf 1103472077786349576) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805726941383) (lf 101165808320524) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155211) (lf 3416479) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 8043681230626878980140) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 16443179168) (lf 16040714439) (lf 16040714439)) (node (lf 17181573296) (lf 891800697216483350) (lf 17181573296) (lf 17181573296))) (node (node (lf 10134659219) (lf 15033491552) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 126458467762266) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843401) (lf 6272523563778688778248) (lf 1843401) (lf 1843401)) (node (lf 2007261) (lf 792724804620124198) (lf 2007261) (lf 2007261))) (node (node (lf 6107389979) (lf 1144050654123114616) (lf 6107389979) (lf 6107389979)) (node (lf 5033746499) (lf 1035953265466703936) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862875) (lf 7231871349203642138632) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522841) (lf 8781650069469870669862) (lf 3522841) (lf 3522841)))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 1035937872303685672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 87970326421516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500738601) (lf 7674701295563557027852) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 918828891648401546) (lf 83571943931928) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449468967) (lf 119858981978166) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 1103492970386636836) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023651) (lf 7453250300183650320406) (lf 2023651) (lf 2023651))) (node (node (lf 83572884127876) (lf 918834384642424843) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909018) (lf 8486340043499488362550) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 5682272789415183171592) (lf 1794139) (lf 1794139)) (node (lf 140203773386943) (lf 130854233047150) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302559) (lf 10201071640) (lf 1302559) (lf 1302559)) (node (lf 112713432342723) (lf 9150539933640156676168) (lf 112713432342723) (lf 112713432342723)) (node (lf 1585320401457348688) (lf 855785093397463048) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309863) (lf 882809992917844030) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 11074183301) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 1117018059967332392) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724082885) (lf 1103466581033435156) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857051963562) (lf 855771900063236116) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1302667) (lf 125351036780555) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 13422362688) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569923) (lf 1103490772168654896) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 7453376400973216923670) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615985504407) (lf 126453166161984) (lf 100615985504407) (lf 100615985504407)) (node (lf 855786745484361882) (lf 9371981917422762115126) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253801626) (lf 828747002958528520) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3252619) (lf 765702103586127908) (lf 3252619) (lf 3252619))) (node (node (lf 14966841503) (lf 8486340027006813945880) (lf 14966841503) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 8412670172889455689804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6913040483) (lf 7674737322161552801800) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 111063023288394) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40134926082057) (lf 3342703) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416805) (lf 139649520484396) (lf 59926672416805) (lf 59926672416805)) (node (lf 6376005711) (lf 134702523662358) (lf 6376005711) (lf 6376005711)) (node (lf 17114718415) (lf 101165002719252) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219409) (lf 12482723851) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 139651399532616) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023647) (lf 1103496271069052996) (lf 2023647) (lf 2023647)) (node (lf 1693419988264583272) (lf 101165808435226) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 101715631349911) (lf 1035944471588290644) (lf 101715631349911) (lf 101715631349911)) (node (lf 140200551866543) (lf 9371954898024021098554) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832853197) (lf 999887087334047752) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 855785095410728998) (lf 3244301) (lf 3244301))) (node (node (lf 12013838499) (lf 12214255656) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 9150611997831264501844) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304034852) (lf 7305577262904345001996) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3547567) (lf 1071965570348154950) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 14227767336) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 9371981937213971415130) (lf 57729259986953) (lf 57729259986953)) (node (lf 134155788124324) (lf 8781316788803793485836) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 79791760605869320014209030) (lf 3375481) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11068532859376786292748) (lf 8264961094718503436332) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989319) (lf 1103503964563554326) (lf 6375989319) (lf 6375989319)) (node (lf 17114718415) (lf 891794097059708948) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715081) (lf 13422878792) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957927) (lf 126457528238156) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967005383) (lf 1103496271203270726) (lf 14967005383) (lf 14967005383)) (node (lf 17249018041) (lf 87971265839130) (lf 17249018041) (lf 17249018041))) (node (node (lf 101715631349909) (lf 1035951068658057312) (lf 101715631349909) (lf 101715631349909)) (node (lf 1144019321196298414) (lf 9372062984415078187066) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1826911) (lf 828752500516749320) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 999900283486847014) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204359) (lf 3293521) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 1035930175722176552) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 1103486371437723656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720846502) (lf 6493992581253686394892) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3020038157) (lf 3359103) (lf 3020038157) (lf 3020038157)) (node (lf 846771849111306380) (lf 9150503889449974857772) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750363153) (lf 134703731703882) (lf 53331750363153) (lf 53331750363153)) (node (lf 974931) (lf 6493992586751244533782) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 15435874311) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 136354475212896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2039961) (lf 5682263782215928414216) (lf 2039961) (lf 2039961)) (node (lf 69826975227999) (lf 891806195445710890) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 837756402512576650) (lf 900803493189976088) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13624729795) (lf 7822338331533634011208) (lf 13624729795) (lf 13624729795)) (node (lf 14967070927) (lf 747672311913824264) (lf 14967070927) (lf 14967070927)) (node (lf 3326235) (lf 855777394668585002) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128487) (lf 1026932871938015272) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551710789) (lf 1103475376589717516) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751456828358694338600) (lf 675621314945531924) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 647185) (lf 1143997877296545816) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 139650191573046) (lf 16040468655) (lf 16040468655)) (node (lf 8265082710607389065360) (lf 134702523793446) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1728691) (lf 792716004769005590) (lf 1728691) (lf 1728691))) (node (node (lf 116558434312324) (lf 102263910039610) (lf 116558434312324) (lf 116558434312324)) (node (lf 103916399648939) (lf 1035927976698970166) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584816600607743361050) (lf 7231799291609604079624) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1148553160883421374) (lf 107762877792324) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375596055) (lf 123155503644696) (lf 6375596055) (lf 6375596055)) (node (lf 125907840344261) (lf 9150566955237920948296) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321377) (lf 999900281473581064) (lf 15101321377) (lf 15101321377)) (node (lf 3195179) (lf 891820490707484740) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3457383) (lf 73735) (lf 73735)) (node (lf 12550774955) (lf 100067101294636) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301381) (lf 134702523645972) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 999887088139354132) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 136348770959400) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 15301640256) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726246480931749908) (lf 134703329247300) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114800375) (lf 8191264178321450680342) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282224791) (lf 954873077803057163) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956091) (lf 1035930175722225722) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241869909) (lf 8191047997842755108872) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 792723701350400036) (lf 3514795) (lf 3514795))) (node (node (lf 1008894837821472912) (lf 9150485864056349065240) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12027628456416746422278) (lf 9371954907919625748556) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1892579) (lf 1071931485487693832) (lf 1892579) (lf 1892579)) (node (lf 3211583) (lf 891817186803892286) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 286731) (lf 3162443) (lf 286731) (lf 286731)) (node (lf 55528357437477) (lf 15435874344) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874249) (lf 9150621013826612281444) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273252903) (lf 7305586270103599759372) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 900803497552822404) (lf 3473785) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915728511147) (lf 9371783753541599313964) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448519) (lf 1103472078994309146) (lf 14027448519) (lf 14027448519)) (node (lf 17248936113) (lf 999880488116797460) (lf 17248936113) (lf 17248936113))) (node (node (lf 14027071633) (lf 14227767303) (lf 14027071633) (lf 14027071633)) (node (lf 101717107859607) (lf 123159530176596) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577716375) (lf 134704133898320) (lf 16577716375) (lf 16577716375)) (node (lf 1007675) (lf 882806692369694746) (lf 1007675) (lf 1007675))) (node (node (lf 12416393365) (lf 1035953267949748324) (lf 12416393365) (lf 12416393365)) (node (lf 9371806279240076607646) (lf 1008916274136809536) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 69825498701903) (lf 8191093033839028895752) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211543) (lf 855775195645329446) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3424597) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 125351036977192) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416455883) (lf 1103503963624030216) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755045) (lf 765688909446594572) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95117487743109) (lf 3506559) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719399) (lf 9150611975841031946284) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502259728) (lf 134706147623022) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811059) (lf 738672809240461334) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 16643981323) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475160) (lf 139653278580836) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711852233) (lf 828743704423596040) (lf 16711852233) (lf 16711852233)) (node (lf 14093884496544902398014) (lf 96767761514544) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8043618172539877081226) (lf 1116976278524985368) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8338874188302428700867) (lf 8486421118188385828936) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612319) (lf 7453250292487068925960) (lf 140202699612319) (lf 140202699612319)) (node (lf 3490077) (lf 101166881767472) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 1144030862041055272) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 855760903269236748) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040878251) (lf 7453178241490100633620) (lf 16040878251) (lf 16040878251))) (node (node (lf 647215) (lf 1138728) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 116560715481146) (lf 12819226791) (lf 12819226791)) (node (lf 1745107) (lf 1103512761730449446) (lf 1745107) (lf 1745107)) (node (lf 958565) (lf 101165136936982) (lf 958565) (lf 958565))) (node (node (lf 10256524826167014998022) (lf 1026922976333217803) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911276699) (lf 8265042165009354391606) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733439179) (lf 8191029983444245594120) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105593) (lf 1071965573703647302) (lf 2105593) (lf 2105593))) (node (node (lf 12819112095) (lf 139648178307096) (lf 12819112095) (lf 12819112095)) (node (lf 125908377247941) (lf 9371954905720602493000) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101304993) (lf 7674701293364533772296) (lf 15101304993) (lf 15101304993)) (node (lf 3457325) (lf 107764488405060) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122439) (lf 3309929) (lf 1122439) (lf 1122439)) (node (lf 6862972516324592599178) (lf 112161729380396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 936861435992506508) (lf 1103492969312894996) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1958119) (lf 828753600833699860) (lf 1958119) (lf 1958119))) (node (node (lf 7600842271574581133446) (lf 900814488306286599) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550856883) (lf 112163608428616) (lf 12550856883) (lf 12550856883)) (node (lf 14832804037) (lf 134705074077790) (lf 14832804037) (lf 14832804037)) (node (lf 17114783975) (lf 8781587010278994346006) (lf 17114783975) (lf 17114783975))) (node (node (lf 153933305790484) (lf 1026930675532202056) (lf 153933305790484) (lf 153933305790484)) (node (lf 69823216705591) (lf 8043681238323460374586) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 792721504474628104) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 7674737337554715590692) (lf 3211529) (lf 3211529))) (node (node (lf 123156108083344) (lf 8486529178191163850776) (lf 123156108083344) (lf 123156108083344)) (node (lf 12027736546106338197510) (lf 9371981929517390020684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 936856481612562500) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3293515) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 100059853537320) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027399367) (lf 1103463281693196296) (lf 14027399367) (lf 14027399367)) (node (lf 131407143526599) (lf 747685508469276684) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 221195) (lf 3219847) (lf 221195) (lf 221195)) (node (lf 103915460059277) (lf 1144008871808335916) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 134701315784742) (lf 14966972619) (lf 14966972619)) (node (lf 17181819056) (lf 8191048005539336503318) (lf 17181819056) (lf 17181819056))) (node (node (lf 1543675923) (lf 14630838362) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 139652204838996) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745097) (lf 5682227753418909384712) (lf 1745097) (lf 1745097)) (node (lf 2105589) (lf 101166076919844) (lf 2105589) (lf 2105589))) (node (node (lf 12416393353) (lf 1117019160485757030) (lf 12416393353) (lf 12416393353)) (node (lf 21475369008) (lf 1117004865827602496) (lf 21475369008) (lf 21475369008)) (node (lf 12913288357382577569822) (lf 6494001586253917896712) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326231) (lf 8781541983078813581350) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 918844280247222312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698520779) (lf 1103463281961631756) (lf 14698520779) (lf 14698520779)) (node (lf 66527500754985) (lf 936849886958714892) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 774698310208405636) (lf 774702708119928856) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243499) (lf 109963377180726) (lf 4228243499) (lf 4228243499)) (node (lf 15101206735) (lf 1103486373316771876) (lf 15101206735) (lf 15101206735)) (node (lf 2007267) (lf 8781397859094644441110) (lf 2007267) (lf 2007267))) (node (node (lf 5704458261) (lf 17046790270) (lf 5704458261) (lf 5704458261)) (node (lf 1531963) (lf 7379535399074901999670) (lf 1531963) (lf 1531963)) (node (lf 16711950489) (lf 7674512142180183867400) (lf 16711950489) (lf 16711950489)) (node (lf 141304358887615) (lf 114361558630480) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 156136825372684) (lf 8412490000317058220056) (lf 156136825372684) (lf 156136825372684)) (node (lf 55531042054213) (lf 8265096218100487585864) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843297) (lf 7010555456314998652936) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 891809490222497840) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 10000375941) (lf 10000375941)) (node (lf 10920940892388331913224) (lf 1035951066443415592) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 100344827939109294114947084) (lf 1103503963892465676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15973761194) (lf 765699907515662356) (lf 15973761194) (lf 15973761194))) (node (node (lf 1302673) (lf 9328656424) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 126456320278586) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 1103490771766001706) (lf 1794259) (lf 1794259)) (node (lf 2007253) (lf 7453367393773962166294) (lf 2007253) (lf 2007253))) (node (node (lf 87421443301523) (lf 109960223064128) (lf 87421443301523) (lf 87421443301523)) (node (lf 855787295844221082) (lf 8412697182392592056374) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120410684874907) (lf 6125012661583527231496) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 747687705076613156) (lf 3187075) (lf 3187075))) (node (node (lf 14966579355) (lf 9371765728147973521432) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167502018) (lf 9150620998433449492552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345375905) (lf 7674728314962298044424) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309873) (lf 999907981276201030) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 125355869110316) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1103512760522489876) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 855785094202769428) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 12214919222) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 125357748158536) (lf 12550824083) (lf 12550824083)) (node (lf 1728711) (lf 1103490773108179006) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 747685509408800794) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462613) (lf 1144024265844047944) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911309487) (lf 9371864826031473524794) (lf 105015911309487) (lf 105015911309487)) (node (lf 761933) (lf 891800696276959240) (lf 761933) (lf 761933)) (node (lf 3326217) (lf 828759099599880230) (lf 3326217) (lf 3326217))) (node (node (lf 2886000675) (lf 918828887084204072) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 9150593983432754987092) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076773038304280612) (lf 828743704692031500) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473729) (lf 8781587036667273412678) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 102258876825640) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495625) (lf 1103473177297993736) (lf 13490495625) (lf 13490495625)) (node (lf 135805726941351) (lf 855771899526365196) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1269899) (lf 3441021) (lf 1269899) (lf 1269899)) (node (lf 103915460010125) (lf 8265042159511796252716) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 12349341819) (lf 16040845519) (lf 16040845519)) (node (lf 974965) (lf 936836693490270230) (lf 974965) (lf 974965))) (node (node (lf 10403094675) (lf 15033524320) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 136354072559706) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2040033) (lf 828739306377019400) (lf 2040033) (lf 2040033)) (node (lf 2007229) (lf 101166211137574) (lf 2007229) (lf 2007229))) (node (node (lf 85232590957989897410068490) (lf 10200875032) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 1144039658134208576) (lf 13356277955) (lf 13356277955)) (node (lf 17114603743) (lf 7305658325498614562824) (lf 17114603743) (lf 17114603743)) (node (lf 3195163) (lf 1071947978162110502) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 1117002666804314152) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 134700912967692) (lf 1679437) (lf 1679437)) (node (lf 57731139051561) (lf 855760901994168332) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 918828891447050372) (lf 918817895927611416) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449600047) (lf 123157516910646) (lf 7449600047) (lf 7449600047)) (node (lf 14027432081) (lf 1103496268921569316) (lf 14027432081) (lf 14027432081)) (node (lf 2023635) (lf 7674611229068567592982) (lf 2023635) (lf 2023635))) (node (node (lf 954846693886673028) (lf 981884783653765174) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957843482) (lf 9150422830154240180278) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909840411) (lf 720658412878348296) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061708850118878) (lf 891817190561988670) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 2080595991) (lf 109961363914776) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 9371900862525073948744) (lf 125907571876035) (lf 125907571876035)) (node (lf 193520556818512) (lf 882806691161735176) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326247) (lf 891817192172601406) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3506533) (lf 13221666949) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 1144039658134208552) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510062301387) (lf 134700913033236) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315693645) (lf 882793497827508244) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433739) (lf 125353654517800) (lf 1433739) (lf 1433739)) (node (lf 35737416572945) (lf 13690830912) (lf 35737416572945) (lf 35737416572945)) (node (lf 14698569875) (lf 134701986414640) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 7674737329858134196246) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671562903) (lf 139647305891904) (lf 10671562903) (lf 10671562903)) (node (lf 12685107373) (lf 9372062982216054931510) (lf 12685107373) (lf 12685107373)) (node (lf 990912328639266970) (lf 7010456377123196321800) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260675) (lf 828759099465662500) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843104918) (lf 9371783742546483036184) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172895966150788) (lf 8486457149184428113996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023779) (lf 891787499989942280) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 114361558171728) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926672416781) (lf 6863008545114027376684) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449747535) (lf 1103486372377247766) (lf 7449747535) (lf 7449747535)) (node (lf 17114718383) (lf 7305793440084505690132) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731940489) (lf 12483387450) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 116561923440716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826967) (lf 1103503967650562116) (lf 1826967) (lf 1826967)) (node (lf 1693419988264583272) (lf 855771900465889306) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805780631) (lf 1008926172627337306) (lf 10805780631) (lf 10805780631)) (node (lf 140200551866527) (lf 8486529196882861523002) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305045) (lf 87970057879560) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 882806693175001126) (lf 3326221) (lf 3326221))) (node (node (lf 15235063971) (lf 12482723880) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 9372062998708729348180) (lf 57729259987013) (lf 57729259987013)) (node (lf 125909316706469) (lf 7453151215494289850380) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178821) (lf 8191291228506517274698) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 14630469672) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 8486529217773582450784) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 6051207673089068548108) (lf 1892455) (lf 1892455))) (node (node (lf 684626317392527492) (lf 3408249) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532857727317475340) (lf 9371765739143089799212) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731143) (lf 134700241584150) (lf 7449731143) (lf 7449731143)) (node (lf 17114718383) (lf 7674755343157132083220) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456905) (lf 13422911560) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957911) (lf 136353133035596) (lf 101717107957911) (lf 101717107957911)) (node (lf 14161600663) (lf 134703462809670) (lf 14161600663) (lf 14161600663)) (node (lf 1153058410315284664) (lf 6493992588950267789338) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805780629) (lf 1117015861950873696) (lf 10805780629) (lf 10805780629)) (node (lf 1144019321196298398) (lf 918844280247222336) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 53332690034767) (lf 7010501413119470108680) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293455) (lf 101166210678822) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 1116994970222805032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175202411205714526218) (lf 1103489669972656136) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108012517094375590) (lf 738667311682322444) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5167521805) (lf 3383707) (lf 5167521805) (lf 5167521805)) (node (lf 846773498580074636) (lf 9371864818334892130348) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 101553310987325458780586000) (lf 134704134357072) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 7305649325995941199894) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 15435874315) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297241) (lf 139653010145376) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101239497) (lf 720657313366704136) (lf 15101239497) (lf 15101239497)) (node (lf 69826438225983) (lf 93469226631210) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 981871590588432522) (lf 1008889885857480728) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235342531) (lf 8043699260418551283784) (lf 15235342531) (lf 15235342531)) (node (lf 17114587355) (lf 8781397851398063046664) (lf 17114587355) (lf 17114587355)) (node (lf 3375389) (lf 7453376411968333201450) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3342687) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 1117004865827602472) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 1103478675124649996) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196222757367775272) (lf 720660612706942996) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 253963) (lf 94567328481320) (lf 253963) (lf 253963)) (node (lf 11745452199) (lf 12482773050) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1103490771497566246) (lf 1728595) (lf 1728595)) (node (lf 1108019663920054450) (lf 8781442895090918227990) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1237015) (lf 900822189384204346) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 1116992771199598646) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610379350227) (lf 7305586267904576503816) (lf 122610379350227) (lf 122610379350227)) (node (lf 17249067257) (lf 909835987118014534) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375858207) (lf 125354526933016) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342661) (lf 9371927884122838220872) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345490641) (lf 101164197412872) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244331) (lf 909834889216999492) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 3539303) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 102266124582956) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 101165002874900) (lf 114912724033677) (lf 114912724033677)) (node (lf 1648378493358686254) (lf 87970863185940) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433759) (lf 139647305891880) (lf 1433759) (lf 1433759)) (node (lf 97318457409680) (lf 15435874368) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308438262509764628) (lf 134703463465030) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130791) (lf 909809595080851478) (lf 16712130791) (lf 16712130791))) (node (node (lf 6715326495144419672198) (lf 981894678989979720) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956087) (lf 1116994970222854202) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241869901) (lf 738678308946083848) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 891813892295540772) (lf 3547567) (lf 3547567))) (node (node (lf 123156108132504) (lf 9371846792941266337816) (lf 123156108132504) (lf 123156108132504)) (node (lf 98531217785703672605851654) (lf 8486529206778466173004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 5534689831825006821388) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 936853183077679166) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548875) (lf 3195211) (lf 548875) (lf 548875)) (node (lf 88255274378863047984037892) (lf 16643981352) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614661) (lf 9371981942711529554020) (lf 114912455614661) (lf 114912455614661)) (node (lf 61029808136231) (lf 7453160222693544607756) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 900803498022609030) (lf 3506553) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390292621) (lf 900814488306450476) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 134702523695130) (lf 14966989007) (lf 14966989007)) (node (lf 16040730801) (lf 1071938082557460500) (lf 16040730801) (lf 16040730801))) (node (node (lf 14027202705) (lf 14228185172) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669479) (lf 125358553464916) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577519767) (lf 134706147213416) (lf 16577519767) (lf 16577519767)) (node (lf 1007725) (lf 101165405372442) (lf 1007725) (lf 1007725))) (node (node (lf 101715631349897) (lf 1117018061242564708) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926223028272) (lf 1026930672914726976) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701855) (lf 738665112659066888) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227927) (lf 7674737338654227218470) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3473749) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 126450682822696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893214411) (lf 134699302060040) (lf 13893214411) (lf 13893214411)) (node (lf 57731273498697) (lf 792710507210866700) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112709673787525) (lf 3539327) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228259887) (lf 9371972904725949218860) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 1103473179177041956) (lf 123709085573325) (lf 123709085573325)) (node (lf 679987) (lf 6494001593950499291158) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 16644137080) (lf 1220629) (lf 1220629)) (node (lf 136351858475160) (lf 136354877866086) (lf 136351858475160) (lf 136351858475160)) (node (lf 14295834777) (lf 7231790284410349322248) (lf 14295834777) (lf 14295834777)) (node (lf 14093884496544365527102) (lf 104465953980478) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1812111373) (lf 1143997876691861528) (lf 1812111373) (lf 1812111373)) (node (lf 1613893) (lf 9150503904843137646664) (lf 1613893) (lf 1613893)) (node (lf 17114587343) (lf 7674611221371986198536) (lf 17114587343) (lf 17114587343)) (node (lf 3522845) (lf 855780693203468336) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 1035947767908483112) (lf 57727649128457) (lf 57727649128457)) (node (lf 51132458639373) (lf 1103489670241091596) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040681643) (lf 7674539170375017906196) (lf 16040681643) (lf 16040681643))) (node (node (lf 81605370723245044590002182) (lf 100059182333963) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 119859250413626) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 134702523826218) (lf 14698586323) (lf 14698586323)) (node (lf 958549) (lf 1071957876451164182) (lf 958549) (lf 958549))) (node (node (lf 10256632912558071889926) (lf 1026922978950807610) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015911211163) (lf 8412616117599299239990) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733373595) (lf 675614717875765256) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018081) (lf 114359947558992) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966595743) (lf 6863008534118911098904) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289221) (lf 8486529204579442917448) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890896033) (lf 8191210127429340741640) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178801) (lf 1071964475802632260) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3342697) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 1103496267847827476) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2089199) (lf 7305658332095684329492) (lf 2089199) (lf 2089199))) (node (node (lf 1187857) (lf 900814492802809900) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 116561655005256) (lf 12282388643) (lf 12282388643)) (node (lf 14295802005) (lf 16443179112) (lf 14295802005) (lf 14295802005)) (node (lf 2089207) (lf 8781650060673777647638) (lf 2089207) (lf 2089207))) (node (node (lf 153933305790472) (lf 1035937874786959432) (lf 153933305790472) (lf 153933305790472)) (node (lf 69823216705567) (lf 8412616119798322495546) (lf 69823216705567) (lf 69823216705567)) (node (lf 794717) (lf 101165808287752) (lf 794717) (lf 794717)) (node (lf 3227913) (lf 8781587017975575740452) (lf 3227913) (lf 3227913))) (node (node (lf 1335331) (lf 9372062965723380514840) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 9372062994310682837068) (lf 127007486189767) (lf 127007486189767)) (node (lf 59930430971941) (lf 6124985642184786214924) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375425) (lf 7674755370644922777670) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 954863182198259752) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490512009) (lf 1103464381204840456) (lf 13490512009) (lf 13490512009)) (node (lf 131407143526567) (lf 765699906978791436) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 352267) (lf 3375485) (lf 352267) (lf 352267)) (node (lf 103915728511141) (lf 7527172396562072010796) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 134701584220202) (lf 16040714443) (lf 16040714443)) (node (lf 15973613744) (lf 747685509140365334) (lf 15973613744) (lf 15973613744))) (node (node (lf 1812111379) (lf 14630469643) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322663) (lf 123159932829786) (lf 135802505322663) (lf 135802505322663)) (node (lf 2040021) (lf 720652915320127496) (lf 2040021) (lf 2040021)) (node (lf 2105565) (lf 891802896910827556) (lf 2105565) (lf 2105565))) (node (node (lf 6789122479188201341064) (lf 1117019160754192486) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4765294659) (lf 1008922871206674496) (lf 4765294659) (lf 4765294659)) (node (lf 15101321435) (lf 828753600028393480) (lf 15101321435) (lf 15101321435)) (node (lf 3424537) (lf 8781587019075087368230) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 954873077803057192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698537163) (lf 666609718919331852) (lf 14698537163) (lf 14698537163)) (node (lf 57731273269289) (lf 101164465848332) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 918813498284261508) (lf 10201653272) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449468971) (lf 112162400469046) (lf 7449468971) (lf 7449468971)) (node (lf 14027432137) (lf 1103489671851704356) (lf 14027432137) (lf 14027432137)) (node (lf 2007251) (lf 6494019608349008805910) (lf 2007251) (lf 2007251))) (node (node (lf 5704425477) (lf 837769595577647158) (lf 5704425477) (lf 5704425477)) (node (lf 34638576050203) (lf 8264979114614571089974) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711753881) (lf 8191020976244990836744) (lf 16711753881) (lf 16711753881)) (node (lf 140204310388959) (lf 122058140024926) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1279072873453092876) (lf 100065759117336) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 55531042086981) (lf 8412670170690432434248) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348688) (lf 7305703361494888349704) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227943) (lf 8781541988576371720240) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 1117015860944044072) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 134699570495500) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15973564586) (lf 792721505279934484) (lf 15973564586) (lf 15973564586))) (node (node (lf 1433745) (lf 109960223064104) (lf 1433745) (lf 1433745)) (node (lf 26941189365801) (lf 136351925076026) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728707) (lf 1103496269324222506) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 7674728322658879438870) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834835) (lf 119856096297024) (lf 100615582834835) (lf 100615582834835)) (node (lf 855787295844155546) (lf 9371954895824997842998) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253867210) (lf 6272586614173472079880) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195139) (lf 8781397866791225835556) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 837753097870065688) (lf 12819095703) (lf 12819095703)) (node (lf 7822338331541218279556) (lf 9371981927318366765128) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746397716005126304) (lf 882780300735184904) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3359031) (lf 108864000032838) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964965) (lf 126455380754476) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465227) (lf 134700913049622) (lf 5436465227) (lf 5436465227)) (node (lf 16040911055) (lf 891813891221798932) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473609) (lf 12214255627) (lf 3288473609) (lf 3288473609)) (node (lf 837769598262853778) (lf 126457259802696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728663) (lf 134702925938750) (lf 1728663) (lf 1728663)) (node (lf 2023607) (lf 765699907918315546) (lf 2023607) (lf 2023607))) (node (node (lf 10268893333) (lf 1026932871938015243) (lf 10268893333) (lf 10268893333)) (node (lf 105015911309471) (lf 8265096210403906191418) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305051) (lf 909815094786473992) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 7305703377987562766374) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 1035922479140667432) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 9371954912317672259668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678058756990325784612) (lf 7010429357724455305228) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3506497) (lf 999907975907491910) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 125355869642884) (lf 954865381221548072) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027399305) (lf 1103475376321282056) (lf 14027399305) (lf 14027399305)) (node (lf 131407143297191) (lf 882793497290637324) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1400971) (lf 3473789) (lf 1400971) (lf 1400971)) (node (lf 846773498580123812) (lf 8412616112101741101100) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8781650092566125297862) (lf 134702926397502) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958515) (lf 87970997403670) (lf 958515) (lf 958515))) (node (node (lf 12013707411) (lf 15301640199) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 139652607492186) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843353) (lf 7010393326728413020168) (lf 1843353) (lf 1843353)) (node (lf 1810621) (lf 891803996422455334) (lf 1810621) (lf 1810621))) (node (node (lf 120407194820755) (lf 819738698689347608) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624713411) (lf 1117019159478976576) (lf 13624713411) (lf 13624713411)) (node (lf 15101321375) (lf 7453232278088559411208) (lf 15101321375) (lf 15101321375)) (node (lf 3244315) (lf 792726999885283370) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483101701) (lf 3211615) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 1144024264971190312) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 1103472078054785036) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500509225) (lf 7453376395475658784780) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 139275) (lf 1026904286984699928) (lf 139275) (lf 139275)) (node (lf 11879702699) (lf 125356540198966) (lf 11879702699) (lf 11879702699)) (node (lf 15101206729) (lf 1103503965503078436) (lf 15101206729) (lf 15101206729)) (node (lf 2023603) (lf 7305703369191469744150) (lf 2023603) (lf 2023603))) (node (node (lf 116558434312338) (lf 1026920777309929483) (lf 116558434312338) (lf 116558434312338)) (node (lf 11585104749883086422042) (lf 900819985864589366) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961290) (lf 6124994647185017716744) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153061708850118846) (lf 104464342908990) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 4228112411) (lf 112160387203096) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 8265123239698251857992) (lf 117111747289283) (lf 117111747289283)) (node (lf 193520556802128) (lf 891813890416492552) (lf 193520556802128) (lf 193520556802128)) (node (lf 3408169) (lf 936853188446388286) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221798021) (lf 3539301) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 1117019159478976552) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 87970863341588) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 891800697082265620) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695883) (lf 126452897726504) (lf 1695883) (lf 1695883)) (node (lf 11215841098488869093392) (lf 14227767360) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 104465953628222) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 8191246163922941165590) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282175639) (lf 918844284475113544) (lf 12282175639) (lf 12282175639)) (node (lf 12685099180) (lf 900822184887844922) (lf 12685099180) (lf 12685099180)) (node (lf 999919527894007962) (lf 7231817306008113594376) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3318163) (lf 7010555471708161441828) (lf 3318163) (lf 3318163))) (node (node (lf 123705863954585) (lf 1143997876692058136) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172896167501956) (lf 9150539935839179931724) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1876195) (lf 7674755336560062316552) (lf 1876195) (lf 1876195)) (node (lf 3391803) (lf 1071971072872398928) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760533807327459983364) (lf 3359091) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926403915789) (lf 819749694476828716) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214727) (lf 1103489670912180246) (lf 5302214727) (lf 5302214727)) (node (lf 17114718439) (lf 882786897804951572) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 524299) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 119860458373196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023623) (lf 134703328591940) (lf 2023623) (lf 2023623)) (node (lf 206716307161204) (lf 882793498230161434) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 101715094462601) (lf 1026940568519524363) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200551833775) (lf 9371972912422530613306) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101305037) (lf 1071944681372106760) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 891813892429758502) (lf 3162383) (lf 3162383))) (node (node (lf 11476983971) (lf 524328) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 8486511200076538052698) (lf 40136939708425) (lf 40136939708425)) (node (lf 134155788370116) (lf 7674512144379207122956) (lf 134155788370116) (lf 134155788370116)) (node (lf 3195205) (lf 1071971067906293840) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 15033172008) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 9150621011627589025888) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029942616135) (lf 6272568601973985820684) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7379382255801213173892) (lf 3424633) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532859376786243596) (lf 837764092986343468) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449862223) (lf 1103512760656707606) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452495) (lf 909808495569223700) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14026940553) (lf 13690830859) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091751) (lf 139651667968076) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577716423) (lf 1103512763877933126) (lf 16577716423) (lf 16577716423)) (node (lf 1040507) (lf 828753601236353050) (lf 1040507) (lf 1040507))) (node (node (lf 101715094446217) (lf 1117015862219309152) (lf 101715094446217) (lf 101715094446217)) (node (lf 1144019321196232862) (lf 954873077803057216) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825498701915) (lf 7305649318299359805448) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 1071957877524906022) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1144016568389681192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175256455500821782538) (lf 1103490769484300296) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1108016365720617126) (lf 828753600296828940) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5167751181) (lf 3408255) (lf 5167751181) (lf 5167751181)) (node (lf 1433647) (lf 8412670155297269645356) (lf 1433647) (lf 1433647)) (node (lf 12396576851988690042896) (lf 134705073881182) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007715) (lf 7453223278585886048278) (lf 1007715) (lf 1007715))) (node (node (lf 12013756563) (lf 15436177510) (lf 12013756563) (lf 12013756563)) (node (lf 12416630936) (lf 126459138850916) (lf 12416630936) (lf 12416630936)) (node (lf 16711950549) (lf 6124985639985762959368) (lf 16711950549) (lf 16711950549)) (node (lf 14093884496544902529118) (lf 101166882226224) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 981886983952621706) (lf 1026904284635398168) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 14161633475) (lf 8265060189303468556360) (lf 14161633475) (lf 14161633475)) (node (lf 14967070879) (lf 7010528434717234380808) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 855785096081817648) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 1026937269984591912) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710733) (lf 134702523580428) (lf 59928551710733) (lf 59928551710733)) (node (lf 13282196222757233557544) (lf 7010456383720266088468) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 385055) (lf 1105960) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 109963645616186) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 1103496269055787046) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 855785094336987158) (lf 2007157) (lf 2007157))) (node (node (lf 30238650343447) (lf 918836583665713163) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916399583387) (lf 7527172402059630149686) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610379350219) (lf 7453160220494521352200) (lf 122610379350219) (lf 122610379350219)) (node (lf 2105599) (lf 936857584882286662) (lf 2105599) (lf 2105599))) (node (node (lf 10805829787) (lf 126454038577176) (lf 10805829787) (lf 10805829787)) (node (lf 125908377215173) (lf 8412724213885960978504) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025113761) (lf 7231979435594699227144) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309867) (lf 936856486981271620) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3178857) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 11543248940) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 1103486372243030036) (lf 121510062301325) (lf 121510062301325)) (node (lf 1648386740299874350) (lf 6493992585651732906004) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1695903) (lf 11543085063) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 16643981376) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 134703731900490) (lf 14295916741) (lf 14295916741)) (node (lf 2040055) (lf 8781559988681230073878) (lf 2040055) (lf 2040055))) (node (node (lf 1253401) (lf 981894679258415176) (lf 1253401) (lf 1253401)) (node (lf 69823350956079) (lf 7527172404258653405242) (lf 69823350956079) (lf 69823350956079)) (node (lf 761947) (lf 747685508200841224) (lf 761947) (lf 761947)) (node (lf 3383707) (lf 101166076461092) (lf 3383707) (lf 3383707))) (node (node (lf 123156108132496) (lf 8412634115505134338072) (lf 123156108132496) (lf 123156108132496)) (node (lf 12027736542807803314182) (lf 9150611993433217990732) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859779) (lf 5682263784414951669772) (lf 1859779) (lf 1859779)) (node (lf 3277119) (lf 7674737355146901635140) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 17046683688) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 16442679400) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798886) (lf 7674521151578461880332) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 954857684640202796) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040730831) (lf 1103489671180615706) (lf 16040730831) (lf 16040730831)) (node (lf 17248690353) (lf 7010456384819777716246) (lf 17248690353) (lf 17248690353))) (node (node (lf 7674638256168252833928) (lf 14227767307) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642841255) (lf 126458065109076) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568218308758) (lf 5460866824533992112136) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 893021) (lf 8191210137324945391642) (lf 893021) (lf 893021))) (node (node (lf 10805780617) (lf 1144039658134208523) (lf 10805780617) (lf 10805780617)) (node (lf 21475369022) (lf 1035937872303685696) (lf 21475369022) (lf 21475369022)) (node (lf 12913153249393756454942) (lf 8781388844198808289288) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 8191246172719034187814) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 136347495432232) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221763) (lf 1103512759717183496) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731273498665) (lf 855785093665898508) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112711552868493) (lf 83571943735320) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 102266795671606) (lf 7449485359) (lf 7449485359)) (node (lf 14027448525) (lf 1103475378200330276) (lf 14027448525) (lf 14027448525)) (node (lf 111830139851395718072385586) (lf 828753600967917590) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677893651) (lf 17046757502) (lf 1677893651) (lf 1677893651)) (node (lf 136351858475160) (lf 139653412798566) (lf 136351858475160) (lf 136351858475160)) (node (lf 16711950537) (lf 7305577260705321746440) (lf 16711950537) (lf 16711950537)) (node (lf 141304358953199) (lf 107764488863812) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6241345549) (lf 94568200896536) (lf 6241345549) (lf 6241345549)) (node (lf 46734412161093) (lf 9371864833728054919240) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 8191120055436793167880) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 7453376415266868084784) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 10920940892388331929636) (lf 1117012562409111592) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 59928551661581) (lf 1103490769752735756) (lf 59928551661581) (lf 59928551661581)) (node (lf 15235375275) (lf 738678309751390228) (lf 15235375275) (lf 15235375275))) (node (node (lf 1187979) (lf 100064886702120) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 123157785346106) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 101166479269930) (lf 14295916739) (lf 14295916739)) (node (lf 2040053) (lf 7674701301061115166742) (lf 2040053) (lf 2040053))) (node (node (lf 10256632915856673923078) (lf 1035930178205564986) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 102816351084699) (lf 8486403093894271664182) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 8781325793804024987656) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105569) (lf 6494001601647080685604) (lf 2105569) (lf 2105569))) (node (node (lf 10671579287) (lf 819738699360550936) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 9150611991234194735176) (lf 125907840311429) (lf 125907840311429)) (node (lf 17248821457) (lf 7305793433487435923464) (lf 17248821457) (lf 17248821457)) (node (lf 3211569) (lf 909835988728627270) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3309933) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 119858310889516) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 1103503964429336596) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1958095) (lf 747678908983590932) (lf 1958095) (lf 1958095))) (node (node (lf 1140957193) (lf 1026915279751708683) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 119860189937736) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 12349038696) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 1071939182069088278) (lf 17114783927) (lf 17114783927))) (node (node (lf 153933305774088) (lf 1117002668079775816) (lf 153933305774088) (lf 153933305774088)) (node (lf 96111964126363120197550110) (lf 8486403096093294919738) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241820749) (lf 855771899257929736) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 1071946878650482724) (lf 3260681) (lf 3260681))) (node (node (lf 2617548835) (lf 11543085096) (lf 2617548835) (lf 2617548835)) (node (lf 15503794375) (lf 8265123246295321624660) (lf 15503794375) (lf 15503794375)) (node (lf 57731139018789) (lf 6272559594774731063308) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 8191264204709729747014) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 1035927976698888232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399365) (lf 134700912934920) (lf 14027399365) (lf 14027399365)) (node (lf 127008828350631) (lf 792721504743063564) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 614411) (lf 3391869) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 7822320301741961707564) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 134701986873392) (lf 14966972615) (lf 14966972615)) (node (lf 140753461969072) (lf 101165808402454) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1812127763) (lf 14630871130) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 125358956118106) (lf 135802505322647) (lf 135802505322647)) (node (lf 1745049) (lf 6124949611188743929864) (lf 1745049) (lf 1745049)) (node (lf 2105533) (lf 90170691747876) (lf 2105533) (lf 2105533))) (node (node (lf 1269787) (lf 1144040758518464614) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 1144037459110920256) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195727) (lf 7010510420318724866056) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490073) (lf 999890383721447462) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 1026930672914726952) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698504387) (lf 1103464381473275916) (lf 14698504387) (lf 14698504387)) (node (lf 66527500738633) (lf 7305766414088694906892) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046280383705464964) (lf 10201686040) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 116560447045686) (lf 4228243495) (lf 4228243495)) (node (lf 15101206733) (lf 1103490771363348516) (lf 15101206733) (lf 15101206733)) (node (lf 2007219) (lf 7305676347593705472022) (lf 2007219) (lf 2007219))) (node (node (lf 117108257235077) (lf 100064886784054) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532957909034) (lf 8412553067204515938358) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1117015867118911640) (lf 666607518621007880) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 140204310388927) (lf 12349341800) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 156136825323532) (lf 102264782405656) (lf 156136825323532) (lf 156136825323532)) (node (lf 97926681079912863791333380) (lf 8486457146985404858440) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556818524) (lf 792708308187611144) (lf 193520556818524) (lf 193520556818524)) (node (lf 3260711) (lf 1071953475720249392) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 1035953265466703912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114897932) (lf 1103464382010146836) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15168258218) (lf 101165808386068) (lf 15168258218) (lf 15168258218))) (node (node (lf 1695889) (lf 109960491499560) (lf 1695889) (lf 1695889)) (node (lf 35737416622121) (lf 139650460008506) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728659) (lf 134702523875376) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 8781532967083465801750) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893331) (lf 125353654517824) (lf 10268893331) (lf 10268893331)) (node (lf 846779546229620890) (lf 9371972910223507357750) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253867162) (lf 6493947543058389352456) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227907) (lf 6494019616045590200356) (lf 3227907) (lf 3227907))) (node (node (lf 14966579351) (lf 7379535382582227583000) (lf 14966579351) (lf 14966579351)) (node (lf 8412634141899923931268) (lf 8265096220299510841420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859683) (lf 8781532959386884407304) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 1071965575314260038) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852274697) (lf 3309935) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055082509) (lf 136350985551916) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 1103472078725873686) (lf 5436465223) (lf 5436465223)) (node (lf 16040911023) (lf 936849887495585812) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957257) (lf 12214951990) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 136352864600136) (lf 1499191) (lf 1499191)) (node (lf 1827015) (lf 1103490773510832196) (lf 1827015) (lf 1827015)) (node (lf 2039929) (lf 792721505682587674) (lf 2039929) (lf 2039929))) (node (node (lf 88520954929289) (lf 1026937269984591883) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200551866551) (lf 8265123232001670463546) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832853205) (lf 936836692550746120) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 792724800862027814) (lf 3195149) (lf 3195149))) (node (node (lf 11476967587) (lf 1116987273641295912) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8486529211176512684116) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 7231790286609372577804) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522881) (lf 8781650087062056714310) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1008908577555300392) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 134702523547656) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 135805189808295) (lf 891800696545394700) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1663115) (lf 3506557) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 9371846803936382615596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 134703329050692) (lf 1712209) (lf 1712209)) (node (lf 1007735) (lf 1071944682311630870) (lf 1007735) (lf 1007735))) (node (node (lf 14161191059) (lf 15301640203) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 125359358771296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040009) (lf 7453115184498247565320) (lf 2040009) (lf 2040009)) (node (lf 140753864720572) (lf 91270203375654) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 120409073901723) (lf 837753097467265048) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161584323) (lf 1144040757645852736) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862863) (lf 7674593206973476683784) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277083) (lf 891813892698193962) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3244383) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 954875276826345512) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162635) (lf 1103473177566429196) (lf 59928820162635) (lf 59928820162635)) (node (lf 13282196222757368004680) (lf 5682272796012252938260) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 253969) (lf 1035911486239457304) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 126456051843126) (lf 11879702695) (lf 11879702695)) (node (lf 14027399313) (lf 134701181108260) (lf 14027399313) (lf 14027399313)) (node (lf 1859795) (lf 7453277321781414592534) (lf 1859795) (lf 1859795))) (node (node (lf 954846693886673028) (lf 1035927979182309430) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559979) (lf 1008906378532094006) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357961242) (lf 6272568599774962565128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153061708849987774) (lf 891820489096872004) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 6375596059) (lf 116558433779736) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 8412697192288196706376) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212113) (lf 909828288926007304) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522857) (lf 999903583229689918) (lf 3522857) (lf 3522857)))) (node (node (node (lf 7231862348606289805445) (lf 3359079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102815948431523) (lf 1144040757645852712) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849541) (lf 1103472078591655956) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315497005) (lf 909815095591780372) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302663) (lf 126453166161960) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681310224) (lf 14630469696) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12544308438262509879364) (lf 134702926594110) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8523800631) (lf 8781541974282720559126) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546515) (lf 954873077803057159) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 1008908577555349562) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 7453178234893030866952) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 7305703376888051138596) (lf 3350935) (lf 3350935))) (node (node (lf 123705863905425) (lf 8265042148516679974936) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630279) (lf 8412724216084984234060) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 8191264170624869285896) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 122058139566174) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605864921497911300) (lf 3539315) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068262641749675245580) (lf 7379517379178834346028) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989323) (lf 1103492969447112726) (lf 6375989323) (lf 6375989323)) (node (lf 16040911055) (lf 7674737328758622568468) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 1138752) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 123158993305676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1630359) (lf 1103512763743715396) (lf 1630359) (lf 1630359)) (node (lf 206716307144808) (lf 891800697484918810) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 10268893321) (lf 1117012563684425818) (lf 10268893321) (lf 10268893321)) (node (lf 140200551833759) (lf 9150620990736868098106) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 909828290939273254) (lf 3211535) (lf 3211535))) (node (node (lf 12013854883) (lf 13422362664) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874311) (lf 9371954915616207143002) (lf 57729796874311) (lf 57729796874311)) (node (lf 134155788370084) (lf 8191020978444014092300) (lf 134155788370084) (lf 134155788370084)) (node (lf 3162439) (lf 1071978764487688286) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p34879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c84f5175873210a2867d0cf019945ce15890a8a2e32004406c893101945be04e82bd01d545b608481e0a2d7018c066877d11221da403f8005043945a617180eaa2cf04240f1516580de0afc0755163893e1a628b0c4070949457e25b8698a2b306f40499158a2bb035c07482e4a2b70be43dc5159822e455e17c90d0a2ab10ec2535153807202a23c2c0cd0f0a210c43b8668a2a31db43e2513781ea11f489b514d88ea018c1cc914ca29f018c8a6c40107c9452e07a84830c1644da3c0c78101994526448881d094d451e07f8698a28b018c20083e8a28712ec07547818f021db403f47878f0e03328a0c7250b2544fe3928370a27b034c07282e4a277059c0f251398eda208289bc24d08061d660318758a26b1df4066421d843a089a508c363142144ce0c58138a263018c11e803d00f544be19a836ea25b1db43e850db80c600fc204807ca1631c9433447b980c6436c42187b9044a003c00290b0a1b7018c3b8879121b5433e867822a8fcf21d43f3512b84da0b923e3c8430f8d40f602c903ca25307dc15048098fd620223afc75f0199449e0fb82128eff1dfc066512585861a42891d10d0725432e0fa90caa243060c198511f8eda1de288ec1170291095e19a8256a14301bc850511b83a242ea88cc09504ad44163649104a22f0b641c9511586c60e32889c8a70fbb22643ee5111904a1fac3bd510f81fe0a5c17250b3813203fc14b90b2a21b221c3f846fb8df6442e38888851132225a884c17b0a1d1bf636486fc8ec71d8c41750a1857e4282883d05f0b6d441636b86fa906b226441a51038f1a1f12841c2d30cc61a4a3edd0830fb5221e4448886a2031e1406650ff8d921b5c37ec6fd098e158c44284e11053226441450fd896e1a5a87dc1d1071543e620b8698a1ef18ac80b50f585d20dac19c48a3914a228c8464085820605dc04250f3891e03aa878c49b0b6142f603681d5061205923e1c0cd217a1f0a3e0c8910f8143be44087b48edb22043b650e780ce0904873414b80ca052a868c06521a143b645287daa1d7042c874c5d103d11f3e3e187cf05b9439e01d807a8eef224c3bb50dfa14e0b7286ac8930f85433e86a87b48f63019c86f475f8efa22443ba475d901203343af87868ea71ec43dc87530eba1da440390ce90071e040664759819a1df43c087530eb21da440190cfa19e01fa872c0cd07ca1e04871c881100543863dc8843100d437e0f98226a1bb0e641f550db80f6000c0a447cf91261f3a86cc09f21af122407550d3a1a603323c6c8810f1943564408780a1a71e0c8228148a1a303343c087590f1a05423e9c75d0fa5433e00383e48f1322443c450b780ca42da866c07b214b03348528768a1970b2c037830704611e7e43a879ea1930b1c1c350ada15a1ec2863c1bb02914316165831ea18722443d850c180d602123cdc8930f351ffe44887fea17f03343cd90bd91261dfa85dc2c1070d42e60e58386a16f045c85ac0cd0f021d643c6814aa16701540594119823205923c7c78f10ea1eda858c14900f642be3c490ad91221da2855c75d0f7108763dc80cd0eba1e1210ac215003a08720d3c09b034d42a60f98224a14f03343e690a591221df2851c06f059642860fa8230811701ac045509f89da04fa84ec06f059607d4119509b81a603541c350998dae1ca484bd00d0df1225600f80330425106602884188ecf1ca44518767070b225438841ab813606aa1c1c38501ca0e0a3ecc7470ce61cf23b2c7650fb142560ff82010d891d8e3b1888ca12715b42db50918db218c437c508f833206c2846c6d720f141a683487daa1170b4c1c650898216079a83dc7110b7241ec44b5087909a1d8c3fa838ea10b40fc01a472b8dbe1caa841c7670fda0e3a840c38f05fa41fe3f687d5914a1f5283ec82920f7226442450798e0e1caa83bc49f0d2141d636486fca0e715e438f50718f5220ae444882a906720cc45287a4a0df1b8c39e506d82de1e5e3b18796a0d722944195069914a220a833c10905c91d863b087d705f94196163826aa0c715e42198468a0c316d482fc8871112212a82ec7450e09416e36f836505f5416600d803107a9415e0fc81f706ad41560fb828f04d5140e28485030255414e03581050109414608e81388b9b0e8c2e6504f827200bc10c504d86b60d5a825c0d701ce078a824c0710de20fd2823c805208b21d43c7504381ba038c01a50418e22215c444889aa07f07e40fd86c4a07b060c09c503b832214da81cc17703c140de3488699058640d624d80eaa06715f423650318b0e16e2817c103039205dc0f1502d820601ac0c68084a057040c035818f0836021a814c1850a6d409e2be847083d7034406f81e683cb07ac06981e48ba701ac08280888b9b027c24884388b8b174c2e6871e8b7f17142df871ea03f027c1ce901ea04b122c038840d07360fd220cc06b020e10640445023839a171c24685b0a04301ac0838419010d407e22c848908714076388838d112e22643f7501b8a7a1c4441988a5112940660fe826aa02f1b2437d85f3110a215644c8854a02b1c443e5887b1139404e2be871ea0231874800500f8ac214fa806c88320172294451500982520692803c6c90c7a1bfa802c6c90db61bf2268c4cf09a200d2801c70b05d20d8419b500183fa0b1411c424f8442093a37cc6c90df1) (ReplayFast.packedGroup 6 0x3fba915c6130c321b128e1c109238548a607281e0a44f20241f1518f812a0acc19a918ea44b15f423452238806182c04090ada15a089a88ec2f9223a1e3c1125221a2c20f5290fc48b07e948768568224a43701b40ea80eaa4330b0417252178dda1d242cd873ea42b41fc1c652138d061cea908c66f0ca942f60be90bd00364302907c5dd0bf948363368654a3a30ac40f9809500ce4742905c17d20a5464e0369192a4131a3c38f520781d2130a902c5c703cd480e0ec8380a40315fc38f51ff87120bac1ab51fd858207648c2503583b240d28fdc5e30cad47e61ca83e2a3ef19bc07551f580ba0f528d4c1d500da46a28f9d16107b147c615586090cc940d61679034a3df177432b4fcf89fe3f3a8f6c41b011547ae0198218802b052c8228014a3d3122c26151e785361c7a8f2c39b07a9478e42787870ed2202403f91e1800e0f8a8efc7170d311abe3f086aea3bb46bc12d51db8e720e228e8d10121561f1c8e851d990ea199a8e0d1c10701475e3e291d58376045c19051d3804a084a3e7c2710f9d4746112825b05ee46ba8e7d03f043547368569172a3971db403f51c989320e6c1fa51c78d9e0caa8e2c04f2181470e0b381e0a3830b3c39d51bf8c1646f61ca83e4a37709b405951b98dda1cea8dbc1bb022e052a8dac4bd0d3146ce24c80ea8e670b3c3998386a3631ce416783888f9f0aa43e745f7a08217da8d7c333070146760808465016d46561cd83d8a30f0aa40f887cf8f9e09628bfc71122eb1fdc1c7516187420e7c3625159837e213a8a9c2cf0e660e228a7c7490dda166c39d514b8216130a8a0c4511036225a89bc7b7208a054289ac101016543d637a83228fc743543f150e18dea0c6a190c78d02a10c6618c86bd0641437611590e107c9433e08b8150a163121c858475f81221d7a10ec0670439426603390cea09f03e48bf500f812e44da452c2ab22951d4e03487529143019c8ce4257812a095a44fc0f722c1227604b91749137121c8a04899856e4562449c47f21b9224602c904e911301c48c3488188ee453a43fc09122a521ee38590f490f31c1c84c472b8e0e1caa03fc06300fd01ee031807a8103018c040407d80c601f2041c0630105150638485408a7b1c2429e45f58d9617d22fbc6cb0bed08960338224815302440544259812a09620cdc09303350f9e03483e687cb01a41f24425812e10921f1c06907c50fae03483ea87d301a41f4422980ce08a2116c0670459089e03382268457019c115415180ca05420a6c0650299053e032814e829301940a44423812e108a213c097084d139636684e489c71b3427144e18d9a138212dc09504b510a604b84288e4f1c1c39343378e160cda2a1c7090a8514fe384853e90ef1c24807433d8e160cf219dc70b06750ce638583388dff1b2437f44df8d9a137a394c7070e511cb6383872c8bf31b2c2fc45f18d9617c22f9c6cb0be521c60bc919490c3222443047d791121f5a3cac8890f29215e444885690db226443f48179132205a3e4c8990f911e9e44c87a68eaf22043ab4869910221a2427c89122691d4644887509017224443847f99122202a3fbc7f90fed1f863fc87e08f7f1fe43df47ad8ff21eb23ccc7f90f312136427884c9073213c41c482f909e20ba40dc84f10351eae42787aa90c721ec431481990f6206242cc87b10b11d6e452875a90bf229442f47eb8fd621e2422c7eb10d9210e3f58844904b1fac41246619086198243ac84310ed21ae421886a908321d4420475591261d523fec8930ff91ebe44987ae8e2322843884897913e1c4243fc8970e2121f644e871090df226c38846af90fe1aba3adc87d0d5d19864378660802b1d6c00a47578eae00523aac75500291d463a8801486df0cd40de82b306dd45ce0339172a18f045c03290c6a35b03ec02590c0a0cb0274832505d8d9e4172828c05920a1415604e90548873027c21c40bb813202ea05bc099016d17fe36885fea02301bc808423180de08c211cc06f047108d60378234846701bc119423780de08da135c09d04d5406604e901887eb01c41fa416580da0592043c06b010d0236035808c816b026405a40b3813202ca05cc099017117f636885fc8c071b4430146018da21802277c6d309dd022603580888e0b1b3c3825009813640220d2c09b0349068e04d81a28353026c0d445d3809e174a815c051205540060379000a3571d2438f51a9859e43ca8d3c06d039205e40b241719a6206b468f4119839201b40b88118a34b179c01a47cb90f61f2a873c0f521cd468e0e481e0810b01b40e48177010944760de806705f244728d0c5d103c91f963c687e4a33f16c4897c4d30ab542a633687418e8e1d023f4c8430fd11ed615b8067037a44bc3da90a8a33b0adc0de833521520dc43dac7b511021f9240ac7eb1029414e0279052a337123c236519980620f6a8cbc09b03a646128cac06f03920c2c0b25193839203aa8c8c03307b543960fa82188f070ffc87240cd819a1e0c43a88410b1d463e3e1825aa0430144810518d80d6013c044518b81fa07828c4c783019940b6027902ca30f043424580eaa30b04348c1c48d01d51d7e3af80a8a3030cd449a895106ca250a042c165003602128bfc401094d45f624c850ea2f7025486851498ffe1da23bec0cd22921df28bcc79b100145de1678386a13f)) (q (ReplayFast.packedGroup 6 0x200a9bcd09504614dde212866510ea204a9bac53b033544fe0e282bb227d433e0dd90cea6e701940e19100a6e313541d486c4a6df0ac4116536d83820542215c579085648da9b5c0fb01114da63f58664a64b4c94332536787a201643005365a4d61bfa9b1c9c502662c32486c13312194d8644288550be120ce41981b2a6bf19cc375873aa6bb1b6437c535b89964d6637a86c4a6ab196c9aa535789a615541ee850ea6ab0ec431b85f0a6a7072c96d535187664a9a959c5dd23de4acc328534f886611ba9a6c5db0bf94ab62ff85fd00ba4ab29a5c5dd04ba194a22bc87d1032115a9a4c5610b0e14f29a3c3bb079200d28ccc01b23310a1e32e820b05b20a1a9a2c365071d4d0e02b80baa3f7027c04e91faa68336547bd83fd1ef94cfe2ed83ef0c4942b6856807ea67b1b242b69256a6771b9c38247d98dd61f6299cc20b0bf14cde06d9335805608c2999d2dd0b6d38562be8e14a66320bc26f532f8cc61ca2996c66b0d254cae4479074a653026400c809d00560864151532781320274150478589021e12992c8752201262e4c588db0c56237a4c5c6330c72262a717c173066a38ba729c8cb0416248270ac09f013212dc2364173813a05cc70a81ad1ca5385604c809d1c294c8e26384e09de7027c04d85771de54c8645b813312213bd67288d25048a3992779c4cd0ab5386e01c807a8233046401480d902ca148c496495b81363bca4a0d241054524de43e88590be105ce04e809b1de904660b981191c36256c4a08363126d256e1b0836b12b5386e70d817306be1c5437684fb0e7d491e23e9246a63f176c36252ab85463bee00c802b043124ee385886c8ec3027c04e920c82e723dc06c80db070204640148165019e027c3b0893b2462079c71781731e5938be04c809b12ab255477d47618db60ba40a287609c37046401480d902ca060470d817b2555386e840893a92ab39640d68e1a9277046449d81451c5e255298ec7df05f94aae0cc931c8fbf1d94447476183320ce43b087dea4f7161c29f5081813e026c8974f09807201f488f887e9c5f1b6c1748361210104660ba811892a349ec4374943a556137a49ac66d0d2d05d601480d90302059208cc02901b205940ba8943126a036406d8381019e026404d811903ce485c4a883651e1238bc0d68e7282eb4c7404c8e19035a05d472b531d81363be298dc2c503fa08ca98cc409049617bc51b50afa15e0522523c2bf262128d65238a3f076228d2101c203040a1b1298bc835262b21242db5313812a0aa4880531183ea08ca987c47d07320fac8b884288ea3019c0f78750a61b12041cc860d07d54c2e30683e8a61309347c25307856e0714401530581e23452981c1cb03923b3a980c1d1069a068a97fc6dd0e514bf608492fb839603aa97cc10925ef073407552f5857a0a24979c1f704d5471608191c49147228c44152f180ba47ca977d2db01d6026c1ab52ed888210f46fb52eb865e072c28d81e8a5d3042c07e8dfca487490c1f452e789ee0e9439d861307e94b9617b8191064d4b8e02c813ea5c30b041c052dfa272129a96ec84d112d4b6e04e82c701d54b6608981171bcd4b5e3f7838ea16b019485a52d584e207cc88c52d380ba00d2968c1f104e64462967c7490e754b36081818f010d4b2e15481f104de0962964c4850c0e0f921eec49107b94b1e0e8834d058e0e02962c34d20c94b0e2b485b51092212c414888709ca13841fd86a30df14b06288851907a902de07f80b6a57f402c39352bd8bb217ca95dc57b0e3d4ae637492b78e961c120a1c11b034504f60a1801b02794ad61638388a5670b2482a43dd87460fd21e9c3d3003e0f72958c74b0e3d4abe08080b6a55b0e741ea52ab905e225a954c5870ac216da953c82910aa17c435484dea54b15bc1da8454a547133427752a186c60cea94fc3cb09dd4a760ae929b8dea143a94cc6f506390e7e35f85ff0bfa01741cf83d4a52f10cc91852958e9e1c7a949c6f502ba0c72948c26320994a3e2c18556a51b1774328528b8af210cc2aa52898f56225a943c5df0bf94a1682f9074a507178401a52818e2e1a4293fc5870a8149f6417888d20e949ee41584e0a4f31b5c83a52779092212c414888709c21a8c83a52758bc2177c01a52738d4a41d2938c4d30aad45a61709168a4df0d6c38f524f8ac6493a936c67b01d549ae886838ea4d31bb439f526786be0e3a932d0ed0f49498e3598652a4c3098c329525f84c60d4292ec49f24b719b434852598cda1cf292bd10b20e949562b68093012206ca929c88720e9494624684c101d5493e2638542a1f70b1c1a690faa49b019c40390e32156200c0058226a497025c240884ea493026407e80ea9e1f006c1094ed18af2156a749c05701690dc619a83709d1f3a3c0dd8ed09d1f3a4c74781c31e1d3a4e0e081bd038a3a4a902c10b24093b460df81bd1da1491e1cc8403248b0f94921d14900fd460e0e6810b2305411e0328893208e05423bac7890ee949063688218a47f00fc07a824d081201fa91ec5e30ca148ee01f83fd07ca452403e5239809602d291bc5a309a6155291ac1cf0242068a919c1c105f20522918c4d30aea16542aa522f838e068a916c0f30086112405451a58346069c0948554a30f09bc8c34ffb883a02327f7c5e923493fb67f7847909063fb27f7cffb08ee) (ReplayFast.packedGroup 6 0x10ec2544989931239d23b1c7630dfd260673a8981131201c42e88e5c930339d44c48e771f32260273bc0710322397273ac0711cee4fc473a83f71cee222c73f806b004e005c1ea84591b7e10ec6e2839900d601bc6ca848301be0184011860b1126200440684230a7214ec0d28d589cff222c2418e7507ee009c00b8e7707aa119422c806f00da018420193d71fb23b2c7c28e35012e070c0778eff1f564fb40b38e7e9dff01bc7c2806d1d96009c00b83d508b23f64030868d1fc23fdc15c930d02ce264a73bc06b00e213b49ed8d2a9ceb01c40358eff09da34ac73a84011ced3bfe03593f31dfe37042018fda9dff4fcc03584011dfe34aa9f9c07127e33bfc73a53ef8d861af428753ed81ea0904155884f216a1da4001807aa7d707cc10e47b185621ec29f4c25520054f9e17b8388a7cb228c88253df888a108a9cec0d1002e02d29c9c23b27254c8e01380170da61b441ec52c38ac64c8a45fc18b2585222e4458e6d117d4b0e2888ff69d173ccc2008f309d033cfc2008f409cff13b47fb498989da2622736c5111dfd26260c58ff6930b13b40c5813a9117222c48c49839b8a0fec6dd49799cfe01c403589831a5d22fe4bc807100d634bc45f8e7f1307102c741498180e2397245fc88b12f201c47408e830b8219144c28631117d25e64bc840108063a2473c8e8b0b824f7a4bcc9790a3619124bcc06b00de349c69a888b12f214744c28d370c1622fe31b8983117e26024bcc06b131217044bc498980d626244bcd3bb1a65222e03585b3111639b432292c31a6634d44c4806b00de349c69a80711a5e16cc32283f7004e005c28b84f91a6e0fec3058d2d07b24e744bc4993900a438c82288030012052a4c4c3f701c60344261843b00d614dc2bf929f099613bc22c8d3100d601bc69380711a5e34dc8b8860b1312264a961c5b31cda01c403592c3279236f26e9c3fb1ba54f8e87183eaa5874f0c736806b031637141fb806b1cda222c0378d950c8a009c00b83fb0c1636ec27683d9117e25e64c992c312f136de2ed85fe931318c431b89889b4736dc6d153e183160cc29e4c18b278546ee15b915a9cdb39b48dd83f727c24f8c204864500e24f240c58f991e7d4f8e038818b1f323d229f0ce6d23760ff420193e103163e647a153e19cda46ec1fb8645279139b68dd8e6d08064f7e9ee8e64a2e30e6423e80e301be181431385b10a7245c41f54e6d87ee1914038806f004e005c7368e830812091473d93df11ba22fc1ec85171f3239729efc63111c14f760c88f98a37701c48dd93db9cea4f5e2018e78a3770fdc3228071237614dc27693cda79a10241fe8fd4a79b3f0c2018fcaa7970ff47e351bb8a2e3bfe01180170281222e038806b279a222c6de840b1fa9230e8dd82dc91833e7c1388fa891773bfc0d68e1e91174f2c20393cd07ee1914038888b02ce22ec7cc93c91e7d22f6368871e9177222c0b393cb279a037c06881e3115f01c40368e9902d23972445d3cb279a222c205807103223d22445c40708164f3425083f70c8a01c446088bb0dfe2214445888310aa218c80588af118622f294fc4cb0afe4a7a461cfe9079614da45fc6f1273922be45788bf27ae198c33988c327b31b5c39348af8db2176430885f5047a22ba9ebc07100de4f5637885e30c514f4e2198650a7a31bfc44693cf909a424a9e6c40107fe01ac6e284012797037c06893c727694f260c584ed0a6d189e3758626a78f06440f45171a2e2108a9e2c36321194f0e011801702714f061cc8422a16f06ec85b53bf9a4a4ee668a81ad1aa144de06f80d102ce44da9d9d12d1b79191632293b30a3e4ee29dec07100d636f41ff8dc4a77701c403593baa773037c068816703d2240c9dc93b4a77734dc1ff8d2ea48b004c00292449a8b01c4036806b1a9a0ffc6a253b980e2102c9dbc4011e914ed6038806b1af60ffc6b953b38a46037c06881e90a2a22bc0118017027e4e949d153398e964cea91dc65d267144de0f18960a25b10042038fc29f2f1da43ff83e2844744c43b48223109d3a561ca923a92d344b416e496180da24340358d6c921b395c0b48e968c8b4ecc0b3851f1f321454038806f00da243432281691d323a747cb8e948c8b4ecc28f851502ce3e647fb890d0dee01c40378e5d1ca24e8c732840312c225a42b485bb109221444a9860b0c8a20a43fb884509ca0e4c3b9923e921b059c7fb8f9900d624346924fffa26e08b27fbc023002e04fa7fac1691d913e6606f80d103d13e5e201824511a93e3e7fa8f971f1e181c7cc4ff59ffe3fd43048ff69fff182c3068ffea767148c45a52bfa57e211a9d8c38d275f1fdc4564db7847636da313c07100de19cc31353ad88063ba26c0c2431b014eae6b382431ad54ea69c38d7a9e3309141268f18a74f0a2417253a5921a22d29d1c06f00d63bd2694ce711a520914734505d8dc641729d0c241047a3d6a9cfc01307d54e76038806f2737176c31249418e3625029ccd0c1003a08c29cbc76f100a10041f1800700f94e56326864f0c414e4e155821c8ea71d4c113507fa0fe0e3a9c8c2eb06b60d4a9c7c1ef271b0ae411351cb894a472c410538b809603ec04351ed80a247b2821d04307e94e2624c83f4a70f3cac1208f1ea70b1d1c90953838bc618829c0c46126ff0e7421c537d8dde1cf29bdc2af01e2))) (q (q (ReplayFast.packedGroup 6 0x18343a950e789360b2407550978d7a0d42847c8870df13fde0fa82309feb0bac18d4fe98c5e082c32e92bc9fcf0afc11b47bd90aa1ef27f0c02f003608627ccc30304693cf60fa8234845349141144f3b8d821892792c5dd0bfd3c7607a87528173040405c4753a48a1d4a78ac49b03b21ce42d84eff83e64dba74ec3611cb13a662d292709d1b01640a04e89880239d2743c6f30bb61882519c3b5076628ca741c78f029d03ee07d9238842f07dc10b49ed93da01e45304e7f899a155a73ec1d3028539ee2b3908e9cef1b5c84b87269c43012420285ef076d35f624985510b6135d637886209ad707d411c4d6984c60a726a2c2bf046534ee02b80b29a5b438c1f14d158cb617c24c1c6d90bb24d8437c48af8cb6405a0f5c60d2719009e036806b004e07ac45780df01a2260c68a93c71a753456201806d1a2a39dc74e4d15880201b406f80d1278e3a6a4c1c027115e260c68a84030ba201b474e4d1593061744036806b004e34ea4c1c027130601b40358d451a91260e457802700da10049d6488b8afe13ba3a8c563098e137a013c02703d60cc40138515274a222a063c727201a41d2030c1ef2725009e457888b03d6031c6968e211cfa06440358d771a2a0fdc0c8816700d6009c21d80610d1a260c6ba8d7b1afa11f41cc860b0ea134be96e85bc930701bc0358d6680c301bc0358d6700820284089806b1ad635d498282ab08fa0e644c181bb038235446b7806110020fac3058d7a80c301ac03080231a5e4c046b4498380c201040508091022601ac01190d313060be46978d6f1ad24c049dc4d15832201ac73f8e7b1a2939fe0c8806b1aed38861fb8d2d1c42031c0f5819100d635dc06381eb1cfb06449da4e6d8aa20692710c459004d356635a86b10a1d350610986009a5b22bc0f580c7032234b40358d7a9a5b01ac1fd8d7093071e2c0a543e185ee4b1a071cd2d0cd1031e0f58191115e0ff420183e1018e39ec7a140c7915e100c0f5819100de3c7c1f088af08060ff4445803b03d6064408980e31e86100c0c8816707ee4c8c01384631c42031c78b8e6d2411038e0f58191115e222c07180ef01ea385a071c19102ce260c6a0402781c603440138017098614a41ea4d4188063caa4c1c40321ce090415587710fa60b74710826d0226439c3b487892466100c0128271035a3c0c79e92c51e491d4615c937687c322bc0f581910802100c7a640c783de08f404880ef22621da43c490c30ea2052c1f080c7044d26062b685bc92c31d1c38f48bf909a1fd20f5c88b025a07ac4b0816700d622bc03688bf1a8210044c08ff4917f01ac0f5888b02d2059c0968961130222fc6e049818ba23e6245fc1eb111605a49de41eb80d607ac45f93bd1b8122fe457806b117e07ac4c148bf911601ac03681eb1a82044c0378d95183e22bc4c0843b08b2118c6df847d073239f4691878b246639fc6dc81c30376370c6ac88bf241237148b88db10c16090c46e4e7f83d601ac445806d1c86350273ec06b03d617446b6498187ee038c0688027002e26020f5c8af080610047ed88af080607ac79b4e438226052a4c2c1c3029522be7218071130a22bc7ea840b1fa207ae2e881ea9cf7034400b8465016926164c288ae9cef037c068819121d139d673a840708123fc273acfe708163fa2736c2951cd9230e2048cf6915f390c445807111863ca4457939d00e239d47a448af80e2387c077806d1d3201bc78e812d115e00ec07080df01a2008c45d81a3066639ec79d81c1056e456c11e8f1505ca09b41448e771e4539ee01180df03460ccc07080d100e24c04791912b1cef01bc0388f1d03e60ac407791190f8a1db403d82451e91230e445807100da3a64089806f1e3a04b472188af01be008c87382ab0ed21f043c492331e76230c70f88bb2602068c791833325a9230e4458e4300e204b4457806f1e3a439c3b887d30556090407a80d1002e230a73ac40b08123d1c2328f3e8b9f15e423645c98b92173a738c071002e00949208cb69cdb005c8e94e4380d601c46de89851ae534be04a81f30ea934b63908388930b06444bcc0df01a2078245fc0df00460d040d1488b80e201ac4458979117e390c697806b1cda34b44c28d709cdb01ac011801707f644cc69b4e4392f2222c038806b130636f2695cd711aee0fe46b948bf92f201ac45f8e6d1a5522fe4bc807100d622fc697d3c91a5d173e2e7871e9ba701c403786f10c4934ce1ff8dd2917f222c4bc88bf00d60fec7368d2c917f01ac45f8d36930b062c7cc4979930a10244bc888b00e24f3403893c91d052626378850e930b01c444589791f864f2473d4979911601c49e6888b07fa100c4bc818b1cf925e644583fd08064f0c73e458f8b1e210c3c9488b87ee038c0688027002e25e444583d509da2614200840313023a224c2c06b07ee009c00b83d509da038c06893bb1a66260696084c2911739d40118017130a25e44c0888b1312100c25b8e88931301ac25b8d329117260444589791312100c4c4843b090601bc03680611d1239bc721845903863a1c04b83991a624c34746868d1ce24fb40b38f991cc934c64008d23901a10924c4c06b0876120c06f806f00c2008c6998d2708b234c41cc8d370c16224c400880d084614e429d81a51a4526064bc806b08020ffc69b497980e226044c489788953) (ReplayFast.packedGroup 6 0xd8c59d553982c64a6aa99c11d023e1b12a6fd4df0e091356a998f73048a36c21d5c4d50755416e110905aa31f07cc8c7553780da037c1c38318aa6b16740b1850ea9871be488294c2aa67090c1268d94aa632ac41b58ac4aa5f0884557552d8e6e1b12a95c6f10c4554a606a80d30711549e198831ea5df12cc26092eeaa4b0b041c4552386ee1f6290bc377242d54861b2838caa2f0ed4a8b551f8b3644caa8ec3270e095386a708384aa374ebc394551986ca45d4a0a551787662eb225cc3b509710de61bc867b0e7912e61d98ba4895b12e425680eaaa2b0ef427755138d5a14fa451c6d7114554461c482cf05964f52a87c7c90fdd543607c84a6aa171d1c39f55098e8e19cc899869323fa1a42a83c7470e792ffe3a3937c94a718ac31c8a5297eb2ffc5fa5505864e4172a81c5690ac22fc2a80c2d9050153fe1928704a9fb1a8c43b52bfa57e16daa7dc5690ac22ec2a7cc20b133553de1d98750a9eb088430751b380e246caa79c837299553c6029813ea9df0b349bc54ed8bfa53ae02e8212a9d341d48068728a9cf039c26154e58fde445a9b5c6c926d551c6a388710a9c7135436254e1a0d614fa41bc83710561d42a6fc535064d53769a385fca56b0d5c95a8352a9b721b44538726a9b321b4453872ca9a7176ca6954d7859a08c2a6ac5db0c01534e1f78d74a9a3160c39f4451875e128426f8451103220b2a67c583226553361d78750a0c3418483a54cb898e21daa64c15d21e9531e00e803307a94c7e368931ea98b2e8c2b58bb2a4f7131c93d54c38db22cbaa60c2d9071952fe1788350a97b1b5c36d86d916b152ee364910aa9730d4c1aa809d05e152de04d809d06a90bc617882f3006952d61a8864b0d8952ce3688960a7634ec439454818e125202a31c74528c552c62b681b0a95f3cb4a56cf390e4a3cd2a55c2bf0d2552a631c8a0aa86303a4a1854a78ada159c58a4a298c6e28a2a52c6f307111bee36486faa9471b041a854a1a20e41d2a4fc2eb25892fae36b86d917d552762f0820f0bfd526e2b68b2297bf15b42b98bdea93315b42b98be2a92f15b42b98afea92b15dc266805d00b213baa49c6cf05d61ba43624bef8ace15b45f754918cc60b4c34b548f85d60d62a46c65d10d94cc6998885aa91721d440354898766137aa43c8570fe1521602e83d8a9071b743935481898e250aa3fc3b5254d2ffe2b1856917fd51f622d8690a8f704cc4e554798d7a1b0431051ff834a47fc1aa52fd820a4bf2a3bc85f110543de2ec86d921ed51d6436888528a151ce36c8abea507180c2ff83cf2505422e1af908a972b15b45ca5125a24a1a62a38c7f7222d51be31a8e64a8db1fc43ca816ea63f1bd498f5229821248a417249438d9a250aa35c0a1036d51a625b85d48f3320c43cc816ea8cf12d43485465896e1a42a31c6e30e7551863649256a8bf198ca2ec2d30d290ea6019801f0751516e3a58690a8b304341725457897a1a4280ac2d322c5350680a82849037029c44b881b08a90ea61d4839d1a812f5e2b8856d0ae62f5aa2ac05501694cae36b944d2655514e1b2917ea8a318ac9ae544f853a0a8402a80b502021a62a26c7ad0fee0d6c8268351032e0d7c0d9839101420b4c150544b832e49c2a24c489092a1a5aa23c4db0342155aa22c37728871bbc39f5175a2ea22b28ffc1a523fd425e84b873ea88341341a881d1034950fe82085f2a87b0b3c34b543b81620a82a1cc5db286f1bc43624a578c7a18c452b543585161a5aa19c7071a5d50c60738388a85f1a8c83c542d8b6e417c37c542b8dda1b12a14c5170271494e36b9252a84f046c09c54258d921b2c594542386c24ed29b7c74526dd254e0138952a8430d949da541f83a20e1a45fc8bf0725507608380888e9b1b3c3a6871ea8370b4c1c95419a24641d2a0bc3311961505636f83650e51504e8b486968c531bc4314541187520e742fe540f840a07dc2ff540d839e04840d2540b910a1bfaa04c5230279501e3728620a80b2b641b28ab2a807131c9a45401806a0bcc9ffc4d70d894ff635f850ea7f7135c0b0929aa7f31afc0b0812aa7ef135c09553f58b0e4f929f9c05d04314fc607c877ca7b70e4c88686f8a7af0aec3af53cda0d6211a958c6cf25611bf609986fca793007c10c53c78e9e17529e1d27d09c94ef682f85bc9147228c83a53bba2ea20c29dad26b20094eb61e7939d842218029cccc6f18ce1c9463953978d921b345885393838e07829c6c1c701d54e1e383886d110a4412481c02712054dee44286f8a6ef106c0ca537588264f529b7c6e30e7d444e8898728a6d71c1c36b9256a217442c37f53618dae1b6c561535f838e079a8e5c0f723954b9e27e92e6a4470914911518f837a463a4c1c62b13054d6e07b93969e333c649c3534f81224dea985c0f905bd4c1e0339306a08f070c823437185660dc288ec2b72239413e23d904ea60b04240f34e89893e3a2297ec2bf273134ce2018d32a5bb06fc9ba52d58af24d3a962c6d326b549fe242930aa48b0b0497e52398ac249fa8dac74f2369095e1598256a4671204214520588fa227244dc1c51135224e0348892a06315848184f9983fe3e626bec1d31af939b60e98e6ca3a70d94395517183b246c28adc1cd240921fe077887ea2671d1c9af404b80964daa837c74520dd40661629018a257)) (q (ReplayFast.packedGroup 6 0x368c3ef91049eef074cac94f5389a60e9a6d1c2212bd536367a98da31b193d4e7a98241047a3d8a7a9cf53048e3ddab2cc3db0a4a0f5ab2bc6d30aee1c7a837d46323fa41bab2ac58727b1594e2ba81a4aca31c74150564f86d60ba419b564d84c60d541a886c1024e39b432b55998bc65662b23d6471c31592e08d811f0aad489625b9224ab9b19ac91e4b9f813a0b24ae64b63856e08aa5a1cb9f16c60dac5a1512b890a44aab24c0ef00fd578e37082212bc553f62c3900b20d653f439353afa75e4d1277ec6cd0ae221b2644cc89035a30ea70ecefd035a3872b23c1ad1df159161058b2894c72af41058a62a66b4cd40755643849a020ab20c03d00f9575e12095d6ac7f08dc119830d212958f62ee963c84cb1a041328652ac7b56048c2563b840609aab1cc539034958de1d083d6ac6b080c8325633848a182c3a95631873211f41f2562f807201f2b14c1a3003658a2b16c2e9067158ae0e981a2a61717ecb0850a7855e429c985562980620f5a7fdc1071ff5589e02785fd043158960fe82c50461588e08181e8a71f18249c787bb108a1902b10d24d07ca087600680130439587e30383eb2917522c33242ff80ca019c17f46118c561842b0ec4331da1586e2ba85990aad58661668236ac2f15c4a3056158aee3a626b5c2cd1ad5584e23a84a6ac23017410d560f8ada4ccab06c5710266139280ac83110521fdc4248393202a16f23ccc79909c9582e2498438ac13178c3115607a89219bc3285605886e15529c3c6c90ae64e1ab01c05d2aed3c761558f1ca1af071c04d810b21ad58060e381a3004649223c0c0630f01231604e8099053e2312710c43d1c4157fe0e18e42abfb027416280eaabf711f41cc83e2840b09ac1028650abf307240bc81e2abef070c0a855f58bba194aaf9c66d0d2557be33686529cff15dc73f54d186be53424a9c0f500fd24be2f1926092531f743f7956a917322e437389289173008c00b86f7125e57bc45c89530dea144c195813f226d57beaf7892f8dee1bd448195f30dda24baaf9c8f301c2037c068872106ca0e2429081e906563cb2af8c56b10d957be2908952abdb108432855eb85d20beaaf4c19710f5579e1fe8feaabcb0f1c2fe5041a0823452883d107212152862b494a0abc70ba41b082faabc319b494655df8d820c8a92fc35b24bd577693082632945576e30e94e8a6b711dc9ad530b855e4c2a1b8c1bd06e13fb62c18fec86f31d1c1bc4bef8ae22fba6b4c35b1ad156862ba95a08447019c11150b1857642c23c2c0970f09434e03290d2932701944c955d9880e00fc03e55d78f6e1dbc03d8005044d42de04990b6abab013c842548d8d965232ae9c04d010d5746a8487d8ab9f016c1ea55cd821643ca936d26b0df119e633c926c8b3f167c9c250718ace131c09984e120e239eaae5c2c325f157262c3872aab8f014404555c58132027c23755c38136027c2ad55c182c20c7aadfd55327fd252619a853b129156f633b8694ab771aec35e812aa3ab47543ce55b98bbe0f042fe55b78c0617fc2ef83d4a903158ca4055b586c62b1aad9c6c10d720c72ad8c61b0d8927361b189ccab5f07641c355ad83a603aaa62d4c50ad215bc5d355ab8912130a5d0c6f30c492d6e5ad8ba0ab5317842ff55a786ca2abaad2c2890d2d538e37a94e2a8072c2c3a88b14906f20dca0155a38ce2560434b55a18b2a49c2486c90d1ad9567e1e5847095231d44548559d8782133c277559ba0161a6c83c55998cd6194aacbc6a520f1565604d809d06ad3f361b194c09f733ee47e487251f9922ce45988c500f223b2abbc09f2aed564e0ec8352ab231c5c3494a7b86ca0d8c53d558f86c60ce2ac6c5690b79562e06780db05c9532618d94c9066156261b08ac2a247448c93c55878c7a18c452f5585aaa64d662699358ab07467c2ac5581857a0b0c329557f8bba36dc33592f50ca555f615e826aa9cf034ca7355598bba17fcaac957b80ba17f2129c2d904a553b636081f929d955e60e7812102c93c3e0178f0eaaef0e7401a55758d924e1aab9c58327c93fb623f8fecaae3161c73b43a7874e10e2ab7c31b03020c8aab6c2cb04652e0e24b83f496b72e0c1b08b5aaad70d8c1c755698bba4a3432b81f72ab9559e2178468aacb10dc9464e8b9d1635b2aa7c66b251954f634c95550d254c7636b931d24f1293e2c38a4eaa0728ec52a84a114892d1637995530d892cee59d8b44944f0d8c5994a1997aa18cc51e4a139432289c1b08a309423553c5088a12a74354f46c193a11ea12fd6a818bf4aac70c7c09286c4aac30ffc2058dbcaabf13c427c903ea7ff1bd49ff555d8cae556e338826aaab3177432b91270bfd495e36494bd24ad554e1769552aa6f01bc0709536a33b015c8ce5557860a1b12aa4c50109ea1b12a9ed5492a79555624784c2aaa70bbc01a5551891a130aaa7c36506d6286aa74c2cd04652e7636b94e896ff1c9c39686dd16fe0d8c5ce40c78dae031a9f6c06727d9553635184de96cb15acaa54b4596ca0dac5a2554b894216f2aa4c247047636527d5cdc51f5609047c25547a68e551637a84d705de1b12aa1c63113fd43d62c18e76980f3c542d881d721e9300639692ff1802161c6035541a53a14da889c36322260ceaa9fc363066d276e1b089daaa7b3dcc9d08db0aa77016c09f4b3b86ca) (q (ReplayFast.packedGroup 6 0x6404e802b01360bac826821b124e182c40888f11ca608cc6bf48118c5e232a297cd811afd108e0518d870ec214bc30589950846265c49f86df01b6036404e809b0cc605c4360838906b22564b48894e8a5f036c015823901b2027404d8d911aa605c436083891b2e0d648c044238c16027c0168019013a147c28a896d07b20fec6d48dd11bae0ac423e83992c3d06be04d8d530376027c6ce839908fa00b400c853b0b2620fc41e90e3101a0f8c21183f707f610ec1eb8d9882e3027c04e86568147036c06c86eb0146529429781af02e205149fe862501461bacb5092b70dd614bc0d7898d133225fc471863b12de59644c385871b8514be04f809b2d461bac051852f01ba036c06c8021019e027c04d919f2d1e1c742a286f101b6036440886c12b2a0e1a408c0db00561894b2f86c48a5f027c04d85750ab61aec35f86252d4259643a78705131a238c31d896e82e318146c3817109f606bc7798539013e351c1cc847d0132344401680190136134c1f58ed110020f6c40693df1a8506be3758d8701ba036401680190b62308428885190b820f64699896e82e3028c375809f013a026c0b88d551b5634fc6d7853b0a5d05c60b886eb014603640d79511013e0c246df41af8dd6028c6c381af0a5f0364a88809f01361bcc184831317421afc2ae92b712fd06be1cc847d0c0a036c06c809b07d6201c855838905ee0c4c77f8d530a7636820b8cd8702e2352a0bac4ed07b105c604f8d470732026c69c84830a761814214848327c6203a051c6eb0c0a361c034809f0132023c0168019013a026c49681af11b605d468e852f1d1e05c469c8d111a7e352c6a3853b0566120c1cc87831a92028c211843b088a350c20b83d681470acc19a8813102220543e3879f0f0e4b74051800f04ad1e0e03480f30f0514be68e80dd005a0364067809f0132006404e809b18423bcc68f8d131a3236ac297919f0af2147c26183db1ade36b2297c09d013e36ac04c8d19005a006429783d90b8234d46d44d1398423bcc04f8099005a006404d83351a26357c690852f07b217046ae8d3588d634cc6d94d2181360364067852303c6354268fcc211de6037401680d90042033c04f80190136347c8cf871d0af2147ca5c84c307b634cc4a24d1f9de6027c0168019013a026c297857507b2156c2e086c31a660d644a24c2181ba036428d85b082e306bc46d8d1d0c0a0264014809d013605c46908d631b5e0cd41598c21100243549688d8b035a35e481e8d349843027c6ef839908fa0faa0b8c605013e00b400c809d0136120c6108d5f1b560cd4159817107d60fa41ca83f71ba2224628a83d882e3026c04f8d5f022e02746d580991a3e200440290d5208a4b444c28d8902e2059c4484c218c0a026404d889310021e6c6ab8c211a260cd408b92dc9aaf224c4028841208a120c0e0809d0136355408b853b219e4e0c1b585929843181444990e309060704034808f01360acc610880301e203cc6ab8d61266e1a349ea4d1d8c0a027c04d8dc91ab634746108dcc9a3b027c6e480991a3a00b400c8da70a5e149c1ec85c11a66371c2358db3888a25726d3c09f1b92026468e80dd005a036406780190136467c2d885791de6147c26183db1b9635be699844112b9308629d930e91b71b9495b41af8dca4adc04d809d291e0c940d7893311f617b61b188fe835f0064015821901360274a4780991a3a356c6d38c211b0a09cc2f681af11a117b66c280d9049236cc8b68d6e835f236c46988c50bda0b4c0d79662ad4f027404d835b06a94e0e04e809b1aaa36bc8bcc89322f24b726c3d1fb1b0d1bae375867327055a8606d80d9060e0e226c3d6a12d4a361c317862d0a3e235a6c3c0db003200ac6c388daad4b263431788e2acb300b400c84bd1c2a596420f56a389a61572b50c8df01b600640158d878466366c11f82191b0d50d638b866d286a57bab4fc57310d92dd62b6857116e958ae01884d91da258ac2aa569d86b60a34160835703a203aa5bbc5670ada2dda12fc35b2d36097ca5f569b806a0684a5c56998bba00c413182f324c247bc8268495034210e2b4bc09d013e47ba9cec3d127395a56131835b1ad20a8c07f80b4ad2716948dc569186c6546ea8d956aad1b15b4436568b985a5a2c68556898db2271a88fd11f10fd5a06b448b10a2131024205840319f25a046814dd383961acc3588dd32d2203ac1f9968d22115a4635986b105960b3c311568f8e32467c04d80eaa2131ac435a9108ad1b40d4310568b88023412b44c3b516090536089814cad0f0ca4676568588c23a4a8f5ca07163e082c538486580ba47ac1ec47658eca21922e9c6d1009e08640fb82150e36012c2e982a0ad074524afd568180ba4652b3fc0af054959f62328e92acf70704721567981ee5762b3bc1f72c0559d63678af6ace71b6c93653858b5a4e128cac6d10da64652b38c0e70e26123481b566f8d9e0cac67141198d6e1c6caca8118acdb572c34850a781f2429ab35c6f3064559a62878513271153d62f18652a8b71b84a7a506f8cda1d14a2d906f0d253f9eb0c8fe70d25599e0e39166accb0d84b31c70b20395986a998034a6f73b4473ece7d0aa94a9e953937aacbf0c3c118565d8ce61bac1f78620acb72464ae855bfab7e00d2ae5c49b2b9557ae37685af0e7d564e1b586db0c66) (ReplayFast.packedGroup 6 0x23c65db8bb30dba1c9c472d3cf1155151646f85150a8a418c3a5869905a6160c56c94c515e222fe45f85b691231d2c367871f0a8e04f4448805f0d82179c2f4812b0069234e19388bbabbe22421a0c3412135224636786c529260bb4aae45458e961a4433791250d3222e446888910a8a074c28a80eb22d203fc28d8d7d0b62173c47845458a361d2c34891250d320eb446f866b0cc60b4c2c188d10a8a1b9c8788f1503ae145446988bb129a1c9c45588e5109a2ecca7d85b6917722ec4a6cbcb17762f145fa875110524c5245dc6dd0dbe2edc5e08b4f0ea20c8c1758831171e22ec5b748e5914e20a43a88aee8a8b1d2c34888e511221d2c348866f0d3222e436784eb0af215141e986e70b4e3c942ee86c522d253b246fc74b0d32253c4a4874b0d22449434c866b09ee237c4a7895912b6100c1ff894d03b2074c6e58d610a2a234c6cf860b056e0be486787910f2642ac4048eff045a36b4009864d07d611f46ee494d8e961a4433584f711be256c1ff84030d32253c448866f224a22e446886cf0a2a03ac8b488d301fe367c305851b129a16c402e85391e4a4c3c1e984331bb9256627d84f711be256420183ff1a91256627d84f711be25642008d4c92b722e43a586910cde449434c84f711be253c44892f912b210046bd495991721d2c348866f224a1a644a7889125f23d324a7c4f711be253c69989571fd60ff46f0495788020fe46ea494f8e961a6427b88df124e253c7ed83f91f95253e1fd83ff1f8d249e08281930119237e46f88b90e961a4433791250d32249c6ed8e7511224be47a4494d929a3c94aaf8212929b0f4c1ec839d2066173c2d84891803200b4b4b8890924f237c3a58699020a02340c98fd491bf1d2c34c88df127e249c4a4c105128b014404449278326249a49fc1050119249e7e184051fa1237e45c874b0d2219bc892869900424be446f8d7291e355641e948e5a25e10cc324851511c74ab41e948df91721d2c348866f224a1a6401092f908163d1a46bc3d900665842469ca471e4a234c11c801d00660f62469c6cf0dd21c141198f99003a47ca45cc51b11a222e43228583123201c4036802712e2161c28784d312c923463a587610cda41bca3186910b06170432248cf899650da465c97306c6251245dc7f722290086b4b8020907f027c04e809b06aa0d6438e86c30ab51386263842382661382010c09d2b32262c01041afa75e474a010c021125905ce3a394668277037406c809f0136560a010c021005a00a400c802b0276147c821413b8a46145437292b7035e0064014813b264205cc06780d903ce008406d809f01360c9c21182e5107a13cc27b91330aba0e1c41f48b38566434a41fc09f013639647318e451292397a211c327035e0064014813b264205cc41f80cf010e03640f380210056108c10c84f3263e0c0c4658d25102709141268e688847006406780870132027414f8d251166204c211417381b2033c0f38172907f0fbc010481384e609c473341af8a3606ba3c1c2310c4506be0d788e28ebb00e43239649108a1dca295c56d22fd028e2018e748043028c06c80990052006404e802b125a008437488cb048a204c3ae93270e964ac4151870504320c948b681390f0614ac9908e508a57232c12280210dd2204c3ae93270e961c1419280d922da00640148139256200ac04e8099054608643c1895b11764e6c41f809b1de614ac3f181990806259a3c1c019005204e406d88bb013e0264047802b013608cc18583070c0a3a1c9a6868d09d64c8447d81731c5e379c7258e471c9a392471f847d0732070415987828ebb232c01080cf01b60b94125824d00c6027c04c808f00320274015809b042623447ad8f611e0a3d7c7118f5704660c2c183847d0732100c07786051d463d741f281bb05661d72409c8cb0496093401086e901b6033c00c809d0056026c38b87051026233c172821311a23c147ab8307066a3d72467c6e90e2e1c14192824d01b2033c04c80290032026c09c81e1119e0a5472a8e17035a3bda467c0d9019e078400c80290272092c04c809b1c223bc40d68e4e9027204c41e88fa9027036c01588d123f608ca3a2c5c90d31008606d80d92672008446988cf064e204c3a2838911ca0d9446f4745a672008440983270132026c371874529be064446b84030fc5237e04c809b03222552409c18b064d008612293390042036406e80cf01b64cd404c83270316064440948d181b6033c00c802b05ca084c460c245049a092c7a741af813a5a5c0d7898c81475a5c05148bb85d6565241fc94f11a218d428f8944907b027404d82eb2099204e4ad8e51035a384a408c8c11c611f8e45d8e5c8bdb036c06c83808a6b1af479d4423813202746f78deb04de37c210dcdeb0bde37da051c0a30436033c00c80890a6a430210dc98d013a238c0d7c62f2b322652051c21b0846028c6c389272d4a181c305872105ee036c04c8019013a00ac04d905d046608646bf8d911aa6345c6d281f104e606bc6cb83710fc6095a0d7c72106121ce469e81af1b41086e05180db01b2086c2f68997129e0e1c4ac836301b60064015823311be08646cb823f1b0917b610d80a31b0e182c408862f01b6036401583870466239446885ed1b2d204606d80d9005626444a6838712ae0d8c1198d968437108c0518d8701b6))))) (q (q (q (ReplayFast.packedGroup 6 0x28c622685d3881233b2226c99507ee1acc35886b70e360b8c2268d0b185a289c34685d3009602340ad862105464c6c493817f063d113636783fb089a0ca4672815b183d11361fd899507ee1acc35886b70e3611346818c271ff61a344b685d3009605fc310831f26360a8a226c2f700422654170815b18521a344448a31152205642264a918d9e0cc460f4a318d660a343294a278d9e5a1a4efc9950372273402582e305c209b46128cfd09fe273c4cb8775029e390c17b8c692cde061464f49418066007c4a0499781b21b4435986b10d9e1b4c6408c7d0d1a40941e99195139a188c25b801d00b614dc118899718ad273e36786d302ce0cc464c8ce90ba214da3bac79110ea1e2c3d7815b132a0fdc13689cf0eea0a3414b89cd19a232d467c803d03e2092c34684f7041a33fc67d862d2162327c0e58cf0939f41143b786d10d9e03bc01c807b0c7618f459447758da21acc358871b0d9e1b4c171826d189a314481283d3232a1a3431184b700ba14dc363c775054511360b381b902b61b1c0a7844d18aa102460846c7982a1024642444d80860eb40ad899507ee1b4436786d30d8e0b8c136878b0eee273c4ef844f089a0ebc1d88bf9146a18f4607910a93bf21fc6148c1703ba47a24e7c79110ea1e2c3bb871904da10ec238846f015221fc34683dd0182030c61786050cc91dd6b1282f7263606e40b3809d132e14748f4843b139e465402d8c1318661dd462b49cf989a309463e877590fe1dd40a7499783721ac435b851d09ee47a421d89971ba6064418e4997825a06541838c3b008232ac60b8ca7193a018c077848727ad056e17083f7132a0b8c38d804b0ba60a8c0ad892719d1056e044801f0032023435986b10d1a222490f815b0c465894044808d0036013402586b10d6e249c0c7831d26023224631499587ee26542028407185a249c676499587ee26540258997139a33f42058c24939b015c8ca4997893e5a2c1ff840b184d2656389849f0d220fdc38c86d10e361b4c4cb83d3132a2666236864d0545265e1fb8cfd081630944938ce2932b1c6436886d307a60174236839d07b126460b381e113170cc464c42b5856a199a372c6e511a719acb0448bba16a264c00883e291231c9c7b38f85047a3712393c727048a08fc6c147279ea2092c6ca44d5a09a07441a8442389aa3eaa1a0c74b08461b9c382915b13221a4c4c5834112da15222dfc9cd139d152678c93ab1af50d06367874b11a2108c1a085bf0e3e26544c886930cd6198c24f85830a920a8413187268a931b9c3a5852309f62644349898b0a9213c433888912a3a0c8c45cd4ed0429224646881d907120e1ca4985dd04291526211874b0d9e0d0438f85bf132a234437389910d2619c428a852309f613c424688b91e4a0a9445d80cf01a612ec08385b107a6152446988910711234e21186cf068216fc3a588d10dce1c144c8869313161c7c29188bb091a034c2d88547132a0a9427d84f111a522ee21186cf068216fcaa884230d9e0d042df874b0e3e15e437389910d26262c29184f109f63c544ca82a508b622eca8e49958202119caa8499191a2108c1a0874b0d9e16fc373871f0a4613ec2788705091a22e4346810d2aa215e422d8c210b62573432891fd01ca25fc4c84987847e09146c7497392e63c441228d6492e7092c11f8d66918319741d98a90908f0d8c1b28b3486831d2c4b9866b0cc6230421185c10e3a127c2c188d10d9e0d049378727940e16ec423900b0e4e28c4a418a2c8e4f283c42887f7108e402c393956b0dba288a1a0c6e709e225cc33886cf0682192cb1d83430d890d063a586e709e2148c4b9867108461c142e0871d091a22e446889950986539c2d889870712426c1a094930c9244ba4c3c74b0dce1c144c38523064e13ec19182eb06b92656338871d091a12ec4c681d903a60c9ca47835c93231b041918326931b16c409d80ea92e7261c211874b0dce1704382848d117223444b98692930f1d2c37387050846262c4c3869293171d2c38286710cd613c44bfc6cf2c7d2306211874b0dce1c1436788c1130e1a4c338866b12fd261e367810d057e0b94145959912ff13c4b1f48c188461d2c373870512da170424688b911a223043468973821a554429184fb12e644f42d8916f086619524b9c28b0ca6195419386c1013e47f4191496d83263fea460c74b0dce1c1446089598a460c9a409cd29102634dc1208e6e91831d2c37387050d2619ac46084230b821c7428a848d1172234419284f109f625b426194e7229604044b9919f0c924ab44ac49738e3a1d2c3678d7d068222ec191926f12e3049c0d1496d8cd619c424684bb12da026cad6496d8a5e1234b0e9023180e1b0417590550cae407c22e920f12b325649b1896d275225be12693b892db3cac31d862f15e925666948e651027204c1218d2691831d2c37387050a2a062c09e452f9b1a2564460852e92cb041cae9495b86ca289a4accd8d0492092c11f8d92850b197c142494fab0219c434944238a36108a4a6c571152d23c632d8a9491bf1ba4a7f45459746196c436442391be160c29185150a8a23442118bcb17762f144f28133212641f496144238e961a44335866311e225344ef8bc9177a1b7426385630e4e229c4148422929b1d2c348866b0cc61a64a7d82d311ca1c9c36e88bf171d) (ReplayFast.packedGroup 6 0x27404880ef0072056c5e8816700fa3c243b4844d19761a34206915b198232d465e8445090e32e4244919318ee070c42782bb057232cc65681cb00de4b6a226cb35187a00e40ad80ef17a2059c03e8773104a09b4784843b13161b4436982e30882112465c8cb5073a11341ed8cb700b611dc62f84ab035a16cc9af8c8a97a31b3ca0b444d881e127c2264b35852e2f4460d8b3507ee101c4e68cb4966b306c0388bd118260a5c1468caf012a02644c5806302a61b4c1708c0f18be00ec60c801d24c61264ae595db197e492465e8cad166a06e423c82b12149306614b82e3016a32fc60d807117a2127c60982970132262c0a9871318321a4423c95cb1979306e5e8849f18260a5c039815305c632dc2008cbf1836107c60ec6d12cea2bcc31c89fe9837100423b829700ae3a4c60cc6d30876129c0a0882118be1db401d8b34982b129c691881e97a30a5c14686b317a1304e14b828d0d6603dc5e8ccbb132f1a34329498b85c2262c0778c91221e30ea4c5c15b132e2f446488c9f0512250436886cf0da609b402e83db087630ec4c58f089823016c0a04bd1852e32424cbc99705c209b45e84c0f80a605025fac43d2c252f4601f86cf192232948878407187648b43bc876d00fa262e0b3898a932f1acc346899719212ebe3928bae83071b44367818317a628e431c8bcc932f0a24329440d82b61a3436886b30d621b4c170899707a610343108bd104664fcc65f8cc1196e32b415c824522552f4636886d3003a46425ddc2b9048a45aa518c6d10e360b8c8b4916f01324aaa4cbc15b04da10ec25a8465132e0a2465f8c3d007221fc3bc876d1669054e367815327c2054c64c81850da604f2493c1670279055663c86b10d6e0c7466f8231198608f40f7911c82a7008c014802f0d621adc36786b505c60b840a98331124e28c40958c7902aa03ac0e8831d19be08c44da82f91985055649381550d9e054c198820d0da23f8465887af19d203dc018801b0da62eec1ec8ce3263233b2518c6cf02a60cc464c81c902a60b8c0f0492782aa1b3c0a98331041a0b8c0b48c79234632623d7c6cf0662056c676824b0f5e05a463c8c99039243aa3d7c6d1134e268c2f7841719c5054e3688fe10d6e1ad43d781530256071c64882e1005e1ebc35b86b502a604ac0e886b10d9e055403981c7032a0ca419182330c0a0bdc0e98167022200f4493868d02b628c43b48bc58102092c6544a3183721e244058149190e31ec8588c82924f00bc3d786b70d6a054c09581d10d621b3c0aa8073038e0654194832305ee074c0dc816702221c6438986d316de1754518954107ee249c03e90af190128c6aed8690924f1ebc35b86b502a604ac0aa81c703a60b8c1fb89268f5f055c35a82e1004600a48b487af0d621c4c1718a3122fa1a425ddc155007a11cc039803100361b4438986d307ee2eec03e8773104a129c21d83db083d2eee24c869096df03dc4efcca5032233a23d7c02300521ac435a8889230a055c287420d8d9e0cc4631415585c6006c5b78155003614840444183830618243058d068307332c3038cc482ab0b8c170820d1852056c60b868d185e30b45dd86d11fc2306400d8b6f0062008c01486b10e261b3c369918318561cec0aa83d9184a17bc5e88bcf146e1c943198c231ba62f320aac155004600a435886b70962491418e818313bd083636986d1041a006c01883d9182e0b8c5b7818513bd083660b849f05c6006c5b78bbb02aa305403282f70da23f8460c81670222008c014802f0e2609b46128049185a1a442f795cb1856070c0a4878b0eee1ebc9168c11051a307404a81f10eaa08341ca823f184e576c60d4bbb8d9e0ca460f4b6fa1822a42493c6d11fc22dbc01e892696df03dc3688fe117761dcc4128b6f194d2eee59a8ca896df11e4018801b0da21b4c253843b016a0f6c61d8449193d2cd6367807d00fe059c12594169463008c01486b70e261ad481b81d703a604aa4efc6b70d6a26540e481c70255273e88884a693331104651499583c214c40f347758d621adc367831b06620564191444d8e261a4436886d307a611341ec839d0ee9249e01d8c5e8eeb1acc38c846d051a195a363c2b30ef9113636986d107a61c6438d805d016226620adc2e307ee2654226815b0d8e342c67c8d030806251461446c7932a11340ad86c707ee1acc35886b70e361a34310877519fa33dc2018c25124e3fec025817f0f060c7a3bac6b302b61ac43468621132a113436383f70da21c6c36786d305c64c8c1e98419095e119425b877506621e0c4cb809d22de05641fb86b10d6e1b3c36986b5064647f4aa049978da21c6c36982a3128252123c1d31b148e0a8a3bacce519da100c60f46c78d9e0ca45138ce519c633a42018419183d056e22683f70d661ac436782e102b61a34363832919c64654812801d0f05056e518815b089a26541fb87190da21c6c38986d30d2230a467c910907a627344cc46c79462008422683f705c222244ef82e114620084444868d02b611341fb86b30d621c6c171826d0eea30945489195204a057402e86c70c451dd61708a310042222451881b905ee056c226899507ee0b8c170826d02c6273c4cb8775029d2a5e1989298946311344ca83f70da21acc3698cfd1a160f4c34684590ca11136367844d081228c419881911951)) (q (ReplayFast.packedGroup 6 0x20043fe87551c4207c4617cdfb0c9a37ba615d02b1bee0e540c78c211c0629f430392c91be2201c829886b043618fc37b83311be530a60c68df2984703e42554c2188020fe46878c1fa05637da60ec0971bf602546f78a7d0c9a380a60dc30b1be5306624283e898270204122824b1bda3fdc6f54c0f860e37ca600c09527d52f160838bc507ee46325e8d02d1be52f1615c84850c1a2eec5be88730cc92eee1218e00973729f47004b7d8c1a121487190ef07ca004c0f54b6f832637ca5b0c0f905720904200912a96bf07346ff4b5b804238025acc4591bed2d5e30482430f621eec3f591f1168712142438df9168313dc6ff4b3f8c12090c1558b390016089c9b487ba96730aac0339324966f18245488bba966b3794549c5091bfd2a46000800b21592a1e04b847522d52a165258df294fb0abc30383ff08ee522c1f44a7b830237ca525cde9234e05e40908de7037e06f46ff8df525d654a42cd81e49463380411f8deb241637ca0bec17d1be5289e3068395090a0faa50ec7290dae30024d9c9b313cf197c4f349e98cba196c55249b18cb626c24efc4cb2cd11846a2894770c21277652583631439276e5a18b8106c22d624e9cb5717360d845be499993322d041b58b6093330d941b18b36932b2d0c1b2836316711f0e27e87c29323264453e8a8706d62a4a4c8ca7b150a0d84545498b8b7e276c4ee45bf8b7e274a4a0cb3b16b5231e59f836b16bd18462ec86109167475c12b47c389e61b123d7c521066113561ad84d48f071e0c139826f1c111e0e70282711d451dee012913c8eeb51ec4f444a98a1a1b12226d553253110364d7813314d90a363a395ea82ef591c72b415582aa3a142228dfc82ab112421e8dfa804b00940aa8a91182e06440128c1f02ab1c6436886cf02aa0ca464c818f20564bf48e28ffb235a2f4460c8997144e330c67484710bde08fc2248a4282ab055438c86d1193205dc658818f20563fec8d68c19132e33b467484710bde112458041778d621adc829804f02b605dc18f4185872a4b220c1c66b0d21056e36890e482ab1b3c0c98330816b007c1fa4025816a1b3c194815b060e055417b833102ce060c1468025007a3254649823d22e6430c3b4818482b7055436780b506520bdc1988167004a00f40c0818b193a316c63a81c102260524822876f02b62f120aac6cf016a06441984153812a22ca05ac183004a054c36982e31932303c05a820d234631e40f28155097a11320aac16919d203dc20640b5993205ec369815303063264607828d199a059c01282e305c212a42e8815b19da079c9af8c1d0396323425a8155003a02d2254cc6318f207c404a816700c609b46748b6f081a079c9af81b9039a072c6468ceb19be11e415987c304ad10362d985c319d611e43ba8769103a12a4206477599d6070c3c48e42889b1b4436984b719da0f4c98c8ce2881b1b4436996412bb20fdc1e98ce2830b056c04041838306311c60c81911875060e0c180f702b600940c2849f0e36081c151826d1e1211043ba82e3030a056c136818301ee009401e807d0ed61ddc9168f090ed21c6c10382a300c6054c36786d3081a11340a0912100b6327a226c18502b609b40c180f71e121104012849f0e36081c1518713089a31aa206c40d012206444cc8c891cda4c046538c9d08f20714326884f057632aa3bac71319ce11363268690881b1b3c3698331027a08340d68c99272632320c2c2e30d9e059c19886d3132204f410681691932072463c4183804a1b3c369818302ce0cc4674813d0f5e08320c1c15b0d9e1b4c17181830662103409e820c830700940a986d3030606140a0805b193e32a4368824b0bde28220c1c15b0e36009410382a300c6054c35886b70e260b8c170818318da30cc346809101de58bc6388c730ed2092c62d915b0e7631bc243844d18b206fc42782bb0572319c63081cb217201bc97781e6889b1c4c358915b0e764c049af9399097a28f20c1c15b0d9e0b8c4ef840d065206440c18c1d1951060e38d81830d1a1acc35884130c421e0c3ba81d11911060e346815b0e36009410382a3013a1acc35882e305c222243108783030612c48b788c7049608f466441838d661ac4310818315ea3434682860d199110366238ced035a307464c8c8d038e2652012c15b089a03dc59a840d051225043688efb13160b843bd8c1902ce304c0128c4d2bb21dcc41284a708e611e423b8c531ce24be2012c44d0ef6127c3898691166a1034368805d043207d461f844d093e1c64369828912820f6c23680251832059c07b8efb13160b8c170849518aa464c5189245048a30dc0dc91bb1891304e36886d30876304c02e83da9827059c6218c4d007e498c2908c552b32291c9c48c3f189e07cc15892228ef7113459a840d051225043688efb1316054c36982e305c209b460d877b0892265c7468c69035a323c67e935f0a6230724cbc6cf18251dee07b86cf0da63c2443f81670ef60cc49718996983703dc36886cf0da601741ed843b1e1221fc0b3877b066254ec4cbc20d104a05a42538c7908e6464a226c15b166a103414486b3089a265c6284c198d9e0cc4623444d889a1032609c33119c5113601c82890d6609b4acc8653148e1a346638d0b19aa07cc158824504b24544b24440d966a262c031871b05c60b8413682a3187a) (q (ReplayFast.packedGroup 6 0x100cb108275856e30c2115c1591bda09146468dff006e06e41158dfb012e09d46fa930721de30d4647c4ff1bc930d615b82f9044a003c868422b882608aa59bc24505722cda115c3a302b237b412280e707ba4124302822b1bee00fc204807f0ed2430c3d88def147b178c326862284570f7422c94e70a22178c471403782b237b41228b431c0632346ff848308fe37e46fd803707ee075e33583dc806f2d0c70180c3191a37fc2418df903ae1da423f8dfb074601fc01b803f082637dc22c92c129cd075e86180cb02b237b451e86050f6208ac6f781d71bca0be4618c2751be9075e0eb8dff08fe2dbe3268dfa947b28f45afcc8d1bfd28f623f8dfb143f104c1ee4a1b81ea27c66f480491a1d0b7e15782de80f701ec04080f70812100c6fe8df7204a37e2459c1c9038e37948638de684eb072c6f44159947a056210dc68d1bf905664b6815883ff303c6fa415983fe380c6f28d0f00ee05620ffcde501ca07fc11882f712da343c6f481c7039a072c6f392d91bfe37d413a95f683ff034c00e88b31a1e37a45af81f51bd600f40fe8def012a07fc10d81b91bd2071c0e58de706b237d419a82b313e21a347008dfd081603dc23c878093e337bc6f58df1053e09bc4f842758f161e4c86a880904ea07b40fa81fd1bd637bc12b826d04de419c6f842758466576c3028df91c02120c20183e882b337a40e58df5039a37fc0e38de70436039413a82330462056430282f71c06431c3c88875216109d66f481cb1bea071c6f3821b186230d40ff81f503fa37ac6f78359066a267c0ee8a1f143615b40db87ad0f561c443fa827513e2506c14f417d82fa430210dc96d043522ce5b790c08437380468780e5049609346f58df1262237a483382892b31056607282331c02576c6fc823105ee18140dc80d302b2086c6878403191a37fc2418c1b1bca22cc1f44c8d839a37a210dce01218247b402794d50436269a0acc0e5046205646f28e0105ee08cc30281b9029e1e4c82288090ede2dbc68784030102001c1f343719bd6092c70042019082201203bce011be6198c07283711bda01dc6f2830b046208dc10084ff1ae90dc6304824506e2322e6f28a3d839237a2334c4ff1bf10dc615c8de9039a072c6ff8df505f208ac3dd87eb216101de6f481cb1bea07346ff8725090e37cc331806506e203dc03b8dfd1c021d046458c8d10e6438c1f48075147a104c6fc4371839637d415d81cd1bfe1c9424381c71bce024c0dc80e523121e1c3f387eb0cd2181411b931b05ee0dc46f74c8d839637d415d81cd1bfe1c9424386691917039461986050c0e08cc7cc8df904021f0a644c00d1bde0fac302931a9857589404a8dee98530bdc1184b5780e2008407592db05960b046f78ded16ae37c260fc2b9048a11cc24b848b092219a46ff8dfd1bf6102c07b8a870b1a12aa5e8c0f70f0122066378df082a70bdc039806908ee03dc0a987690eda1ffc8618881030237941148ded060e4c6c6fa8bd11bdd08a620182450c1608a20a9c40101ee059cb2180832c8237c41228deb1bda07d4850830b02a63792440c4771a1e18148a2415381ee0afc1ff802100de059c23b82f7060e0c3418182331bea18140e08e951bee054c6f596410ed21ffc3c48881002205220a9c1c1186630fc02e821302220a240a98dee97a30704624496d809237a2459c805208a053a3aac30b214108fe0849192831b11d41cb8424809301246f9818d1bf238048168deb185625b46fe418d820637cc0c68415011902166f68e010206021470187551be230a4829808d218237ac1fb8051047e086c9c740859bda02146f887559c02090c024ce010206063c7fd808d238a37f420a8deb009237e2042cded010a0bdc0358e0100420b0c08190670d1a09b46fe87551bf212645e8924518a2464c6f78df5038e37940f988b2810b01ac7008021058602146f290670d1a09b46fe87551bf212645e8924518a237bc6fa81c703e60be4459c8b31bcd01260248c1e98a70fdc20483f5073637da5e8c499020601ac04e9353059237d40759193056e071c6f28de705f2433c3c890ab17a207bc629822497a32f446f54c839c0611ec07c8605054e13fc6f28065038231f46f682c51bde4c4c43a86690e4a2d0263ec1c100ca0be463d880321a243bc007822c98f700240058ffe98ef456c6f44c75854e0afc1608ded1bea07cc17c822d0f1e433a639cb431c0531c6154826f05b931be0848de898db05946f24c6b855209bc8d7911898d31ffc6079011200237e43028c6787d231862018e0098b7104c6fe4c599be6432c6f54c578c1238020a5c0110026052c3c7822698ab201440390452156052c007822698a708fc7004c5180d604140754c4d880217046fe4c49812a0acc4014c4382f237ca61fd16125a530f61fc8df700a20fdc5b7808a9877182c7004c1d82064ba46878c21048e00f461b4801839645b23fec01b259901261ca8c2108ee0f8c2f78049072a20043fe8e21183a37ea615c24b0492343c3aa8df0983b20243b9880710d6308461b8d0f18561d5424a8df1183a190261bc0f700fd30763038e030c1637b4166806f10121dcc871802108ee01a407c923f183a343c08180eb0372072c40182ad1be91d568158df7031e414c6f5804918560e54610847700d245b40e381c91bce3794049811707c6) (ReplayFast.packedGroup 6 0x37f420983f50c0a4db43acc78f1dfd1d060118029006e157663780ea8a0731bc8b244a99916380c30e8232872f00bc614436f892e12446ff853b1bf5095e15d8111005e434411fc2f7046907ae17793f682fb343c0bcd23f1c01055e3d087e90f8e1e7487781f305f2095c11282d906dd01d615d81111866048409181251bce024c0ab823f00ea380c16182cf05920b346f88df51bde37b450d833500ce05e46fc85091bfe12a46fd92dd08fe42fa0bcc15700ea380c1668ded02f20b246f781f30576006c06a82c31be205f461d822682fb09040be8d0e82f3055c03a8e03059a37b40908de7059e37d41648def066a07cc15d8c5a80eb055c1cb8df1057a0afc6f78ded0aba1ecc03a86050f6228c46178d0e80eb15743d98157072e37c415f8ded00ce04846f382c11bea0af46f7833503e6048c1ac823f01260aec60d877f0a0637e430681eb146237cc68780751bd205e44ec450382ae0e5c6f882bf1bda04846f382c11bea0af46f7833502460d6433185030e8237fc70087250c122e022aec1211bce055c1cb8df1058237d415e8def066a0afc6f681f305761e7a1cbc125024600bc61983971bda15746fc861f02c208d22aec3971bda286c2ae8d0f0e6e37cc0908de70246049415d802f06161d6411a4737849a38022aec15701aa006c0be43979776286c27d8dff090e0e5a030ca1b0c1a01846f58b9b178a37f21cbc23f00ce04846f380930576200c8719101215613fc6fc860d273e07aa11fc1211bce06fc21441578242379c2ae8df902ae06fc54941578052008c01b839701d637a497481571c0608fc6f8847b01da2a146f681211bce024c59c81571c062a1462b8dec8abb055c701855d0052008c01b839701d62a146f682bb1bd203b402492e9184244ac6874157806e055c6fa873702c20e2239bc029004600dc1cb80eb01da055c6fa8a851bda019c0908de70126049409182bb18661c8439b87390d8a37fc0df86491bf611fc29d91891082164a2aec029072e2a146f684278a1638021cbc39701ae055c6fa8a851bda04840928275040237f424684890aba109c6f382751bfa12246fd848d1bfe14ec2458e0327aa37b413a8dfd091637e43068a4c884f30bc68790bd1be50e5e0ab8df5072e37cc1848a4a872f11cc5428ded00ce04846f38093057644043c38875102a227470183970922109a1cbc1211bce024c15d8473150a37b40338787102a22741cb442989f637fa1cbcdfb1c0611cc04982bb00ce1e1c40a910110ea4a341cb853b1bfe125c213cdf90c1a19921cbc4730062006c214842707320e5c21d8df91bee103c1eb489d88e6126424d84951bf237fc6fd853b1139316e3d9879fa1aa096a285c037048609146f88c511a1d055e0ab879f040204846f38a851bda048c0928ca300ce30cc28586c50c9632b23cfc157040204846f38093057606f45428ded00ce048c0928ca30f0e205462d879f022230cc6ff8caf1bf614ec96e83351bde192c3628429073214346fc4caf9bce019c3268cada31e37ba651cc33194637fc241847f1bf237ec254c6490951328e61985091bf2328c23e8dfa9947192428586c498b7055c10081211bce06f45428ded00ce024c0928123057600c48c48c5b1bfe328c23b85091bf1328e0ab81211bce06f404982bb150a37b40338201231200a4011803708e6318665580ea98b730cc23c84831bf248ac62d93888403008c014803701da09d4075848f1bf9055e0908de7150a37b40118029006e380c0ab80ed04ea03ac6fe848b091a12246fc8dff1bf614ec98682011135055e70181211bce06f45428ded00ce024c15d8c1b1006438c0ab84ff1bf2289c93f8df707ee571c6308d0e9837048c0908487090a37fc2818df8950b306c651461f8c2e187c36247599866185470184850c0a024c7008403150a1d62655d2e91bd11e8e017823285771e8c65581ff05de30cc15d82b31c0637bc32593fe99571e8c1538ca3805e08c264ed2dd1bf530f62008c3d1a1d32568238de48c2b1854ad847a39bda0adc6fa82ab1be200a43d18023248a37a23d1cded056e37d41538037192a0e1c15c8e03092a37ec24c8df90732126c6ff82b11bde0adc6fa80cb02220ccc1a68de70a764b743d188150851325615c86831c05324e39d86b90ca132360e28a4b061237d260fc6090572091411387bb104a1fac60f4c8b88f612142408dfd1bf237ec04f888892a709044a94c3582ce07a2618c2c321e52d7e0bd90ea90e321c46f9499393260f8a4f8c2f91d062d8a03bd0ab1dfd00de4f88077006e37f40acc40b1c0101de01b8dfd00ee11e45af408589ee37e203bcde9006e37f413a807702b237b40dc8085038e072c6878de71bea024c15b916b185f0914700427581ee27c203bc9f10c0a01dc6fc80371bfa05646f680670372039c13a8c2f07ea0f741cd8dfb012e4bb43be427582b209d46f64c2f80ee37e40ac8ded0372103c7008df7048a2cdc01f8e030f0222ce04a8097185d01de03b8c8a84570fe48fc407b87ee106c70091bf1bed01de6f480371bfa11dc0ac8ded010a071c0e58d0f1bce37d407b8898806f27c470081591bda09146f481c9038e072c6f28de71bea0be401b88b3223a1e44822800521561dbc03d860516c500de01b80f51be201dc3468e02806f00dc0ac8ded048a06e41158df90c16)))) (q (q (ReplayFast.packedGroup 6 0x37e403a8de5022202fc13a8a1b1bfa37c43a082c3057a05447018def0f22183403b423f817a37b403a8de50576044416782c91bea37bc0e082f922f507fe05e8ded00f637fc0308de700ea379415d81110aa237ec04b81ff047e380c1678df50382455a11fc0611bce01ec6ff85511bf614e405e8ded064237e4306930e83ff03a403d8dff00ea379408880bf04ea286c6fe8df10e8205443c5880d047d02f66f480491a1e07fc30280751bca019405e82bf1be2286c15d82c51bde02541658df50382200c871832118ce37e211fc0611bce0c846fc85390aa248146fd41ff817a0afc6f88a1b00ea37941658df503820b146f7809504ad02f605e83211bf201d46f28111005e25b468784010f4618141f48805208a08c417b936d03fd08062d984a4817b01ec6ff8023005237f48c18de880f700bc03d8ded017a0b2c614807b1bda02f416580751bca070c1908df900c2379c0948127057604440178c332bee1e4c404820121a2025404b800d1bde37ec1f586050472193c18a86c4840300bc11f40bd80f637b401780bd0402286c6f882bf047f08fc1c5c605046508066fa8201064237e408880751bca02f4afb879310121e3403d8ded038601846f3812700ca0aec01790d1189200346f783eb058a181494c823884030c846fc811100ea379405e95f70f2620243c6807b1bda070c03282bb040243446248c88840301846f381291866286c6f882bf2c7e181411f40bd80f637b417b80750642160c0308de7025200bc4c4823480f737a403d8df1064237e41008e030c1a157403a8de5038601846f382bb006e0e2c04a80bd18f637bc63e82f71bea0d341c0438b80f637c41908df90402380c306855d00ea379401b8397071608fc17b82f9070237d22aec0751bca044415e82c11bde37d417c87592bed0e5e1008e0300f637c403a8de502220ccc1cb82c11bea0be489f87e52bed0e5e0248d0f00f637c408483211bf20804701860d00ea37940e180611bce0aec0118037071609d46fe90d71bf630bc44981e102ce31521c5c07b1be201d46f281c30576044401b91c32169080603d8df100ea37940e182bb022200dc1618201116642d410ec16703d745b46f4407b80ea37940e183211bf2019415d81110036286c0f58d0f043a380c45990b50f0e059c404807b0115087650d80751bca070c1908df90576038e3068bbb01c507ae50d80751bca070c1908df9057609040abcc3b01c7493410e83ea80c3038c0308e03004600a401b82c3040215740308e0300ea37940dd8093064237e403282bb08e6125424787871bf637f44048399187a0f8a071cdf1143601d46f281bb0576024c03283970efe43540f58ded02ae0be46fa82f701c60e2c6f781eb1bda07cc15d803723b90e2e03a8de5006e01847018df101c6055c17b81eb1bda0be46fa91b11bfe286c0dd82bb012601941cb878710861dfc3cd811107161c842c9853b16dd0e2e01b838b0c9a0ccc64e439780ea37940f58ded02ae0be46fa82f71be2038c0308e03064237e401b848323b637fa0abcdf101c60c846fc8023005200dc40a8df114361fa2071ca1b00c2380c0f58ded00ea37940dd83211bf20aec0888037059e0b246fa8def05f20cd40ab87e90336120c23b85391bfe37f434285c121e101860f58ded00ea37940dd8093064237e415d860d090a038c1cb8df11436018444e8d0f05f21e746fa439781c60c846fc81eb1bda183403a8de5057a31d46f740e3864237e40f58ded0c1a01d46f28111004600a401b839701c603b413a823f01d637f417c848d091237d46ff8dfb235e45e2071c0751bca07ac6f6889d05f237d41908df9090a06ec15d809300ca440443a83970c1a00dc071489d864222746fc4397864237e424281eb1bda183403a8de50376024c15d811105ee434411fc3211bf201d46f28111004600a401b80ed04ea03ac6fe848d091237fc8238dfa83d700bc1cb81eb143635146f841eb832e0e5c0f5802f047e1fa20f5c3211bf201d401784851c060b340f58238913b12143f4c0751bca024c0dd8111057643421cbc197064237e403a8023005200dc3f482cd072e2056239847718c10e5e03a8321032e1fa416682011bca06ec0498065057646248228397219d1fa6add94790c421afc095479d85820b1c6f88def14360904600474180ea37940118029006e47f40868df522ca0be46f64321864237cc9728de889530d346f7432180ea379415d8111064211cc24b8491091637fc6fd8dfd0386025c13a90d08643006c25487411bfa0c84a0e8d0e86430c846f887411bfa00c425484d707ea01d46f28111006e13dc6ff81c302a241143ce81671bd24ba4874479d9436181403a8de5057630ccaeb8ded0c3e18740938e031bce121c85b43218e8237f40118029006e0c840868c3118e51d065a08275006212a41fa860509ae01d46f282bb022230cc0e1847921a2024c63d8de71bda049c30f44a98e8241143b784151a1e1e746f684a91be2103c3d0c1791bed12a6017803706420afc254479d882a343c3a090450ede1e4485583f705761e7c3ce8df101860c823cec3f7057630bc3ce807e8f3f09044a9879d800a08923a0c0751bca1d043c7c1c316811d0603a8de502220542190c0751bca019415d811100621d0415f82c1057a37b46fa8def03820254190880304ea) (ReplayFast.packedGroup 6 0x343c03a8737054e0b3470182c51bde0b2c6fa83f701d2286c4b68d0f006e04440a787690106059c03b414f812a286c4b68d0f00c600dc3e087f91016213c33381c5037a37a4390836d1bfe379c2e385b104b635f429c8013246637ea088c2cd1c06121c63b8dfe80eb03841628def00c2286c4b68d0f1c02093403a91871bd501d603080e1059a380c700896d1a1e0934162806f009207d403a96031bee1024acc83dd1472181c6fc407583ea01844b68d0f01c20b1416682a701d2036c03780491bf601d491f8df700ba00d41d0865881c301bc01b80e11bfa43646fd814f022237e20a7c0e11bfa01bc01b848b029d04460708dfd00de00dc0888dff091a053e5ad80ea822303846fe806f1c0201844b68d0f006e0084075848f1c06181c157900f018303046f940e180de018416980371c02008407581ab1c02018424f82d301c237e430e869481c31814239896d1a1e102c0308a1b006e29f470184951bf64534871880910421dcc61196430b6630d46f440619be2018470040c1991a070c6f240bd857a4e9a03dc401186d01864b68d0f00420184302832100f637b40a78a47090237ac01e80c11bf2181c2018e0300fe12543b480bd1bf5030615f815080f7018401080370c12182c7018df9058646ca030c96d1a1e01840378ded048a2374030807b018200dc0f540c18de601c4037853500da0c7c9ea8df912da343c0a9821a80f7018403d807100de4f54070803722e244cc1c4407b92da343c0378ded048a01c46fc806d0182379401b8df5056e070411491bb08ee059c6fe8077a1d637a2030c02112da343c02480371866018403b824504960c846f68deb1be6459485081f5061a0c2c86584730606030461f8df7081201ec6fc821d1d2901ee6fb8df51c06125c248848b07da37fc3a1846b02aa2eba03bc0611c0600844b68037057601dc6f693d5022245bc0758def00f60b0404a87b11bea43bc27b8b43260e37fa03bc2bb00c2380c010896d1a1e012401b916507e637e4a3c840304ea37f4244848d1bf637fc1cc807710121dcc15a90a11bd600f41cb80810182059c0b242b592da343c1cc807710121dcc2018021006e1bcc15a821d010109d64b68d0f080600840248c3304ea0e5c6f590a103ea1bcc61f8df703fe00fc4048773186d0aee01082bb1bda053c15f8a471bd612041cb81511bf112064b68d0f009203041f5c8711bd10f9684a8232872f25b46878403007a11cc92142bb80c2380c010896d1a1e00dc15c811122de03ac6f7807b0f62430c3b482bb1bf2121411442bb92da343c629896d1a1e01fc01f8df70736103c1fa4111857200844b68d0f006e03a42398111045237e44448497092237f46ff8dfb08162a1c60f81bf038a07cc6f38df51bde0d3497a81ef1bd508a62018752822325b4687811101810186010896d1a1e00dc03082c31bfa03ac13a84730932125424d8df91bf637fc8a68097100e438c85582bb0642491c01e8deb148e37b43418228864325b46878245049637b45238dea857700dc01080611bfa25b468784951bf612646fc914d10121dcc40390ab21c6025c24d8dff08e6102c13a82c30d0e08a46f6861b056a087403e42b592da343c0248c33000600fc01e8df71bd642840fa8c3f05ee0c4464a422992da343c01b930704524f9c6fa425780a24302124c39b074637dc6fd840517e908fe027912683ff11dc1fc91bc835737c450d823303ea07f46f58def0492461a0a8cc3309e658fc6f9414f806e140a0a5c18102ca13d42809556822337a413a8dfd006e2d7a060c1511bca008450d8df104ea37f401b807300f622246fc8403018602fc06081111bfe4614246806f1bda142c305814b18aa0f92088c1511bca008450d8df104ea37f401b807300f622246fc8403018602fc0a7811107d201bc3058dec829f100c4028809208a1dcc0a7898505ee000c60941519bd209d46fe8037035501ee6878a1b1be20b0c15f82bd1c0637b46f78609048a1ec43dd880900f637e4201927e80f7343c50d8df1057e37b412282c31c06182415e8def0f621edc42087e7058237d46f481511886012401b81650a120bdc6ff8725227e226c45083330a7201ea0a8cde904ea37f401b8de502a206ae0b390ea82a3286c6f882bf1bda0b046fa82450586380c30480bf13e1044601b80ed04ea37f40108a1b1be230c4701888901d637e42448077073237ea05ec7ff2bf501ee0d58de680ef100c9644075806e01bcafe8def0ee21f4c3b4880b00c600840759165059a0b2c6f88e031bea286c126848124960b7c1b482b480c30434618404998660c846fc80611bce049c0948049090a120c23e84771c0637fc6fd8dfd0c921b1439a85c11af901260118029006e01ec6ff807500ee380c24d80eb195637a41908df9017a37b46108029004601dc701807b1bfe572c6f881110092343c61d8f1c822301dc70180bd1bda01ec6ff8023005237a402495cb1a1e09046f840779bd201d403d8dff004601846f380771be2465c6fe80bd1bda0aec1908df90c1a3084a45927e80ef0c846fc80bd1bda01ec6ff8075004600a46f480492306343c5b08dfc80eb02f46f683211bf201d46f282bb03fe01dc11f8e030c1a31f46fa82c1058e37c46f78bbb17361ec46fe87bb10124c345138dfb203e37da03bc0e9017a37b403d8dff0642)) (q (ReplayFast.packedGroup 6 0x18406880cf009207b4002803500f60e6c6fc414f800225b468780071bca01b4004806101da018c02490c30016213c07181bb22e604466f3810fa60237ba005c0950126002c6f78de707c20892036c0751be2002400080071bca018406a896d1a1e00dc007806d0376070c6f38dff1bd24ba40428769218603146fc8b611c0645c439c82f7070e45cc25440c5800e1e3c6f2408580c2001c6f28de925d2070c6ff80ed12da343c0418c21010901b603a8df1000e37944b693ed1a1d003e0038de500c203b44b68d0f012a024c0628def1bce0f843dc400980c2035c06a80cf084d00060308881000225b46878009048e09040878deb03ea37b2004c06101da25b46878063000e37946fa81c10012200c877878d00da37b417c8111001e4db2036c00112da343c036803d1bd605260fa8061028f0354118406d8002001c6f28df5038225b4687806300c203b4004884f0ed203546f492e91fee051c6f54009800237d40038de500c203540688049012a025c0058def1bf600246f581f72c0637dc087806d0ed2430c0888ff71bd9044617c8224821f018406a896d1a1e09041188dec80db01844b68d0f02a632aa004c001000e37946fa896d1a1e091c0048ded05f22332004cc2b000337d4030806d1bda04440878df71956012404a8def03fa025c6fd806101a2580c6f5800900020bdc0038de500ea37c40a387690f124db20a3c96d1a1e091c03080ed02b201fa087c0611102044400480071bca07040308cab05a60bdc0038de500c225b4687849f080e043c0a387890292059c0a78773104a308c2d981e4829f25b40be414792da343c3b481788223001c6f281c100c203b44b68d0f00c6213c3b4814700ea04443d08df0828f32ac0304111800e37940e0896d1a1e018407680d1019e012461980751be237cc181830d01c237ac01e824702b21e02070c1f5187d01d6637806080db01840038de5043e37d40768049006e1bd444c83231bce0bac0d1400780c231bc33480070ed201d46f68c3b09f601b46ff4007809200dc0038a7b02c9001e6f880751bda0bdc21482ab12da343c1208061090637a49748c2100f61e7c00392270f75030603080ed02ad01d602483ea80db120c3ff806112da343c1f48401195501860368df900c201d424b80c11bfd01d603a8df500c201b46fc8071006e03846f281bb0386379c6ff809b206a051c701407580c201b40a88df880c3053c6fe811100da37e4038806100ea37b4155896d1a1e090450d8049006e06ac6f781551bee00fc20381530f022a443b48097001618148618dfb07ba089424882f725b637d417c8de50a4205920aac1ab1bde02740a78dfd022201b46fc807100c201d46f682ab12da343c50d8063006e0e6c0aa8803012e37ec24892db01d637d41648e03190601d46f68c57124905560d58def013a053c6fe806d1bf201c4030803702aa07ac1fa92db01d637d41648c8283d743bc4b68d0f00c6018450d811100ea37b4155806d1bf212446fd80970efe1e6c12080e9035637bc01b81eb1bea086c390838921920bdc199834d044a379c007836f0335086e03080751bda0aac50d896d1a1e018c088806d1bf212446fd80970f0e1fac24c86671c0507ae03080751bda0aac50d896d1a1e018c088806d1bf212446fd80970f0e210c24b8dff0932380c39285911be637a42d98191209506ae0a78dfd022201b46fc806100ea37b4155896d1a1e090450d8063006e02540f98c012626200c30287c710ea1db40a98df7073605549c483f51c0603a4853825b0cce0d8c8e88df482ab25b4687806100ea37b4120814f1bfa1db40a98df700da103c6fc4153807e101c61b414f822201b46fc807100c201d46f682ab12da343c1208a1b00c600dc245814f1c02008407582c91bde02540a9880318021db4302923f204a37da0a9c14f00da37e4038848b006e380401080eb059e054a0a7ce01029e37ec04b8e0300da37e4245811100c201d46f682ab12da343c1208a1b00c600dc3048b571bea054c3c2924b21320d943e682de82a737d40a8c1c1038a2cd20a7c06d1bf2287c302807500da37e40308e03029e37d40888ded0556286c63e8c8e829f01b46fc848b006e051e5ab8e00822301b46fc8071006e2d0c70181111bfe11e423f8dfd1bf6104c86c867707b90446036808481c319a4036c0e1019201b2071c2f7009200dc0b3814718d903864b68d0f00c2286c03a8ded0556090461d82291c0101b6071806d022211f42418dfb01c237fa088c06100ea37b4155896d1a1e090450d815681c303846fe848d12da343c01b90d902220fdc1fe8c4d16b2130a088c06100ea37b4155896d1a1e090450d912b1c063804164860b1bde1ec43dd90c310121da41f3800712a5038e0708dfd00c201d46f682ab12da343c1208a1b1bca37cc088860501c6380c7008021080608a42418dff1bd2171c0a78df527ba40d20a7c24105f22d8c3db90c3208a1da49b6800312a5038e03080751bda0aac50d80e28223018403a8ded0556286c0888e0301c71214071411181c237f403080751bda0aac4b68d0f04823804247860b124a403c4528dfb1bfe37a42e3864d1bde1ec48618769247e37dc20b84590985038603080751bda0aac4b68d0f0482286c200847718761d4a03bc06323c501d607082cd00c25174070806112da) (q (ReplayFast.packedGroup 6 0x28c4269852303ca04f432d93630876147c1e986e70e2e1c143278e5b0e2e1c1421d871b089e10a400080fb0532204c34982cd12fe0c0c30a4a2789f648d493849d3944e2caa4ccc99913a52936145869294630d6c38b8a309497065c9474a318cb628c451a4a3d8b4a5a4cb0a86ed246a19f49ab4a35965628ce33696929463145432d8b2915a2289e3428ae288d711ac2ad47e5824e06a22b1c65b0fc913862b184e0943f15a4a44495787fe255a467c6d3119d10be217962a94370d6cb2649f188f65432313c6270fb127662b681b293ab0904984498b88fa4f0244cc413113108ae23b822a93131d1c92c498783922d7a2f2c57f2a2909962f2826483f707ec985497b81de58ba4b6c0392c91062620e818892cb1bb49c24959820259f24a9c70728a5254603595d4925f4f645bf48dd85de558a46bc49b180d189e313950888a315a422848b38af2559a452c6f52a6922862b1927a913b1d2ca33489b8c6e295a44cc48b0f05163e2c78e429127085410c81f72ca1222607e8e9291030f74279861f2a5521d602c908490e3104c2e695a123d11e7615c879c830b0fec0c24857a7663f42421c2cb046d21062b583b5254d206e364886f0df6215c3509354902b0d7c9b248078cce21423fcc34f28760bc23f5c233148e56a22dad279018e2234331884d20ee16d22ddd279018e2234331884d0d2a127c2dd47e99fd2521c88b47e78ace0664a7047e58ade51fa3e9c5d928b50876369821c8f9b1d3c2be94688f8352548e747b98eb240041a847b780ba235a3d1c3d307b2015c81947a185d6049c917479fa1c205923cec4850c1a43723cdc67d24791e4636586cd17690bd609182f48f1f197cb46478d878617f23c2d66d0d311e0e2e8914a82eb016c0ba45098a121e0c703476588f64fc23aec4ed02790f9618e831f05960f923acc2cb04711d4e0cc83611cf64994b1641ab8bb206aa3a1c6db0df51d062d2873789a64a2a253c477094d1cd62eb86a1265e194a353c0610d7e5872343c06500c605b2342d2790cd3223c333c7f72ad519667f786568c9f256419445c788360f4a2dfc68b0e3d164e12584090bde1d722c8c6c105de0bb4a6e455d899a10cc9bd84ee8a17423445387dd106a544c19c446b834606a40e98554885310a42358a428a1302843c18ea104ee3ad2281c02f0066531c94183d889532bcc240caeb076a2bb2235ca3508520ebc51b4429946628d2213cb0f0266271a1f6d54d20e90fae2ee85ff0bfa0174893423f851208fa1f3d1c10e7d0f861b0836b17210e5e2448438871721bc35385f086e30d6c131969928810dbe6d1876528b50c8673e912e862b4a2473d430d8236071c0d242f98cda0b7e3769506858b161c95f42bb8ac2161c98b853e856b195c1518495270109d6219920c8493147c28a92ac846317a4030418983122592114c04f0115089e51e9598844b098c1ad82a284471d3c809421d8e9e4aea10dcf2500ba483a0ffc1ff1f363dbc11e8de283ff261c6d2824b1ea907f6ae695990b9a4e520f7c66b125d07ae33891f683570ed468a417d879a222a0acc6a7202d05560aa815912f61b64b2d8bfc82ab05640aa914e82f31a8c34f857112a1056636b8b1c82af176ca9541558cda1b5c36c866b1805054e27f831e82a31a7ca5d414f82662c220a4c09f09264bda003c0071c5a38941378e2a8223071cb11410fa9d2194a071d28d2c6e1942070c06f01c1034632f881a818b197c05385731a81030633195f4810b09a49a3920e80eb098c32b406d806a17a413480618866195a024c71508d244d4237403788f20714427400f859e4bea005c167027a2432004c5bf13160d941b589d4800f001c7ce82731ec5001e13b82711eb1001602b9576800710b491e40019bd2000403081091be20ab46fa82a91bde0abc70182ab1bda032c4b68d0f000631a43b4400380c204246f880031bf200041568df5055637b460e8c58800700041568df5055237bc1578e03055637b460790108003018400080031bf237a497484791681000e03084771955000600080051bda000c607896d1a1e428c1b84003800a37b4000800302ce37cc1838326800737a400180850ee21f4c3b487ff000e37940dd8de7000200146f680751be20124004830f062a03146fc800b1bd6043c03080ed18e1002e03092e901aa03440678049186607d40708df7071607fa004c061000602143b487c1000e37940dd8de7000200146f680751be203540248037260237bc62c81f118d5000e00080051bda00240038de500c203b44b68d0f00c64334001803d21a637ac17b81488013012404a8093022100164b68d0f006e00146f581ef00c203b406a8001001201b43b490c3044a0bdc00587c100ea37c46358def044e001c6f2800f258e088c0dd8de6801700146f581ef001201b43b490c3044a000403080ed12da343c03180e30016213a036c0051bd625b4687803d00120184076807f1bd20564974400580120184068896d1a1e01246f492e9029e1da40a98df7000a1eec855880900da025404b8def2cee37ea036c96d1a1e01840038de51bd24ba407693731bfe13dc6fc840123c201ea002c00900c225b4687806d1bd24ba40a7876902a637dc02e8005103a04246f880ed044e089430280e3018238046fc8b3f0492103c9c48e02800b25b468781531bee) (ReplayFast.packedGroup 6 0xcaa1c6c00b0dea1bc4124835b00e20e342d14645958a21ec558438d91160e3438393970c8a14ac34e8b3a8c8b1a7457345a386b601c4124888b00161bc437a838d0e0e4e5c5708b0b108e15c48bf438d964a2cc41c6870b15ad0e362b6925680170e3438e84d30016155c2c1824906b6222c03885a30d922c9456b856d14ad168e4458b30871b002c124838d15ce1c74124835b00e22b5426985570b060d8c322949b0b45191634d907911ca2c8a2d1c70726662c8a1c6c38d0dae01c4383933c871b1c74269800b0aae160c48c85a70b46570c1c680c680170d6c03884d30e3a570c00585830b46169c0d180230c8a1b24542870712fe21b445393d9071b198c1c6497f8ada0d6c445897f24a622a2542c35b11162a142b68b24950b0d6c4458ad700e21914364835b11161c2c43688490016160c8498b248c8b0d6c124888b0c8a2cc252bc70b266519161ad800b0b0609243224807a1da1a94ac7477586be0c72322cad515ce2c8c4039092844f0d8cacb958e80170d6c1248071044e144c290800b11162cc43838ad50c8a2c42005c4d306b648d428782270a42105428981e50492222c0388a570662002a308c6d90c21002e09e800b0eea395a52bd36b16ea1a14095422786b61c6c26992350a1e1c749ab85e30f8625c494594e70aaa089c30e9280949b1c6c59a4a35a0d24012394c3612c591a762b6936a871b1c5c394424986b6146c445835b04921454038838d16ea2b2456b8acb159e1c1c494851f158d0e3638e8515292e1c2c51a851f071a3bf43f7956b160e2be44948b24871b1c2c58983632ad645fc3f787ed0d361a743ee900b20f20e34ac74a3595b62b8456e89290a3e2b62494cefd1092552a124c51f049119163668efd0fde21242b887110f5a1914592956b15c1191632289cb2ad626e2322c5710e3a04cc849838d0361113e80592fe885f148ca8e42498a36145437384d30e3a570c1ad871b2516587421985830b4e25c40d186450d8a006c2ee91f325aa0a4c05781eb0ca904ae2b88b9480e304ac28f824900e2160c1ad888b089e24a4582429f853e4c6c2974249825612d438b8699053210cc2e7412b946a092403885a70256134c2174a3da716571c7fd8470946b28d4038844f06822c1251ac12b00e209241ad85a70b06222c22784d306b624a4217c71d06b610bcae1843308d6008c00d83d925aa0a64543492995b62b2453d8b068e5345a4349424980e21c741ad8729111604ac227871b049224a426984330bba55142354929960a2b6c56485950b0624a42ed8beb20ea220c446900b109a4f148498be29253134caa292ad08d5092638e835b09a624a401885df085e0924235492980e216542c186450e3a1ca426995c30e361ebc2ee95848f5f084479240719252134c38e85550e520d6c938923525360e8c03886f52b861ebc226831d063200744b880e5146a0fbc1194a358f5e1ca437a84d306b61c749389235253624a418c93570c3a1c5c52694f48f5f24a439484d306b61c74938923525361bd43d7851f26ae1b941818a268f5f1ebc269871d0aaa10cc1ad9271246a4a6c37a871726ae19acacc8a27051625c434b83310a3a539a513c71b0c3e0c8a494c35b0e3a49c444587172236507c16786929117134c38e871b0e2e1694b498a350c921552394c35b0e3a1c5c39485a5150a3a62394ca3d06b604ac394838312522b0c1b18a271116148c3428ac091172adc09e888b1369289e55b851b0a3a04f41958a27136924a651e835b02561ca41b093b5147a0d6c0958729070624a45898b310a46146c09e947b03ca3a72494ca3d06b604ac39482e90e3a06bc2c19271032e24a4ac74a3d86b604ac394838315d22ac456e836b147a2b9c291851b027a26e4445c1e5111528f65588ae906b604ac39486df06d61c7445190750b06221493887dd2bd1289e0998e728e532b141c1872915ae2b2c5578365276a2b54291813d03ca26dc445c1331cb11ca628d8aaf15ae508456a438d8b06512a190c72921060e32095c515147a10ac38e835b0a26134c38d8717111604ac2d29615146a48d4973929a8257222c1ad8a912a6e1c6c38e8a3d085e295c37a84d32b862a4c190817d144e00d4aa9844d063e04ac117941e86431c741ad8a3d09a610cc1904b358c3e0c7a549c88b06b62a4438d871d147a144c37a84d3144e4d5c1f285a712e25872548c51706612a1e38b86990d2612ec0f54a7d96f61a145cc488b86520d6c38b8a87147a1c74219851309a64dec2ad92311116145c91a81e51522243453e4a91a71640842e74a878b4a5854542c6ed0e7e07441f34a7d870600247964a578dea134c1769095144e0c7a51ec5130e2e1454227835b0e3a28f45828b0715921a1456d42b3856e0acc7b8481386620f92227c44f1026145c907844f10260f44adc87170e3a0d6c28a8513147a1c6c2768511144e079452b83310dea134cae195372b0a554c2ed83e494af10ec1c1832b1e5a002448680fb204238642258f3290270d6c227843b1026177452b4a7b86c6228a52bc7170bfe17f414a90f8946b134c2d28e990dda1cfca1581d112e128c6513935692ff2b3c57093c51649204e2ee85ff255a4aca227c65b0e1e1c5c518844f0a32146c28e9363161a28d45948af3075e1b5c9e1444f86b61c5c227865b15a228cc4e98b28889f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2764050846e8d070f9c48182bb0dea22fc38b88f30dfe22143ee8835249e532c21085830e7e1cec1af833b04aa1a0c32b86bf25ce4a72479d5d116862bd434dc63d14150f9e1d083e70a424e921f3c3a1001614841f3869b14690f9e03883a10a42289c15d86f50016529c45f8add0d0a2c4c50f82bb07420f9c4798a028d3701c41d08521144e0aec37a800b294e22fc09989b914f61a6c50f899b07ce18cc5b089c6944f2c2c09989c28a172c4c1b18b590a15274e5848add14f62c4a479c63316c22c3a1f3c62707ce18ac3198a0887cf52a459342bb87ce0e8455b800b157201c45588abb117e066426382bb15861bb4a538a1f11e62afc31989f891e723cc47b95d0874301c400594a7117e0f9c09686f706b61c742898b8107422aec5598ab9157a2ac453d863715861bb450f43a18e3a0d6c0058071025a22fc2898903099613bc1d083bd13a61f9637a87e5034e503407381d32a72074451383f493a7132c0be84ef077a274caa9881b15264b124e9c09d013e245c906891b11fe29ec499481baaa600d42f492c487431c741ad800b00e21bdc09683e7117e2e0428b81e5099613bc28983a107ae006c02b81a90dee0cc4b2343a1917e1c2c03886f70016529c38e812d0a260d6c1f38b8107422b6456d881b15c50e86096871d099613bc1ce83a10cae0a4c1ad800b006206a41cd871b0dea458403886f707ce22fc5c0851703ca144c5af8b9513a5206e31b865b10352e5637a812d2c8e0c0418289550a1e0d8c2c18b2515f218dc9e84b5f87422d7a5c0c5131206132c277959d253e0f445ca969717012e5628b81e50a262aec5598ab9156a0cac25081991df23ccca7381a69703132caa992c5263e49d454981a701ce074c1fa953896ff1b6431986f896ef0d8c59f4b618e3652749a685db2a8d29ee2c38a7a943f1bfc446884d0e2e4d94a6885b6849303cc12448fb86be0be245fc3e706b62b1450f85130b770d6c005807116ee2b3c5578acd0dea0d6c47d8b6115a62dec45f82d30b76189c56b4b7b8b06161c8998ad696c30d6c563871716862d848834a1f86b62b14005807116ee0f9c38b8aaf0dea2b3c5668acb098e287c1d684df106220a43fb884921264aa42c18ad716eb499c39f4a1f86b62b140388acf00162b341f38aaf0dea2ddc38b8a1f15a24d344fd8ad30db218cca168b61a6ca160c2c3835f0e7e2b5a50fc35b1596002c56684c700e22b3c5b08ac7143e18dc4178829111a2124848910521262b4ca678ad696c30d6c00580710e3a2b3c5668acb0b362dd432d8ac90e2e12d44fd84710c720a645b04b75a9020ecc2908ac696c31a5c331866d2ae22b5a1f3c35b16c22b1417b80710e2e2b3c80293b5284222341af83e711c92a1e38b8a8696df458c2dc43e7909a57ac37690930b060f9a5b0c00b28462b7c0cc8b6096c7161c2854b618db641d444287dd2c5a21ec1af82f915d12d7e3369435203e19425adc66d0b0646e25accb0b0b0e2c225abc49508712d0e31995429683108432a4677845e19dca954387870e0b04a1e4b3f871e44348824a85950a17f259dd47b16252ce612e865495271b049fc4a29952628a259ac2552b312a4e31c863d171928a65148a2a950f45a434c4a85a4ea08443014a57a93a5372285c1990ace142a038c51d00e1113606d95530dea43142264a4d81de386a51ac14f13811e8656f89b920e22b722cdc59b136d092622082488b3704cc565424988ea1d7a038c59b0492146c288800b06b601c44db8685139101c63d08a3515aa01c45664a35a0e21a1458d47a196221a1456545a390524b0a2cdc2490a22146428d800b06b61c7438b85a316262bb458886ed0b361cfc1af93650c6244cc58745a38ae2168c9d2869d28f604cc99086ed0b361cec39f89c1136e26ec167835f033229343d0837f136a28d4b164a4d898e137c417888d212219f421347a1875a0ebc4de84ad0baa462c23845a38b462b5c4db8acd0dda166c39f84e106be4eea2d1c5b30d361bb42cd873f06be168c58d907113911a6e58e90711395168e2d1815524d641d22d1d2c30332209c41790ed111a49cc19c42498a22146c00582490e2e144428c851b15be2ba456e8ae713722b64376859b0e761384417888d212219f4572424995be2b7457389b900e304cc87f400b86b601c4124800b0b4614444458ae90d3615c456e469ba6d62b9a2d1c00b0a3a0d6c288888b00e2168c3d08a4d02661a6c58947a18b46002c124835b0a224e5c44580710f4129364e589bf0ae24daa3d0c5110d362b5c589870b02f2585a34dc7070d0a1b5cb0b8aca8b47092438e835b0016144428e85192b4248d42ca888b09a62cc42d186f525364d5c198869a8d3b27240998b108d3704f491a8a4d12e21e84069808d121a27222d1c13d07060cac59d89c91ce648d47638f2d02d248bc3fe8db8871b0d941b18aae8017295c2d1835b00e2092400586f5071a1a7434d4a578b460d6c038824900161bd41c6869b0de22c845678abb2b26281a2d1c35b00e2092400586f5071a1a6c378888b0b462de45cb8c0916aa0d842898bcb0c6259ca2d1c35b11162ba41ad80710492222c00586f5071a1a6c2d188e5ab122b5a2d1c6c907062ba429585a319c11a6e4458b3116462cec383888b07061a6c472497f8e0e14aa472c52b15cd1a6e66e85a38a2e) (ReplayFast.packedGroup 6 0xe6cadf48bb809e23cc04480d5262219ac02788f30112035498881f5119e051a006c8bb001a264a2a7c54f09260e9a4e9c35b06a125be23a8441094a44440544969a9c656fa48cc9191db211fc76e4919890611f477148f3883607d420e88ff03ea23ca48bc6c51227136c26c803491ff013c10c85db2c4d23ce6a294e90d29233e0fa8e87043112ae23d84aa917f01d424a92609167015410c48a183161d722f4c40f07b909862f482610ca521461ad82630541212e04e90e69063024c8ac434b83a20d2c4b847e597562f6c1d98be48fb703d41268969247d1ea636992008f4340148069414828f051c044479580d60134b304753941e082c53c46c78bc61f0a1dcc3b911651a0e04a82a9100516e63a7857d096e1a6423680ff08d116d63a395f28a172a14a4e934689bb098cafa446f8d7a1b04311446988da34ec23443e787ce2f9c32f8aaa87cf197432d8aa287231b742c3907882df1c243858acc82530664394407186c24854af1400b87ce05bc28a835b0a3e01c40058ac715a6148c0f2813d0b3651bc4fd400b8e2e0f9c0b7851506b6002c094814f03322c64584839111be2ae4502836120fe578a1c8c00b02de147c094819915de01c44e081e507ce2c6426e8133027a51bc502414f95be0664562412982de0f9c038800b06b60e4428a81290a162b12094c5230b061b9c28f8129029e271c0f2851f1376270423789b6829f1b9c28f85830252079428a813d1c8a109c0f2813d1c8a053c28f859b0b6a11be781863508dd0e460b7851f0dce0f9c038800b06b6148c1a081e51e0204a60d481a7281a04a401880e707ea143a19cc8df137505be038800b294e0f9c0b7835b0e2e2b9c58d8ad503320ce458d8b230d061a943f78849114e0e442dc82d3093e1a5c331866d143a2cc2341c35f06c60be4598433980e2160c38b816f00162c6c591858716621bb439f835f15ce529c96b835b15aa06643ee883506720cec35682550a86108490643e782de01c400583e716462c6c34185830b0e44cc598468382de0f9c1ad8ad500162c6c0cc8ae700e22c8c34192d70d4b1f7441a83390d5a21da341cad515ce0d7c1b187d9166116ee42692a889c3178c4674447a58641f495443e787ce01c41ad8447159e16ec42488290a4626dc2708515159516ee5bd90928b6b2bb483889ba888f0f9c0cc87170a3e111c56c843f1566237c4dd90710b0b145457644478016111c28a850b8a461e82223c35b001601c438b851f07ce06642c2846f0e3a1c6c28a85230a160794223813d0b6a39149b18db723ce0a54114896f1ded161628f89030332161457088ff0a2a2b741d994f30b0e574457445858a2a11bc31d850a8a831084ae6450b8a3e06642858523088d142e38b88df0b6a0794781446f83321c5c21f89f911be266c83885151405111e0cc843f136a41c455b443f86c21f6c39443e780e2002c1f3852313810f9e502851f15de059c03c81e507ce2c5c28a863b027a28d473243e782ce147c6db8515027a08a40a78d248787168c44243a18786483a14dc3311cad06d64ad8b7082df0a6c038800b06b61c5ca53816f036a2b3c5628acd0742145c56543a1a58649dc84992a91062160c56b87f70dda2dd20dac07100160a6c1d08b1507ce2c2c0da8827258506d638e800b00e20a6c0b783a107ce10fc58a8b0b098e0664a5386c920d6493c29f84210b06142c44287a7127606d4050844708de2bfa285c52115e2424493c8b2122662c9221fcb151616131ca5383ad09c620bc446891b123241d493c86d9164a574459043a182de145c00583a115be245c4898071294e0a6c38b8b090d0a49dc58e85bd0b6e1bb424f85830e7e0d7c4b28a87276a0dfc55c43a182de01c400594a705361c5c1d043e78a2e05ba1d0ce7b0f521eb43d5882b10a21fd496183a10a2e2b721d0c38f07260d7c1b083e70b060e821f3c517156e510c28543a185a62dba0b7c07100160a6c1ad871702de26dc4e089c313720664a5887ad0f5621443fa956b071e272c1af86ed0e7e0c562c1909282df01c4005835b0e2e05bc5678ac5159a0c543f8884b071e424c954835f0b0649a456b431586b605bc562800b159a0a6c443882b200a4b0c2dd8513159505be038800b294e0a6c38b816f15c22c543a981991cf62aec3d287ab0dea41ac87687f5071e55ac1af8b250e7e160c29f85410d5a108419e8255241905be038800b294e0a6c0b78adf0d0a2c740058071294e245c18a85bd1096221c31390750db22c6218ac71724b905be38586c9033239ec18a87a90f4a1eb4443879520d643b442890750dfe1a1c0b790930b7a1a8c352840b01ee16242c2854306720cf404b843f0d8d0aeea6593cd21250a6e15d86f5074201c400594a7117e1c2c38e829b0042246c47f89171222066450f88a085370e8403886f707ce0a6c29b45b5835204a401887e485370f9c481807107420aec37a800b294e22fc2da829b16162b744e988f3143d16d6a538adf162a2bbc502863d0d0a287c58e429b80e20f9c00594a7117e1c2c38e81990b6a2bc4503863d29761bfc4428829106a1d4492783ad08860ecc2108aff163e11bc14d86028b6b22fc0cc807107ce002ca53870b0e3a1c5c34188a113b2161c2da49d995f218f450748a1a9761bfc44287a7105220d43a8924f11420eb42218421160e)) (q (ReplayFast.packedGroup 6 0x1512274c2bb062a2ed45dc833f110a1e444b588e1174623c4b4f433fa00a51445a49523176d093e1058fe905b221743df824e862b0cfc5188a3912ca0aec371879115e60c5432e83790e8e19b43b0898906f62d3407543158ae22384436884915e219b418a9462867f28e451882bb0dc61b3c3a3866d146626242749463067e12e2274c7471466160438f4017802e13a2425c017109512a600b84a8922f005c48b4913802e244a479c01711e525a600b89689037005c40d4875802e21d2285c0170a15113600b844c94af005c52b4785802e1e123fcc0170ff1196600b8658810b005c0424591802e16420a4c0170291140e00b850283d7005c0f54c07802e4362002c0170009300e00b8c3e9803005cb01400f802e003a5fec0172d39097e00b825e968b005c5a24beb802e5a6a5f1c01724e9263600b898c97b7005ca004bd3802e59c25e7c0172c792e7e00b8b9e978f005ca5f4bc5802e435a33cc0170cf12f0e00b95ca9783005cabb4bbf802e5612256c01709592eee00b92ee975f005caa942f1802e0bc25d6c01729712eae00b9282974b005c9a34b9b802e4d4a5cac01722dd2e0600b92f896f7005c96d4b75802e49125b8c01722d12dbe00b924896db005c9284b6b802e460a5adc01720692d2e00b91fc81d7005c0754035802e00d2268c01709a128c657b801705761bb41bc896514721d1c3c88b4b15e615c4518865d0cda1d844c4837b01d62d3625d869705c629a25a5c2bb0f2253145798a31168f196c57549678cda098c4b34a3191c221bc436888710924014a2889730b06424c5a59523179125ce3a39133288a2d3a4b3c4b90e7523c63a386af0cda0f5c131926109721ae439d4841826626ea3f3c66d086609d49e982050d720b1c4c446af8cba23c22f6c6ed14610aee53d82ba87af19b42cc896707ae42a435d86ef2bde4b1cb0d43eda34a156219cc56f076a210435086a32662345215dcaed05762b1c1f68aef0e8e41c419c43ed958e17b45778ad9098e1e444708af303322acc57a85d907d917b600b95d10bda1f621f6c2e90dc21abc39442bb95da2b1c4b983ed17de1e4447082bb177e2f0c54c8bbd0cba5a344428b4d26650aee3c88b470e8e1f9c32e82bb15351f9e57b84c711c221bc4439451200a1f9c4708897109a19b418a874722661cec3778b4e8fcf23845e494cf0fcd2d1e3a38bc7057706645ad82ba87db0fb43a38b69168e002c38f4b69802e1d8433687470d621acc01289890e7657bcb03869703b20b1c8a14b4d8b0651448998bc0968f19b43a3947d0a7928e6336914e92e70fb44b5c4b712bb1d1c92d482b802e1d1c2cf925128251e6e163820516de58d21f6c8d107d912e690689732bdd0fb63c883ed17462e945b386eb11c22eb45d484c7175612e45a3895d0eb71d1c2a4c66d0b6a2da434844b98db21764174875a888718e43158a3887db1e444708443177e2ec45e184b90cb615bc437888710560fb2221c4430cb615943cd879111c225ac5dc87110fc22d345db91332b9a1f64acc858308420d7c12a85490d5a0cda5a6c8e128e925ae22183b50cda196c2b287470f222384348849f0a7a10848a0453d802e19b43a386910b6a1d84649865123fa1ae44c444438f361e445da8b8d179e110c3758bcc888715944b584430c6628da221c66d098e15943a3935d110a1f7441488350ea2110c29e85830e761ae437795ef27d22d324b5c66d12d61d1c2da869105a62da4b328b4c96d3005c377937d23fa1cea3cdcb6d16d62da41da865b2901158e2b1940a8dd71bac2e6879a96df1aec1d3854f24251d6e3ad888328a12d8600b85dd0866195c1348b6112260f3c9074b61802e10cc2ee865704d258745a18993068e0f3c1df969a96bf264c5acc3bd00db0f340364993802e58740cf928b086615e491290630976264c0f582670ca92d0e00b961d03424a2c219834d0cb2195481a84bb015a173a555c263294601d2470c70711c22be2549c3d126ce13ba543c0bb2686014c2774a8581764d0c02a860291c3238453dc747146529765dc9517179d296600b89132c0a00d21ebc5750b321afc35c85550c92259a036c01707ae58740d0806c92f3005c7f749678b324b3a470c0170e1219b44b388f311c125ce2f3960a920716949b748e18e162b1a46ad0870b791526384901a81bf1d3ca2b406f821a4592035c3fd1e8d009e2ba9294804715dc9514017804e240c00b80df0a9245b4035802327460cc428a93a48047240c00b802325c61454198406b80de01ac4b98f171af608f478f4549804e01bc0358549120625e2013c02711aa296428f88e094b3005c37b8903066128ee05f807c9083196c42048b58cb617648204017802e22d4481c5211205005e0b389030046005c51d813f0a3244da51dc5131205289e9e986bf2515287e362834f2c75287650e8a1f181618ec5e94a1f8c6a18bc5e74a1d947629643168a5c92af255c6f095e71fe1276636086bd0d861894a77947892af3a244ab8dda932712bc25d898c849f18bc12744e98da654cc27488748bc317840fa85fe91ff0dfc14648f38dda0de43a382df0d221a4c39d837b23091f7e1b08da30fbe2dfa467c44110fd22ee38986908953026c9c6415b89522c341d78b00828f12447a9408980d6013c0fa815b11e602240a380cf01aa4c4445d861711fe) (q (ReplayFast.packedGroup 6 0x180c2ff84e70d821ae41f245a18d8216824cbc021132d27d611495c70c0518f64fa86330c7a27824fac9a30c6226a24d3c6b90639265e01a8be311b30efc2fe48138c060efc5d545a1a9da17fa060c0c10a921bdc09786d1004214dc1e584cb253e1bd430185fd00b241445f1816110250c7618f85a106390306010812f0d0e0efc1e78baf0a921bd436885ad114617ec54a940f0bc255bc1af80c11739228e792812e91370afcb1f473f897612bc0754687a41e04ba2d6d587143116862f0956c8a931bdc097934d1b6e01742ed86d10042152429b95b909962d122a4c517025e15242ed934d11c6553a070c5db0de61b44010931f2a8a03845a495268a9300849a68db700ba0efc5d785db0de61b4401095450f8603849cd430f8dde0dfc2d0873e85b71d1c010854885af196caf8412f914604bc90b830f05b604bc521899705ae110a16dc30f132e110c097862b0c7228b416bc6d728320b4c8da412f9146222c097416d8dde2622097c30f146e0bdc4cb89f5134e16b452186870c66249493c888f0fee2234426879721260e4c599858d0b16093416b82db025e43440b64687861e27d42d68a37134e290c4cb889b11b249e444687970d0e223c3fb884d0dae1c1c2b6909328c216f4a0c838f0b1a162c07c83670efa197c86f49f5861e265c3158639145a228c1758a530ada4dac4fa82632655228e451830f144219b44cb48a3861e110c06f830f114628844cb87470d2128865118a210c6629f2510ca210d0a28aa451c30f0886008424f84b514a2228c5144a51861e110c25a849f17fe28a64cb8a230b5a28a493c856b2779288e315863914461a145164a43973218cc5154a37861e148422149eb8ae62f624cbc997146d16b62d68a50934f269c31989ea93eb18ac31c865d13e928de52d8633181928a65f286331485265e315863914bd16b63198c048887226c221889b0b5a28da102c2050ca9188601196291cfd0fce33a83f30c4122ee35f85549167134c2d395388b63034c06b85b091470dfc1be84b08eeb1b4c26686c48d4b1b4c2688b44896312c425f80ea86e70dcc1ba80ea861f19ac18744298e261a62187c429061d19ce335842987de10a230bcb4b0d2114d62bc85cf0aaa02b44894319853a22cc1504311896603aa187c30f09961b4c37985350cc619cc59e80c70b060c6430e850f0622185218cc30f0a6a198c3398b3d0dee145c1988b9d06be1bcc18c4535861e008428b86a524f2223c3fb830f0a2214d4a3c84f70dee0cc451481e5295a0e3a29ac6f706621bcc29a8583114613ec3ba4535861e14445b584cb0de614d4287831303ca52ba29ac6d30c2e1f0a187c30f0b0614d43318673018e2cf2352c627167914d618784f70853178c6ba430f8cd644cc1878a290de61bdc29b815d08522e3431084f307e614d430f82e705d62cf493c88850fba566412a953f168d14d645d80210e261a4c3bd806e88531bcc469431b8e9e457c8b687cc861f19ac187431986320c6c27f8534861f2e2c1e9851d2a3e1bdc1988b5d0852265c18785c31e5d0c3e5b586f3170e0c4c18786a5171b1afc30b850e97171d3ca324b8787a62d742148fb9141d2dae37993d508de054a5aec6390c7a2bca5a8c6d70ac2161c8304b4d8e2a1a4a5a4c6bf0a0a2e825a3cac70c6e2b4259ecaf90c6e2caa3e0c4cd0f8105e609981788f831b4c3e04b338dae49e4a0c888d049a41b23b3c7070ecd2a565d7896894670d6caee4a31a82a5244a9049738ae2523243dc57315291cae2b8857317451a963e18d7485f70dacae4858703321a9445342e982562bda158c6f103f904ae15d81b5025625cc158927914662214441888f0fba1cac3fb962d033255ac5c442b1857628c2095c2bb036a25cc36d8b3320ea221444187dd0faa2d1c0b38a3114660ba443d964f263a0bec0f982b1167a1a1436d9075110a2384095948d04b2440c8db4b478a6e2cce4b982bb16652cf6a108b8c966706d45189279110a1f74519887b2842065c0cc95a1171128cea108b5c94634ed45c8497385762d445998685167925ae21b86508e570dac80590ed0e56160cb1681971cfd259eb12952a92b715c42b38bb087c319fc34080ea836b06d459e81b507c22d720dac1b506c2256c5a84963854240fc459495fa81a0c8a47dc6cb126d12e63a3866d0972262215dc2bb0a2a0cfa478cb6b0f09222e37783771311212633688f28f231bb43c848338ada1bea3cdc8fb071d16b63198bcc867f2bdc19f85ad0bdb15b457845ad8b5a0cfc3a382bb0bda2e345c5879b0cba20cc0058a8c8bdb16b419f874705761b4c3768af30bda49bc2bb857f0f2120ce32d87a917091e6e36488e12c1e51842c186d90db625ca3c8c74712cd16b657b833f0e8e0aec3c8856d0ace16b45de888b0f511e4619f82bb15e62b643a385ed0dda002c3c887a9168d17b636986ed0f221abc17c835f0afe17b49b247918d921d1c470886d22fe22141af94510fb21cfc5e4858326651b8e41985428bdb008437687470cda0be438f85b50e762d2c94044b98f3612e22d6c5730ada2e9a2d2c5a50bd915162d680ea89d30754287433f8a220aea18ad0f715e90aee4688315170e2ed44af896305761e445dc833f110a2234447884d0fee13a45d98545087615b4849838f072616f423c81c5055a4fc22a2c8e1298a) (ReplayFast.packedGroup 6 0x27a64f48aac9863507cad7855693af00d421b865892d7275c04e897912d600d2617c2cf058e194a615c017297530863508c1e97d3175c60e4bb98bb2183a550caa11839231e2b88bb88b4b15dc28985a489731d1c33686ed14f612e439d42e98dee18dc06f82e8908f196c388436186c2211c4634aad97d2197c5564bf991822a3a035cd2b1d02101c0354bf7aad65a443f786630fba4fa4afa4be78b06198c5134bdd86a20e245ecc35103a20d5a5d4c3dd23921942550c02f08d51f961d78aa10c621f925cbc051010d1306260869896f34dc401a4b739ada30847974827889e209a5aac6090c0e3e221b0cb79172e0d845aa4aa78e0e536a550c6310c6e2fda54ecaa70cb6197455046af8d5e2ea432f8a9c875f2f741d78bf8954f2a9c32f8bd895171c1c3858c4b16e6029c54543af875e0ecc5f34bdd87620ecc5ee49e78cba279a614cfa31f5a09c471d4b3393322ccc4a04c2187fa3cc260fc6cb287d3076aae8650983700c42bb843708d5304e0b88968886310c432b4c0f89261952606c435246d302eacc83dc981313e43624c0589061c325f8d3b71e991f8e3f193bf07fa38745f84bfd9c1e3aec1388ec097e3396c1fe8e5c97d719ac4b3959897cb15cca4649e193c236525e6cbd10f0203bc71949e593ca18243058fd693cb3df43038f8693c71a445e6865093c33df42008f8093af194c32a809f12f1274602d83d89347268c4f089e313ae2744ac989e497a7091478d4bcd88b656aa5e5c46307a5255e01d80390001028e051895692e325c45e6485790ae2f2c9e58dc0979f041c0464bcd9b8a3f6c2008fd4979744b41fc8dba979355b418f4bc78d9a21f442c83b30be21aa44a14a2397c6288a5dec9bd0aca27025dcc56717e12e662b98b98976f159c58e4bb58ae2159c5844bb385762be25d8c6ef2a152eae1238baa971b2d9482f900694970b3439e438b8df22214443885507150de600583790547027404c82a286f3002c3768965051a0de45b8967f01d50b7e8498a4b296108de11b961905960b7a555c9fd0416299a20fc41f164915162d78544943b1ae45c6412b8dee04aa221c443143912ae07c84aa8fbf1b643ef41598d3e056200ec02b0039236625b90268dc30d6c55540dd81ae0372187c749061d17962ef88d8899f133c2f242b5856a194a1c5c6cb07150dbe370836e9757018c86647f98ada51321a2c3450ff103462b980d0858b15841624765855e1d923f5c09917f91c3620196328a070afc3f54085813a02120acc70d02b1007600e85028abb15e42ae483f907e2faa12fd6a704bd037606e8bd2974f5a5c5e74ba3a96e2f1a5d0c74f24dd2e662b38afc97233f2c7ea83f91fb52e1e4cc865d132105e636481792c2d0a5e52194d729a502de14b80b696d741d4a0c888505a61e9ca3582a4856f0adc9114b5d8ae215cc57d4b4b8a4255e25a4cb4b0e752d1e1e38602967b07448a94b338c56265253ec5af2371297e29081e494b7067c52985590d863dda529c19f0ab5276e5b8828909a926564ca89da93b31adc4ec46798e8e57ac33c82de93d715c44f5428d86f60a32322c6db28e5053e0a78644945b18ac31c8a2c948315cc2b68a4094a3401444787f70f42517ca904a438de24cfa51bc95905491f961d787e4945703f415049a791c25a345e540a3814634cc6e784051bb125c6ab08dc108063f42452c4cb0aee15542ad87750b4e25c2451c913033a3b42352c35b0d0f28ac14e45fb8e9e457a060c6d10bf6030233dc0af08d919d62fd8a9489cf15c42b68b0a85b707940bb401785b6005a1bec37d0cf62ffa05ec3c101790fce1e585fc8637244c2aa412f8bf625a205ec5db07a21a9200bc0170a32005c288812f002e1d3c18d949d0cee0fcc34c82e31146084405e868720b22f048f743f3802e0c6c097867707e61d3c1cf80210982139c349920f239222940f544e7802e1304097868d09ce02f4afa44e7802e12cc010831b16e204bc33b83f3073e180c81288a487e704bc1cf874f0bb6139c33a83f30d3119d6097934d07363a1c33a8021114a2dc233bc74f0da2457c2be8f25052a4a5218dc12f002e19dc0ae81630636269c0198a36934f04bc00b867702ba058c4d3831b89f60c6a51bc01f042656da4d3c5dd09cd19de09780170cee483c792805d0e9e269c89286990dea1b4410988952ab20f5481f845f144313c483385d4934f12dc259839f0b824a6c1fa9025250d19de3a7818307e7176c33b86f507e6008425b84c1073e139c07583f1114916b636885dd2a89107e567836315c1043e98d810e863b19bc9bf40e1846653a4a55401781c216b437b812f002e00842c886f506620c740b084ff09ea142c4d38895083e286620b920e883f1b44010903f12a22e9420f49a78042180cad48ba48c7b08cca74934a81c316b40978017269a36dc01085910dee03822d6c521002d152632f8a6889cf17f48fa85fe8183139c36240178dee030454880c10a9216b431e812f13ea0794adc86d100421bd4265801702c2288443a903f006a525402a940d02ed005eadc8021134e286448680170bf928a60e891768b5b145c060c549018216b409788a30bba28a2515d455054128a637b812f073e17f4956805d07aa0e6caa08583018e198c3284a23975e4b124d3c6c1134d288601086030bfe0f445f14a198da2)))) (q (q (ReplayFast.packedGroup 6 0x50645fc48f3918e1be44428a790cba4d4458948c5857605ce33681729177139c619482b8af204ec37048158af210cc83986b50d66155476893d303a619c40f5867b8e7e19ea3cdc57f099a10cc2ae846b075a00bc5f485f08e93441444287070d96139c4364743acaa31549a446e1886601d437086bf16851cc654192a915011b6e13083188b3341cc35a86b30ae5165e21985b88ae74f4c94584b98cc643d2227d2bd089e214a1e1c2630ff10cfe19f83c30c5618dc63643c3956a0cfe19f86390cb604b410390f717d6282a19fc5730cb604b41038c2082df0d7c5d8412d82de3c940968b0086731d1c49a43218842095432b41799106223c80587f7064105be0bc833902de165c1e18017025a3c945ef833e878704b4792892117be1b4c3648abd0786254c595866d11e612e22cbc12d1e4a248419c816f0cbe29cc3988ad10786005c3a1896511fe14ba1e1cf25025a1cc45689423157905e6288816f9e4a04b419c89eb02de05e400b833f867e1e6c1e1416f9e4a04b419c817918ae005c9b286ff06be223c17c87f7165605bc296d56b15a105be175816e878755d4595417982f20ce40968f250a3a2c7c5868abd0db652849da94210b060d7c8548b2a853735a42968025004d05e60968f250dee4d8c09e829b002e0cac63283c3161a05e44e243c39e4a04b49b1829b002e0ce44f5865f078514b62cb96950d82007c63443c3957a29cc36d800b16d50a6e792812d027a4d8c37b83c303ca0a6a1e1c52d06723c9409689eb078655d451c8b2a87873c94096865f07861664568830f0e872ddc595452d827a3c9409693630dee0cac73c43c39e4a04b453943399e4a04b457142df80160d720a1c3c3220904b616f8143025a0ce42968017292e55d44458b06867f1b243f787f1118a21b216fc2df02861cc44f34143828604b42968adb12122c1c3a3866d26fa0d7c1c787f1110e189ca288b028673144416fc2df067e04b4296801715b60ce4377881513110b7e19f8bd705bd1a7eab58ac8867f2d7419f459985d6165a19fc12d0a5a3c9416f833f05d6165c47b8a008b2f0894b4a929124be35a4310801b03a20694b2988bf0b2e10d445d433f867e1b24583893b110a5144a8f8b02867f0cfc2cc430f8e9e1bbc187866d0ec21d0a19fc909067e2c1a2ccca3913d10cfe377830f0e9220aa16fc12d0a5a005caba91050cba223c3fb814305d62b6c535816fa4be422c6b441438a5a005c0968adb16ee2b22096c1430a5a222c2b9852d002e3c940b7865b2aea0e2c1d683b1176652ec384869f163a1be42bb84cd004622144468525025a1e9c42682df164905be296801718cd050e29680171e4a16640b7814316b905be29680170b32196c79286f707160eb41da83b1067e2444557801718561a7c0b7491187161b244888c43110a51443138c5a8b33196c61a8c708287525c5cc830f0b3214940a1416f8df205bc442888d0aee133401187a7109a149409682df159d319e32d8b5d2aea319c1c54c71a70e2b5a61ac573155f1c2ca5d482b8cda1d0e1be882b0e7514b63a1852d0c722ad247bc63914d6279c61a47438ae6196c296863907160ed461086f7065223dc677874291ef55d479288f71586298c55b8731155e1c2c37d86270c8931be12a953e8a5b280432d852d0c5615cc4fe802113f2282c3508627141d14b679285730cb60e2c1da83b12aea1bdc4fc8bb314061d0c296852503ca0cac64d4c6d960619cc5754ab595b62ad4b39835f06ca0be45834937956619cc55f46a18d92254a1c5c6c907161a8434f893686732c945898339160d306e7f489ae8f2b1e54028802296c35a5c5b047d38c5e1f4a52cc4cd1835228e00d88a28863179c21849298ade24a2352c0d30d4914d606785348dc7159c37148a381b2228a3f5c55914b10d1604d83448c4303fc3f541439cfe050c3104c6b91360c8a49dc93b1591286e1318a1b212d30d61058c20968309545a0473184c65a545f98c350036007c0118c690d821cc49484c6980ea22fc21c4c67876a2c4a630d5c92caa0d7c3318a3297770d245dd4c2182b2308437d4c5b96060ed45874beb8bc62faa62cc3b50bf12e460538b0693cf197432d8a6a9367028c0c98b908ab3026c04f8558936326cc4f389b098af196c32f8a7286372f0418d43e582c20f924b7c0f312dd315633195ec98a75a5c30185ad07810c762ee8657063a57d2168c26705a1313627287511469288e2068e7887830f441e08a228bab13c42ea45058a0a59aa625c6d1177d15262a48aea988724ec5654c3f820a0a9261ec66d2be930ee3c78a0098674d8437d4c2f83320cea15ac35b04c60ad2526d11f14992fceb4a80570449077e0e980ea83bb07740ef81ea918b1a7c84740df8cd6037a2c7c1c30b1d001e04e80210132001a297cb710b69001e003852f11892f860c0850e948b0f749c4865493ef291405389f685030a04a8794c08e6313540d244678e6225aa05bc055016d0b8606a82e1058e1a1c15084670d2d2de61058c1e916b0ed445a42358bc208d252ecbf3076a2f82256c4ad2065012602495c516f1292e1678c308d771ae435d8c2f18610ebe1d78a5c8bef1b2c2fb42cb859619e23acc7470cda30cc4c4423984721d645254c378ca619542f38438986b5a5402982249867480c39d407b807a01ea556c1eb0ca5) (ReplayFast.packedGroup 6 0x19941228641031321a44394157a41e4a341ce8f252bea07dc79c805d0bba3cdc0108c9925ea0624798822d21423c6c0ab8ba9204a2f6c1fb8f330a0e143407b847b1e6a3a5c0e18b36845b0e7454a4189a51a57d479c8f25241e17ac79b83df0806022417b8e87148e3c6c11682450f39022679b80892c4a3c6c12282431ada08fc7934089890a198c79b8c99031235b40448f1b047e3c9c8f8887316fa0fdc1ff8f33020e122480f84590986564401341898c0e100c32088671016181c24296251e360ae4332417f9e6e181c2f5801708321e4c0bf863f10ce1ffc60c417f85ee0ffc1fd8f331e5e40840c4816702fe395c0a68e968833181c00b8809108a0614797863f07fe1062116c5eb05723cdc00b82f70c0e004c1ca822d1e5e1eec42286431ada18fc1fb83ff1e66122422c81072042177495685290985106620c8f328c870914201864288eb11d421e889e894f0fe425348c188b61c7a45dca1114250a0616c828090933cfc2018d70907f46b461f808c902b03549034813934a23544d047b99cc235dc0b48e9a887f26744d0843f133d1ea603180691b791e8e7be84831f051e8600b887887934ddc2fe423387920eec1198ba486a34c6cab683508f371b4435f85df07c91136a4e80350422204a1f2c6f5175e0f9401a423382c2166422682328d0f28ac34345998dea16623cac4332ab11d269798aac8e632ebc06046db8bba4f4a087c1f5021d1a862fe85ff00ba25a2347c3bf079e2eba32cc6cd161918de0f5869085af1b2c16b462192861aa447d460da9f226ba2f3c1991635166617795c08ae71b4c3ca452f87662bea057c00b015e205226cc2eb24bd10ae5f683b517f50cfe377833e87db0bac1bb925e87b315c44df4311821a0c421e6c3e10ca50f161bf873e87733f84746438ba9ea195c33f83a686ab006401683d92b890d163a3866d126a262439d81d90e7d0cfe1bb8ff486571b0c4b442e997d6110a168c1090951089681f803483f700cc9e441d38cba2de20b9c5711595053e43c8be727c904ae0cc923881bf3f8c3068f8a803b007431b833f0bd6231406f833f025619ac0f78b8b0ce60cfc2f193d3003a18dc56c8ab314d22be4a53865d0d4104ae00e86390c560cfc516812b096a285c5288b2e82570074516862b0c6e2f54a108b4e81bf007431b85eb02560cfc0b9833f003a18dc31589370c6e17ac095814f0c56037c33986f716662cbc58c8ad316c62c8206fc6370bd604ac31582e901be198c59787a115c9053e3158433096a57345978a5115c904a6216865481630d6c1318d69044a10c404c80b105e22e8ca188620803b0cfc00e81290ec21d1c0a7835b04c6286c906837b085a14ba0a7c33f025200745b487470cda002c17c8a7d12c20b841c041298bd60cfc00e81fb03a64d8437c8883111e402c3fb812906b6098c9948431029e2c9457487f907260bc416980b110a1053e131843106b61fdc0a782d1167e1fe41af839306aa0b4c1a242d195be3184558414f85a22b82094d3610df2223c3fb88850fba053c1958b1d15ae04a4561432baad6569c59f42d195765054a90866305a61b6a0e9c1fb067e007416880af886615e409d84d3085644bc94581d3065611b4057898d03d62ce2195c68916721cfa168c1fb067e00742bc813b001620520a7c14f15d10a4e25b874f0cd6566434b80250516088a0fdc33f003a06760058223004a17ea0a8c26317b901b670a84b70e9e15f4219881520c611b402b80af05320a4c34b86a70cb206740f5401d867e00743a3806d0f520d743b0884880db0cfc00e817303f60cfc00e87410bd60aec03686ff110a20a453694f714dd01b65f7865d02a201b20fdca39003901b632e86f9176a2214a46838b0e120ecc584401d867e4d84195801d00da29e42bf86f9110a21542f5865d0f461e6c09d84cd0a262d7a036c33f003a4d8419586f9110a17ac0fd806d0df2223c3fb888d109a0b42036c57f02761334289928b0ae6160c2f393e5132201b44c941fb8e0e15fc42a865d291a529c09d84cd0f36264cb0e8573079a06844bc401da6c20cfc00e84b503f6231c83183ad14f219745898571071507ee00e936106561be444787f7111a213419f85eb11761d24aba81fb05a31cc49a28a6683f712d42bc84330772418c2368469078a034ca9480ff03f6477c41f8269174507ee5c3957307d900769b0832b0df2221400e8a790d96197458989a70ae24d4200ed36106561be444787f7111a2134442882911761d24aba801d0e6207ec9a28a8e83f729a40fd8365118107ee59f88c0803b0cfc2f5857908660074831846d00ae0f642f384d90ae5007619f84332b9a4d84195857902761d24aba85eb0976242426988f31686264c52985730b3207ec00e873f03d61b0434787b905a124261ae8b870b324f9434488f78b06289a3a4c70f0e9123ce269912f14a60d1c0f5865491771c1c32e88ba8657144419547a38df222145db88f28b2f13345ac906286570cfc3d185970656231e46386f9110a29e4479d48d0a631c2458e432b8dee0cfc2cb8707220a2ed4442948d0a620cac09e8a228f4723cc19f84b70e9e17ac47086f9110a220c447900b0fee1e8c4ad948d14fe2a7c5188a8c8f4710cc83187a30bce13642b98bb291e70cfc2cb86f9176a23cc44295750e0e20a4a4685fb05a6)) (q (ReplayFast.packedGroup 6 0x41635e86c310ae0c14287408586b6098c8ff4009820e50440048439241e3c9407480d7092a0c749d386948013041c00486950c9217fc335810f020e002434c87150e96477c34a86490bfa0aac1e394110c9a19ac5228085052a17fc02e8ba30cc60bd417c81050d0e0a84194804b084605fa082ce7f0b060f1c2668a87036a041439688ad0fee2e741c78ae6820b52645988a8b297a0adc0828e291c7238dc1ff860b17a90ade71d8c291fca1bec2258aa4836b06d44ca83610ada441c4a042ab85f2041c00486952822193434c874b0c9217f433585ff23be01745d1829507aa0ca4155841b084622ea155cfa71ef23ef47e085e908360aac07c8fbb1b7211dc3864295813e041c00486950c9217fc2fe805d2822312a042c10700121a5432485ff0bfa1b442a985070d7a4d64042425fab6a2b62042c2f5020e0024042869528220be432485ff0bfa4ab4326851703ca13b411491df0bfe17f402e8ba30d321d2c91a86950cd629141b54085820e002434a941105f21a6432485ff0bfa0bd46be81970c9a477c02e8ba30e2a097cb2581210bfe477c04286871e1d02162ff85fd0d321d2c8ef8f0f06520a849bb80fb0109097eaf286990e9617fc2fe8329245e2d2c02e81971822068c9bb80d3218202164868423087d0026a08809f0da200242a98f25010a4d342ed805d168a4284335952a811308441078034810b3c94004854d0da2021414a828905c902167928009010a44f478781a2810b097c7928a47016e00242a6855305ea0be46be8107013e1b44a23819f1d1a22e421a85dd241e56040758c510d8a4ab402e8bc120ce03b404281ed01120adc29083270dd20cc215bc3c91ada24341fb895708221db42078f3708320adc5e9847911623c6c9838f2c8113483c2ee86d10bd2052c5a58d6d01123cc215bcf831f7e3f7c15b8fd288333ef47c08fd11fb60acc911441192ae01f212fcf25001215342a982f505f235f4a088107013e1084368949508220bc4a23825f17c600d42fe95e50d8a07dc4a48a450ca6198c1d684190dce2a444b8454797e235ea20cc41915b22be4a499519156510467928411052a0d72208cf2525ea00242a686d105cb16fcafa427b8d721b0463595b2801317742ff85dd00121c5c38e827b24e104165c88a788013104434584952cae4ab417a827b013e002452b8b7102be297c0ed400988221a2ca089657255a0b0c05b85fd00ba2eb417c82e520ce44f40828f0f00ba027c36880090a4214365df81648013304404f8521177e0c9c486800912a91046a0885dd241e194c02e8bad25e909ee2a885471e4a041c34888bd0c9a0a5413d42d18aea154416893c685eb041c3a786910c9212542fe937f0c9a0bd428c92ac85eb1d3c3488495224a1a6404f82f502121e142548e7e85eb1d3c34c85ff0da2009c14a8575278e154413dc35d11720d62083c5dd241e041c25e851111c5041e9078417020d090e0fc82f4823f4bd43494107a41e3c9402e839d09124dfc2ee809f102a041c6258ff6820f3c94244920f26fe177408386d100ba027c1ce8bbe8237046c08f8ddb0486366a08fc24d04823e4208dcfb31b6a09147ba4107a41e0e7424486d10bba3c949bf88e3099a104473f850720921b54261810d020e0404076914b0dce046c0f681f7041e0ca4211811f1e6e3cd415981c504f636c47d48c051ee509ee3d4850d0906169c048827b21bd169e713870d1a3509ee520827113ee09ec66794608a1b3e7c3e78e30823f3efc6dc8fbb1f4e3de47e08483023d046e17c86d10bba483c792848926fe238c26684111cfe141c37386f1073a4124261810d020e452c6008517023604840d0836b865a108c48689a3135a26ac4cf89a9133a18c41b580df10f1141e362903f024e3002208c489013e17742088a190a0e130c083920f1e4a0174368848926fe027c1ce85dd08220be42838bbf1432452c40a834111c62e9c2a7849f09f2145caaf8bdb09f613b428683310846243445d8a411025143636893788a0f1d3c4a78b6c8833238457b8aeb14d21b2406844118912483c2d3937e87bf0b34b1f8615060627621c0caab15c50b769c4921f0d210af642483fb081235ca146c66d0e8e1d8429e85b512ba0434244828d057a57bc35c8b4913110af615e8b950b5642a41bd92f302590a3629e895d091216d4086866d072e30dc01982bd172a0a3413542b9a5221b0403a423f8d5631bc39a415186b61b4437085dd09ba098c9d6843117460bc4167929109aa0544804952c845b002c90482a483130354069838082ff0e0c45d8f2c82af2214441883520161d0a078c0f10d05047e07a82ab0e19022679b8403002e3c942ee85eb02ae3c9c04486470c7e0914302810f1e3502260448f37080601cc3268f21241e3c9402e8021073a2ebc17b8c9910ce2114861877302fe3c6c523861b263e42cc70c897b0bc2300c092811f121905fe3058efe82af02243268f21241e3c9402e8f3700420e7400b82f70bd60aa407a824d0c8e219c43490c30fa245cc16e8f1b04da1784787803481133c9490785eb1e6e3ce4afa928d045a3cc424286070112005c0bf8d6d02ae100c79382af0cca062431f422da41e4a3479295f503ee01742ee8f3700423264116920f2bea3ce42ee85eb1e6e259c8008ba9204a3c6c1fb84111e660ae43048d6d08f6) (q (ReplayFast.packedGroup 6 0x144409e4065a2763c6a021c0a900ca3abc0218f7b1b2a05a473584ed124d02a60218f7b02ce003412b40659e3607240b3800d03c1010e0b3800d00860fdc203808d1b29010e7138f1b02ce010c03280d922d9019678d80cd089203cc032826d139e48b2032c16724523c6a021c0431b2a3dcc713806508921de4407882110fe27c41388f871ee219340c68f7e80cb3dcc16a8d948087389c054804f1ea23e142f78065008610547be406582ce0192021c44900860e541db81ed0ff502a60b380a8819b11ec23c8f8717863e0a054c00d218101ee8d68e2680cb0234006cf1b01ae034c06a8b6f0212389c7b980651cd600340678013835a3c1a006c00d0ef2034c06a80d716de389c0818d95007203342568f8101da48b446780a91ef63dfc21d937e801b019473580d301aa035c5b78e27020636540068f830c2a438c3b6897b02d23abc27f8f7d002657ec03d406582060424066800d1f060c3478381bf0846019407881f901a6035406b8b6f1c4e02440818d95007204247b984ad1f0200347c184790c2a25b45e6876b055a0abc15487771ef23e1c7b8834904d6193413688cf1efd03c606980d501ae2dbc71380910206365401c81091ee612b47c0800d1f0611e430a93a11ea225b45e682770ed60abc15487771f0e3dc44678552819b003403286c3095a3e040788f070aae1c742bc80cd1c4e06b478d8e6b020604247b9812100b2016c9d08f51054a3dec13b844913e5048603280f11e0e033471381ad1cd604740068e7f028103c630d865900ca049c06981a3069e3dc404a834b1ef20acc0068f83038a0b4c1388609095a3e040068f8308f2019436086bd0d8618540768cc300e6018c01c8bd104921d7c9d08f7f0892141c7bd407b80f63dfa067c0650d821af436180d5198609b413880ce801b00347bd84ad1f0213dc7be80d701a6035478d8b6f1c4e112418b400d895a3e04006847709ee3df2067ca1f1ee1003603284ad1f02003427b84fb1efa3abc07886071b2a4d6c82280ce81e3059c8f6816700ca36540b48e6b023a427a067d1b706963c1a006cf79019e035c06a8f1b17023dcc15680cd1c4e040c6ca803900c60244032861501da13dc27d8f7d1d5e070400687870f0205a440493a11cd657ec0fc811d18023dfa032c607019a389c2568f8102423df423b806501ae03540678d951e362e047b9825901e10c5e2568f8101da129c41090e30455096606780d700ca03540668f1b17023dcc6ca8e270c2a096416ac76d0c81096621d8065019a389c2568f8108823dfc2248f7b073a0bd4783854f019e035c06a81211efa3c6c5c08f7308ee01a466184f909f61b14757864903764d3c7c341ed8ffe08aa090c4f700cb12b47c080d701a603547c184791e36040c5b781091b2a389c7b9806501e318542568f8101da4b7c320406580ca004c7be80d301aa035c2568f811e362dbc7138cc3088211247bf8f7b0d8e17a2009c0d301aa035c2568f831e362dbc713810901e23dfc09080130d2904860788f7f01a6035406b84ad1f023c6c5b78e270122040c6ca806302123dcc23c8615024209c47b8864d1f0e0abc3b2904f0b1a4764411412181a6035406b84ad1f023c6c5b78e270206365423c861501da273c43f40f1895a3e0478d80d301aa035c5b78e2708f20e642568f81088218540768c1480cb12b47c08f8308f218540328f7d019a389c78d8103021236547b9803900f63dfc22085bf12de0b548e5407b820636540848f73062e12b47c084790c2a03b400984a5103e1ddc43f82710b4d004e0848f73020636540488069095a3e0423c861501da035c06980cf198610ec224864d0c923dec7b8839d26fe0aa400987c521aa1f1c3b6877f26e625ec03d81bf1d5e059c02e8f0702421432009c271055201a412c92cb03da004c7a88c011a5a03c40df81c31e0e048475743179f0e19640488069095a3e0423c861501da035c0698cc305a60abc2558821103e207478d876d0eee213c01b8831020601ec0e18f791e0e36542df8eaf007225ec7bf81210a8e059c21d844902ca3dec18b8f53207e300203dcd95274201ec7a840659f06019431f8f7f0cb20abc15485a71f0d18fe2568f8108f218fc410876d0c8619667b981091e35190e30a80cd1c4e1824320c9d512d918fe30a84ad1f0203b425284411c4e03fc6118f7280cb019430dce27019b03f478d4065895a3e047c184790c2a03b404884ff1d5e01940e180cc8b7f365401c80631ee602442568f8108f2185407680d5088225bc25291cb04da09c440e93a11ee220c401b92f31e0e0d347bc40cd909e033440e8539094a10ec22085be8c2b12b47c08f85081618266ca860782063c6a2dfc5cd1efd16d62048f848b6336547be85ab88063e122d3c64d1ee1154e3268f7e8a8f02a413893011ee112b60858f1a889713ec757418983122dea21fc37d01d510d64208aec883305a452643ff885a466c94643ed832e4e421f5c19103c90f2636082f9069257ba1e3c1a113ad0dae2ee85790866134c5b08aa086c3501457c42f58aa2582a172c6cb0cb10ade2a382b708060ffc6bb42b79e8e102c6b94217a41e085a15ac2b51419012601a916100910ad6b228a768557173c25685b0854317741318603056a01845f9429587da05420dac3eb2be905fe1af84d8820f1be488286d917a9) (ReplayFast.packedGroup 6 0x4d2c1448b4d0d2a116480f807b8012136c6184065808e266c45b8627139626e44e282150c7207bc5bb89b6808f1bdc198899b116e189c4e586d7137236dc4e286390df23d9c447860d0fee07bc022d56b136d010e5308a2f2d222892020c57d0e9900de1b187a080270b641b293b08023147c01b8017141a00dc009800f0a3e290c00b8b2d0c165a5c00886f5048a36f42c88152806f0114009800f05ee00441fb8dc50082010c71a80371f4101160098f252d2e166437a86d100aa2f8c52b8895175e552418f40438026290c792969703ee08cc90740418082058c0ae80130022108cb4b85990b221e7c4008f368083004cb4b86f50b220c7a01bd1cd12d9004e792801107ee07d4009860507de0a5c17b87a9006e026c04e8099013e008471a8dc51f423f647ea8f0d01de58c423e880521c641148678ecb06263f040de8c48806f1b4400985db1e4a07d414b9545174a4d32009cf251e7a4c4406d81f5046617f47928f3d2622036c0fa909d148e1b04ad9879b2526058402a805901ca0354a7491b52b220d440f481a302ed004620d920e801f00341fb80411b2a00440078f7f0086104c2078f811ef603dcb3c8773104a2fd2006c0411b2a00347bd85b500ca3e0c0548e6b0082365401d8011006e41143b78120801b01046ca8011001e3dfc0548e6b001a01147c0848b008e3abcb3e8e2701de13dc7c1847f03c2004a023c4ff00210116008804509fe3aba022c043008236547c2840b015239ac01d80f700fa1da43c4876d093e0084008839b1e36003472191b703863c1c7c18497170601ec25440418022032478d401180223df478d800f1efe02a47358043008a3e04020902f1b2a278401d80f70105010678d8011039200342d99039008a3e040078f7f1efa11f46ca89e10081011678d85d11e3600440e4800d02f6078a020cf1b001e3dfc0548e6b008600ec07b80cf00fa3dec3b98825094a10ec22088891c4d00460208011001e3dfc7be80472bf601143c5880d131614e40328f830a763c1c78d81c707ee1ff40d240659e36073400685c303cd01160078f7f1efa3abc00880472bf60fdc1cc847d008202a4735811300d23c6c04b8043001a390c0a68985236e59ec0dc82f71f063c1c7bc918d1ea20114212880f0eae07c47b88b9b21f60d342d481a6808f003c7bf839908fa34c2020ceaf1efa003c7bf80a91cd6010c6ca803b0b620104afd4011815239ac757800f1efe3df423e8043087600447bd84451c4e03ec6ca9341008e47e4020c805101241143b98a3b1c8500467be8f1b0022389c020902b1b2901060078f7f008616ac0324011802210ec0078f7f1e36110421e8e2711123dea008c9591f01003e78d80a91cd6003c7bd8047008600340508e270082122422e88990f063df41fb841d00d236547c2801101ca0a9c05b8f8726ea27940c28485124a3a5405f8080816f027c0f540819b2a010c871880910061dcc07a80811ee602dc3934011808212240508e2708ba1e0c1fb88991efa003c7bd809f015239ac021800d02922f148c98f830f463c1c7578115002101060208f8080f703947c08d9501ee018c006807b1ef20704ade80cd172a31247b8407b859e2dd434a4041801e3dec02180410ed259e46ca818f00f501060078f7b0ffe1e2411580411ef901ee03d80a1801e3dec0548e6b0142063c0a08f7d01e23e040798449045611dc1fc81ad21c63c1c41082010221050605080c9801a05a2050c0a1001e3dec0218d9501de032427b8f83006e41143b790db1f0903266ca800f1ef602a473580431efa4d0420887690ffe1e248fc80c90f46390c22540f1831e3fea008c9850f2620248fc400f8022003c7134083ad0601f2020c4f71f0600de0548e6b008613fc0c64011801a5a12007c39d013e010c0068091006e0fdc207841b082e3df46ca87a91f023e1407b897b08ee020c3b488210ffe0f8c1f4801113ca06fc24a8eaf09f63e0c78d800f232500de0548e6b008600dc07884f709fe3e0c75781c31c8641143b7897b008100de01b8f81091211643c18f1a806f00dc020c1411b2900de0548e6b1e36004c1ce8f7d028e03cc02180a91cd6010403e8773104a11dc3b487ff07c600440df8eaf039e13ec7c180690122027c00681ed092a03ac007c00f054e00dc7bc41ed9efa11dc02180a91cd60104079807d0ed21ffc1f489e51f0906fe021935b208a11dc8db89851e0e3e0c8aa82f4828f127c4f08141a0563c6a078c4f71f0606fc1fb839d092241241ee800d198605042e681470a72178c28380f11f02130c6db851107a503c60548e6b0086003423c84ff1d5e163c25181e101e105061fb8491001a11642308f811c4e03cc23c81e11d5e25140a041e1812202a47358043001a044c0e190b5054e12a478d41bf89ee0fdc0548e6b1e0e06fc23081ad1c4d06fe1ee85e30b9a39fc471418dabfe3aba0b4c415031e0232067d679227211d2054c0cf0a3a02a20a0c4ff13c104866ca8043010225ec09040ed893603aa067c0ed0a42033a041cd9500861db44bd80830243389c21190b31121033e067813c81db03b4067940881db033c07640f19d26389a076d0291e35033e28b81e51e3501961cc847d1f2e25ea021cf1b02ce010c8d08f8080873c6c0b3800d00ca07840218167235a3c6c0e48eaf02ce36540b48e6b0153))))) (q (q (q (ReplayFast.packedGroup 6 0x139a068c0cf164203445788b1f0c5a1764538865d01922c8c4688b250e0e47ac60f40cf81922c8c33585e30e96060c067869281d3147c57840d18192147c59140c981a2032458f801d0dde29c432e8101164218ac36c891b0e8e19b4445837d17fe081439d8acf06fe124c38586fb130603aca4b94a7075a03a2064c0d102021bdc0648b21187a222c80081699576281c050c329014103262ee80d10d9229c4567835d0e16058c57f8f25040e032406241638da21d1c3368c3d29664a34460845f06724bd430140d1964a1c1c0808b210db229c40688b1f0c5619744c186fb075a139ca4b94a700921572068c0d1241d04060808b1f003a040458f8a71140e47ac0b1865d0fb22b841af8b350501058e08091eb140e005c5388b1f0cba2c9488288850f92566412a950115c1040648d8627269a03461d68a71164a1c1c36485dd01a22bfc7928207018903461d68b250dae0f2c1b5927d28050316062832101a103a6831810125a9035e2ee9569075210e407480d701ce1d22089c0cd054103862f2844c819f5604a2c40b78652003a041cd0507fa33f2040c331179101f67a48f4307fa35ea032c047010201160238065138a011446889c880cb22dc0238627138e1d1c03e8f2501060cc4a4e80e100ca0cfc33681108107011c03e828d139101f6468804680cb266c06789b4808f272c05b89bf00ca01f44e280b31386011c4dd811313921b5c83a85dd017e270404186da822701f44e289bf0e964cec10d85dd1e4a179405989c30da222dc089820f152a193a089d20f075a55643ca8421106e270203ec07d008a146c4e44065816e272c08980650e961b3c792920f0a3e0d0437385dd04360f54471933b24420e6c8f793ef224e098c1828242822702dc4df89bd1396272402289c50166270c02389bb0942266c803888d109a563205bc9cb016e26f40238112816f272c28a80b71391044e0b189cb022614544e4411393761b5c9428b64816f01144e280b313861b5c1e59075016e22342dd89c08107198c4e48045138a02cc4e184d30cd6271c31890911cee22342c1884d25162d944de407d808a27243a586cf00fa271c0c1866b0bc65734acc8693129e2304145945880fb270c02389bb0e0e01f42af85790afe27044df858707663134a79899b106e20b40cb8199084221644db82b9183501f6316804513921d2c367871f001626bc32e8083178e01f2023c0470a2626fa023c51f139201144e280b3138615a436888b724f2221444188290faa26e402385dd241e02fc4e3814d075a0eec4e084df177e1ab44da905b133501964e28045139201f44e28045139226f428d89c50e0e196c4e18065125226ea032c169008b1bdc0328045139626bc32e85eb010205ec0c68113184101960cf806514f6272a0cfc17b13821c2403289cb010226f45de865b0dd65a2437d4065937201940bd8b3e816f4b542668023016e58720c6c9bd0ad62ef41eb89c2830b15f49374045939201140bdc62b008e271a022c9c9220a223c3fb89b9003a011400b9105110a1c1c4d7948d02f626f40248567138105ee5f289ae82d3147c4e441638a22270a0aec6670e21054e266839e829b55ec2ff4149a8b21a42078d21f204a03c207fc6dd276103c61d28600816703c42fd8153016603c42ee874f096e568c83340b3829a17743a780f10da215f438f8149053242cc07f8601079e02ca0a4c0f10f9a12dc3a785dd2b4615f4b4b83ff0292167407541538cee03c20a4c0f111b2053417180f1077e0f3c2ee86d10afa1d3c38f84b72d2e0524178835c829b17ec078c5dd01e205342ee81532b0203c4b4b815d0aea56840cf8c0d06220b420aed6970e9e05a406b80e7096618da0a9c0f10bba1d3cb03815302ba058c0b4d4110871058e2ee96970da2009cad0819f068e2ab20aec74f0981054e07885dd029b01d4aac41498e9e4f1c2ea8c08823f4574b0340f18bba17f42ee85ff0a32177408f85950a22134c078411f8e9e17744a786d1063a4bd482a87448223047cafa40f7aafe4cb2056c6f52991012602481110e9e15e43a3813b09a6264a024c04900ae15e4088874f0e8e04ec38b8433015a296c23682670e7d012607b81110e9e15e43a3813b0e2602b40a48269122658740d0834f09f201220a4c57902221d3c3a3813b0e2e10cc0568a2714b609a4344853503d5051e368943882230444056414194c627e2090c6e7085d04563a98b2a822718344e240ad8af210cc84086a7046209d432b8655078e067c35f867103d61cfc2aa80ad05550446219857902221c7c1a3912e822315e435a8a530aaa044408985ce82231ad42bc855514a60444089c4af09762e544258692822303dc2bc914708d103de2bc835b01ee22f499486e081ef1d3c3a3882a81e7225c3d581b681e315d42aa928b2559036e75582471d85033e19680a0819b177403a820f04225a6421b803481930eb490740bf898e055a05bc053284d020e2b689c30a220f62040c74701021a6445b808306fa23fc39f40a986fa1d1c34b83c526f90286110800e8103020c46880811391020e04195051391020e00e89c50cda1b6c4ae853d203e483a040c8b70c4e271c36c80170df2223c3fb941b137101f628a89be80cb0d7c1b28363136a13644db4047916e19acae695990c4e011c0fb8065269a01745e0821303de) (ReplayFast.packedGroup 6 0x1b2c42341618e0e1b3c3a5926f03de595c49286dd02c21b04175926105ca198c38894150cb624f20b0c26302c101d6367894704c61d2c93781ef124a1b7403a86c102c34a4492f854d06be4cbc32a4075a4c201d4331854b282a524c49c4139801624ac2bc92b0826f003428d892a820b02cc00640fb88ba4aba076c1d9131902ae099806481471d1c336896514f60be453e8c370f220622043c5eb042901ae00e865d010e082c00b820700d604b4a5d87090e16281402489fa810f007400b865d184201ae2b6800c80bf1b4c29b405b865e079479b405192c60a72027c5e715a9008e10385f6803344a415240058a2e08ac177800502720014369805b00b2014c00c857f045a11c200cc515000a0164096805b00a604dc288804d066207947898f2f1c3235b42c98f36800b08ac17782ed05d61b0437a800b09961b4c28880870032007c0be804f00a215dc45285150046145c2b994950a26001427b812d054a08b473f966706622bdc79b8d6d08163cca028c04f04561b04265808702fa17343288499003e1bd428981fd07e9013e11580870d824e74265817d003e144428b851502c2017c02882890522017402784ef0a261c540359607087101ae36082eb05de06a4328866300d60aec57b80170462160c9f7830505b501ae17582ef0352028c247914b0fc5014611586c1010e007c265817d02c2017c12e8515003214440968051015603ec02b851315ee041432895550dea215c182850f01da01aa082d60b072e041202fc65316ae195a028c0870a2e002c152805109d6144c49f805e80a3145c28881e5010e132c277805102fa08ac096851502c2144c57b86c1003e002c1198651046e0ada119d60b072e4fbc1828e8a82c308ac175808700320bbc17686c10dea002c2bb88a51166008c6069495000a2dc4152408784560bb4177800b04660a8c01a81610736145428b86c11782194428984cf0a2204b40f28af7046e021c15b42378d1a28da043d38b187e021a0b0c22b05da0bbc0058233054600d428984cf18a6144428b8515025a2bdc04581e5066205841f88b72846708ac3608171045608cc9078236846308c457b423785da0862119c22b05da0bbc1e08218846339dc57c422ba58a138428985170a2214542ee816183ca0cc42218f368063144c0a3851f0a32148419881e51e6e005c34e8e56805300c400d8029005e1b4433a408182c20bbc01786f501022a5a109ca2f14c225fc52a41478eba2284177802f005200c426b801b0a4205d4368814707c904be368868f025d0806100920f12ca29ec9bf95e082ef0cc40bb42058bbe0eaa100d69706fa23fc39f895c83a7176431781d2839b318c38f40ed839a03b20f8d52f15a507b68008f991086274a0f4c2a5009e224a0f0d28d070600220e7c96511fe10fa0dfc0170dfd06f62b0858729b106e60998a0280fb0af403e4113ad2e044a0d6c133088d069e02487e6823b047474641a5805e228a001c67f0005068e5f08536833f1b2c45a418d8e2a278a01ec03d175505ee36f8bf682d30fdc3f241638ab20c6a088c363047d040617580cd06e103a600b910481a319c417040cf9fc20692064c1111e4902f62ee969700ea30040a89698815308a441f407b86e61362006c00d1642004c48d807b017a032459180a9002e033a054c66b2b32097489980a905c61512067c00d164201ec05e80c91646178c33593d3162a566412a801303de2b3c592841f220a22140cc87dd0675032637995cd0cd6178c36786e50e96501c44e87050606220205ec00d17d62c8203dc013001a2c843358261123601ec0648b1f269a02f45f540c98026003459080c9164a2bfc0f78acf0e16566412a86cb0cb6034455d80cf2c9d03460068b210de607f40068b210de62bfc32d86cb002601ec0648b2503de2b3c385959904aa178c570877505ce54fc067c7e1292e1c42064c66b0e8e5a4c375407b95fe004c0068b211236139c585807b163e189c1da865b0d9a004c0068b2103de2b3c38595cd0842566412a8ae1164a107c43e8711112e20643f0882f08aa0ceca9f86ad035a138a03dd59904ba19ac13095cd0bc607bc313934d01ee4ab45d2871500f60ac2006c00d01922c8c503863501d103263198a06801b181457080c9164a003459194c31106223c80587f7019e2aeca0a866301a255ac56740d18026137400e8b1e819f00340648b23164a1b74570926d00260d7c26c841e801b00343a588df0a2a033a006c51f0e96181455d8a071fce0884327800c819f01940f280ce8193234406440cf961604f40998e6481932c8c36c80c916161be444288550fba033c57f81ab163e034437786d10e8e17743368c3d11162624946873b04aa2b3c1af854f066e03ae17386c481a3181411b8168819f2b8459186d90026246c37c888f0fee033c58f85dd052a19b461e874102c650d4328828f203e180a067c01d0dde0df406840c996461b64570891b01922c7c2ec801d28a21bbc1be888f0fee033c068c98921160d12067caff025a081c45740c980262c8c3a38a0716fe22143ee8f250bba19b461e926104aa0a3c56782f92cae0d7c6178b148027033c59080c9164629c44688b250dba03442ee8f2504362b845039559021e22e489382d92bea198c00993b115760d7c20f86e900120d645b0895e81a303440648b230a2a)) (q (ReplayFast.packedGroup 6 0x105c2e484c30a6e118c381871e80df007c680826d04e209bc71e8f69233a08148e7405783922e7a01fc487090600e401d80eb09fe00ee241848700763b7c23f8ee70072104c2798473074641240498c871d9a09b42c185e311025664101803f00de55f480c8ec51d66090405a805713fd01be133834f06920bac1a18c0710e2076c22d819125620cba01fc10b1d3d00ee01c803b04da11cc2c1891908fe1a3475f8ee5049a027201dc039090600ec0ba868d1d7900ee01c841303ad00e6037847f090611e424380c301b63b247708eeb1db60e8c01d8e41013e01fc01c803f1c1e3b54230840f09da573a04fc18b0746027c64083dd09fa13cc28986492a6621d475494f11c1e09cc081407f83163ba464086050c32184c30e95331d62091408d90c30ed201fc204909f1da900ee23c84871dd6120c76d847f1dc2320401d86490f8500ee23c84871dd6120c76d847f1dc2030c06584730b0604dc74d86c10d7a1b0c01d8ee91902071c09c86050c3a3ac4122811b21861da403f84091daa141c04f864d07c2042407e85088273064404f83dd0a3e19340e3832f0ce207ac175960102122ff209bcee91d22193475d8e9b0272187409b8eb105ee0c0412287b51d9d04e60c886bd07463ba41ee89df0a3e0cbc00b869c826f181430e86810cfa3ac412281f30f621ecc86a825b066a3b3c981838881b713fc2418479090e3f4409c8ff2812f1924aa4406f890611e4243806f01b601bc04b8487090613fc075c9871e95025e0378096816b121c76681911d3d025e2438ecd1d3e17441f5406f80de11fc24184790b0603ac09b8161016a3afc3268096816b11cc136816d1232027604e8e0d233a3b4c2098ee5081227fa04ec41318fe09b413b82711d4e3ae40fb809d0c96556c05a805d031102d610b866b016906261cd904917b505b60b6817582ea193475b417584da09c41378e0b01f63a920b6c4130746487c824861d11a5058609b848302c2261c27f8f3081f7015407d4161826e03ac23f8483130e058427f86491e89058627f8181130e11fc2418ca11e8a3ca4aa4830502460cbc0a5851f0a36539c326845d1e4609c470f413781d601bc23f848308f204dc27f8fd102733fb468184f50a0219243628f47060a048c8d341379d923b8476d866b1dd23204760826d0bd20f7476a83f70a3e148427e84f3247e0cbc3b8801710d6191c2f585ef1d5219348e7805517f903ae037847f090611e406180cb04da1a340758ec91dc23b6c64084f3027217a41ee889b1daa0fdc28f85211d6200fc197813700fe0bdc90e41398d1a13cc27e83a31dd2320416180730c0a18741f78eb113fe102476a811b21861da409c8ea92262419c6db81750f7104e681f94ea826f07cc081411b8f62040e3268eba81d709b4161868d090611e483380cd89fe3d1a037c47f090611e413682d9019a01bc075868d02063f4476d8f6b1fe209143aa8f8c820711e4081824509fe3ba2081c4ff1d523ac430e8a4681d703ac76084ff1f6103ae0758ebf1d7a104c1ee8ec30c3a091475640eb80e613fc7d48cd909ea0f7c08d406f819a120c243806f1d8a13fc7da406f890611e424384732b1644f4075824500de3bac7ee8f6d0eaa3e52037c06f1d6613fc7c940eb9dde13fc7fc40db9dd613fc7f940cd80e6120c23c8487040e092c0668fb72b1644f40ff8479090e11cc0378ffc819b092c066824b040e036c27f8fb2819b1a3477484ff1fe1025e7608ebf1d7a104c605408d811a040c79b408d811a063c79b4095891a077a02bc0571dd6025476b84051ddd025602b8eeb07ee571c6a7840b1ddd015e1fb8bcf1a9e025476b8eef004213dc2798eed00ae3b34196801700ca01e474f810b113217440e7846308b229544f68555149d015e24584f3204a321c1cd90490a2a015c759861f1d9a0c0c19340578a36321c10f862308de176c97891f31d3e0f4c02b810b08c61d2c349822d227a078a04ac3f7179e353c2048eee812711fc2418ee707ba3b7a048cb05014e29da047c56d0b1a16da03ac075011e22140df8091119a023c442900500e90246047888502c1023e04787a70a224954006408f819a024441a8907026e023c37087dd11fa024c04a88f925421ca419d893111ea0d7c0b64091812e3c9447482070f9223f4048809504fe0b644644097812e1f2447e809111d20a1c4644097906a1f7447e8093012e02544bb8975249e25f40d38049131e4a844a540cd902e1f2403a86c9012e024404a8139121e15bc06680eb1e4a23bc32f828308a621b4169849f0e0e0ce44c740eb8f92081c0c488e8819b10ec066812d00e9033621d80eb106a1f7447e808f012a247c47a81372006033447c40eb887620d43ee88fd011e024c04a891f026e1b442ee8211041e040448988f9254224c419e86ef01d506260488095050904e640b8139121d058603a8b7f17d6249209cc0970122196c95241378126025c487924f122901d647e807511d223240498091012a0b6409b82830e1e06cc3d587f5222d04de3e587f3222d01d6495851500ea024c04b8091122a243c26386e280eb01d4498892b07ae23f400692550f561fd4933890280eb23f409b800b0e0e24ac04980950ada49543d287ad201643b4950813900ea05f40c481611295062609b8093012a49543d290ed254204e408988f882fb) (q (ReplayFast.packedGroup 6 0x338c4e6839b07a6521462389d1087632c40e6824704ee106208dc11b020e35642098125804a1c4c349866b185a1b4436784428237041c4c38c16820f00942144083804a1b4438d81f5010503ee36786d30ba240ea077c02501ea03bc62240838632085200cc05d004a1b4438d86d3042a07ec92083db08ca0062039c073010603ec4618c2681f70fec2018c2481f31b4435b871b0d9e337c6758f77017d0276404809c817f250400e8998804b02fc012877b0d9e0ca4368821519620e040a080cb2a4a04541b28cde817f1ac435b86cf017e0b0415f94c8817f009483386d1042a0b4c3678c91056a0e0406591230229015e15a8c5e80830104074805680832bd407d8af915b2015c00f8af3020e01044ff862f001a03e4575865b0d96041c07d80bf11c2067c2958aed000a0d8207cc00b00ae1d2c36790730a2a2bbc576858701f206bc559404193fe015c083801f15e602fc470862f0016010410e8aeb033e2bb207cc057035a03e2083c057003e02fc4708af313fe074c53440ffa2ea4bfa07cc8df00c902fe02b85710b0901be38792ff089e4ec4454823b10c22ee202bc0bf15e62bdc00e80bf15ee03fc07c86c9037e221c470810710de015c579865b111e046c09284b700de2a343338ac6824b2e143338b6680df2bdc579806f00ca1d3c15d8ad9024a0a4c33595992b4a04b2092c74f0d222bdc0df88832016005c331892f10f200dc2c188cb16ce07743e6411b95ee02fc57980ff01f21b240df888711c2041c43780570cb61b5c53484d906be1e843318b8b170a1d3c0bc405795e6196c57b86d7037e223c3fb888d109a220c80580170576046c4758a9b151a015c357838f27b601241b48a992caa02d4818411b801a2bdc0df888f0fee046c56c956b158d046e57b81bf1106402c447801705d607bc13184d90ff20d7c5c28b8f0722053c5c441078bda2bdc0df888f15e601bc032810711da2a3443d894d0cce159c25b8ac70b2e2a62083c1070a521caa083c06d0a52256a07cc0bf1765027e15680f9013d03fe0df888515e601ac32e806f00ca238477e852915d902fe57b80bf01fe02cc13681bf110a20d436488e1001a1e3c575811b020e3c9208dcaeb016600340618af9120206fc44787f7111a2134441900b002e012456c8aef2caa2cfc1c9903106d202d2083c0b3001a030c57c9569158e1084219812b15dd03fe57b80bf037e223c3fb8017018629a457c8ad92ad62cfc0bf8ac6817f02fc56c80c3156629a457c80bd02f62b1a05fcaf7018603fc1368ab301661774083800d15da2be43ca9005017e2bba083c5dd0bfa2bdc07f826d11c6556207fc0c30bba2b6405983f304da1b24470800d06c2152429540bda93a0a8405e920e81f7030c15d40afa52e02ba065c6ed0cda1d8408d402986be02b200fc01f0a3e0d0200fc5dd024a00a43a580fb11be1ba428f89f5003e562c95c85a10272030c0a182dd27f602cc28a84e7227a459c16986d1029a17f49ac813f075a5524191835f058251640658663020e052409b80ff15ba209c6264149856e27fa083c2b7020e27fa0a1c6d10bb61f0c31241398da20c2c28185e1143a1a8209bcb3b1de9049628f80290e961a6499c870101f6049490784592ab10496014801f0b421b44792920f04360494910401f803e2254adc85e52b6d00a62ee802881c31aec004402981f602cc95c832503ca14542ff813d0bfa0534a4e8029026e265c07093211cc904de2fe874b029a5274368851f23ca4cec1938c1306820c149f74125ad2e1cc2090d44702c5046e3a386930e7a185c39d4113ad2e0542085cac104422832084c2e32cfd00560e18014820f109c09e8ef482071774b4c826323de295c95640fb8e96048206fcb5501bd025e07c8479012d03ae024811281d3178cae695990cd61b3c3a588db0dca501c0c196250606104c44040db8b5e13a4af540cb82921a4a064d2192a79030e3368c3d0bba1d1c36886ed05f2080439d82c70eb20d24278942a80eb06fc44280170d9221b4aba8530802b01d400a403d80ea00f203bc07500ed02d603a8764813f01d43be409d80ea1e1a04cc0751005025e03a9100812701d486f407f921a0654032406f80de17ac15d8af901d2223c3fb812d0bf60b4c1c98ad880df01bc103807f0126001453440938cba0c5203fc06f002e01fc0b384350bd60aec4828af915da2b640a1856326ca2bbc57586e104bd01fe2f582bb11c2005c083888515da25cc534406f8e9e059c2f595992b9a19ac0fb81fb042a086414782930512016410e8697072e009c21a820c80af2a3454f956b1511012e0468422807f12041d8852e8077012c0f440398e8e19b4064402d807200ec01f868d08fe120c239826d005a13fc326805719a63364037826f01f632da02bc48308e611fc01684ff00ae01fc182809680ff120c239847f005a13fc02b8181064d01be6278cd304e2336202bc64d1f5209b47cf881104de03ec7b2402d9f9e13fc7d7802d0036048c09285011a0209b4362864b1f4a09c489a8e3c805b13fc7d7802d09fe3ebc68084f50a02015c7d2827104de38f47b4809900aa089202bc4ff00ae3d12016c07f005a007c01984d109fe340428085110a2601bc7d2864b02960eac1de94e680ff00cc27f8d01030209b427a850100de3e94325955b029655241d580d30686) (ReplayFast.packedGroup 6 0x2cc3ca9075002a221444188292016032c3a88b0b2caa2c4a019c0430bba1bdc00880cb1e4a012c02e83d511c64a348f795cd0cc635aca5e88952d2e040c14483290065012e907804280232fac02186f700963c9406185dd241e0fcc0a69127063a556400480b3065254a400880c88097010c37b83290bba030c7928beb017a0fcca5e823507060784004866323de0a24019c0330072012a021c01d0043008455e4039808200e43188635141900e6020869b165900ce45d8043173a283a017c5dd0f1a01049078f25175225c4231901f251a4acc34488bc8023004401784d300c100be00380110dda1c542ee814d2d2e00bc48b81271d31004601c85dd0022194400496970066483c79285dd0022194c0fb8ba507760b1c02bd6970bba053448987170e2a483c618812103420bc47bb85ad2569004602b80330e2e1c542ee814d241e3c94269801114962cf48b890570241015e003920f006600e438a85dd029a3c94b4b800923de07dc4898ba50ab6155409384f9122d00ce01c8063293a556400480070e2a00e40a980730aae018ca0795f50066015c03085dd029a5a5c0e882cf177e0e22039c00700c63c94a4e95590072054c81f805700c21c5c38a855120ae0382031c0070072054c02b87170e2a17740a6920f17821fac4b591ef0ab611ac980834f09f252d2030c7150bba053403084670fd501860038f25281e40fc39795f480af00e42ee920f0e2a0534017905900ae04842d2803902a6177438a80570aaa483c2ab814d005e04842d680091452078202bcf251e1e1d1c01c8153241e416402b802f0c7a1c5400380eb0bba002435d88dd0705015e38a85dd0ab6049c27c877480731c542ee814d1e4a5a5c2f284330db6018416481f7122600d4b0e928b034a0684425867b1839005600a803900ae14cc58d40398072019202fc3b30081015e00a805f00ae2ed456f80cb163a005400e81bf00ea223c32e865b0fee29bc57e874f007a55ac566405f81662c5a01cc03900af144400a40398072059c00a85b3146a2b7c58d8bb502aa032c83a8b1d110a223434294210f4e1e5c0d8816b0376045c8ea819a8073146c00ac039003e2b7c58b88d1163a017c55c8015268a1fbc414851f0082145458483b32c19005601c80570072005428a8b08802b00e400f8b1711a2017c55c8b1d15be0054502405f807223443a5805f11be011a02fc03900ae059c0f28039140a007c58b874b07ee18ec03c8d7b127e2f3c34c40578a3e010201ccadf001a2c6c01c8acd00be015c55c80c328422c7202fc1bf002e222c4478b1d0fee2cfc1c9835f09b229bc16c8a0480732c6c02f833300722c745bb817b002e2ae202fc057037e223c3fb888d109a19a4849838f163a160c0b74057804200745a9403d800e0612016d6970b5a1774265857f1526206a015c20b04a5005636f85710c760ecc1b281af268a1fbc3f8885510521f5c27284df026204d435486ad099217d417e82ff04120052012c375019d008601082f7003a2b8a010c2f7284200740658b2a80330ed42fb4007805600b40038019032600f400c8007004a1b4438d86cf0da608a49c582a50d3a008402b403d8032001c0168193000e1c641148a3d025900b6003841d020d008600386d3030e04f200cc007004a006420e842880330064367805f000e063c64c40198da21b3c3698107097a12dc0208ced07a6338c3358168800f001c00c802d004a1c6438986990d2603748da84bf00ed001e00380210d6e1b3c0568072800f1adc01e871b06a61ac4010802d0e32001c74c84fb0646018a003c025003246d438986930d6e00f438d8353004200b400388d700c5001e00c80250e261a6425f80210da219e477d8006807b006428c803d005a032c6be403d807a026c00c802d004a1c4c34c8693097e0b2404a403d8d66195a015c0250e261a4a010c0830042006408384bf007a1acc35887130d6a036cb2e823900560b2c25840838042006408384bd097e00b42468583004a1c6438985210d260b3403b898d238e03e2031c6d10d9e02fa010c0250e261a4c010866b2635008601682cd0cc6160c01286d10e361c4c3678083053a018c010801711e20ad46484063997e1b4436782b50196018a03bc739059e03b2039c32919bd018e73b811480330064092403d89ee00b200cc02d09ee006402086d10da60f4c0394019808201cc21d802d004a1b4436786d3007a336408385c108ca14dc62781670032293413682770f6e32da00cc02519b2091c00c8cb6807b01040168401007a12dc2e18ca4807b041c36786d30da21c641aa8041080614dc0b3802d09f6009438984bb08b21194077869319b632146848b5b08fa33d415681c1007a006465f402d805a04ac08386d10d621b3c36986b500c60f4c22c84b7034657348124063805a010408d81070256018c20480fb1951018e07d8c9e805b04ac08d8107082600b46ac8987194d00b601287130d26105c20984bd097e0fdc6ac8145023204dc03180f5005a120c03b8cfd19ea47e40e282ad013901de241824d00ee33c48fc9149247d01de24180f5038a0ab403b402d81ea018c67b8d0519e648fc0e282ad0eda1f6c016809882330c2408c91a8826f57e464b412b9932041c4c381071ab2104c020811b0ba6041c6ac84130236009438c86d10e361c4c3698c7919ae)))) (q (q (ReplayFast.packedGroup 6 0xb601b86f7004b07c405b40118012000c01b801d019600940088b2712422af459586e12b262b42012c043016600340018043046a032c01b86f7004a2b0c0508b2e804b03e400a401381f20032004c01d001200840048215025a00744908a73006e06fc44787f70eb62cac009801500922b447e680668027007400489210eb62cac0df888d109a00949548012804b00740048921000600b43ad8041164e1b6410a812d004a12dc28885b9161a0f7401986fd075a26cc023402d803a002410a812d01962cac016801501f21464006402d896a10cc2bc80490061002679280250186000c05994c3111a2134009805d0082002453c88e714ce00a636b87071066023c2b6801d16ca424c330926d283216f41b38096801302cc00980090bba000c087802501861bdca61888f0fee00dc041802d05d6023401480ec811b445c574402d8012225401280c3000602cca6188832016221441a80132ad210842198015011a2b5c0cc802d249e2c4a046d56908660054b2a86630369020e44a805d011a00242ee96970106527c06b4083801222542ee9697292a01da02ec0090bba5a5c1d085fd0b2205348938083063900262ee8003021e009406180b32986221400980370d9200440a69559224e0024afa835f0cc621e45618b2f160e29e4110805c804b000c01b801d0d92005c3198b2714ea3c942ee80c30022483c1038b2f004a2c0a046d1f5241d017621d8a850f1e029c620400397d6032c00182eb037e223c3fb809f003a2cac2968ae28007031c0468293011a178c04186f300c2131407b800d020e000c2f181710de6018406a80e504ca08bc06283cd00ba1412083c57d0cd61d3c25b8a2121f903de2f18015019606fc04f801d02ae2caa046c08d018f178c041801501961bcc03084c5037e220c8058885106a027c00e8b2b0e860032046c5e3010602343798061018e31a41c5812d25ea57343a79449074d031e2f180830de601842f195cd0e9e047c1d340c58bc61a041178628813f178c6db9599029a449c02bc5e3029a5a5c9a695cd073a36dcacc81f7006a19ac06184dd04ba0a2407b869508b2407c02b800880cf0074571403780ce283c061803680cf00dc04f80c501d600dc062809f00ce00542c384dd0cc6031a07cd2790b762232062c0c500ce1c1c3649279110a30ec4f740c5a4f22234426809f00ce01249548014813f27ec0658a0f24f2223c3fb956b13f901ae39b801480cf041401bc01d141100461d08010804b0eb4062401d803a027c00e802501f2081c0338afb002e05640df888500ce1b2432d8106804b005c0df888510aa03e410380cb00ce045c58381bf110a03e4103801710aa046c08b81210e9e220c80587dd00ce00945648111006e17d425e803e804b01ac2f5835b05d613649488027004904860338ada8237005c0df888510aa03e410380670236045c56d806701f2081c00b81bf110a215408d811701962c1c03380f9040e005c0df888510aa046c08b806b111e048417583c3001904860df888f0fee1a7a08dc017037e221407c820702b2019c58582d715f503e6033812c816b0d6c175804904c6510204fc00500d500e641e81ef04c601ec01c8431148a10b433784af093900de0df888f0fee4454a48803680d315e409d80ae80cf007403580f900ce1d040574067823600740df806b002a00140908673003a06fc08d801500d6001409083f70196003444787f7111a213421d806700d22ba45978b13071e1b64ac694a1072611e42c4809e80d306fc44787f71106402c21d86d701da59542c3835f09b202d40348b50816b0da41b68ac480d302d4a50839315b9019e03380690c22248a090c0cb001a2234426888510520104a7b92a91625046e0ce806a823307ac09440f980d617ac41e82df265103b60df88832016005c3d0908d27ea198c07c4031a0c6134c018846a810f155400a406b81da16cc035808714ca03b42d9806b019629e400e80ed0b6601ac0df888f0fee55ac53340ed801a03b4043835d013903b600e81bf110a215400b812d040e0564076865b0bf20ed408c8b5d291a29b2076c01d002e04b41038159037e221442a85eb13ce4af45358b03291a1bcc5cc87c116b9021e0438511023600542b38709003a06fc44280ed291a00740df8885081a168c536411b803a0bac07680832b42175c0cb8511009200740df88850f4e215400b85eb025a081c2f9870f153a26c409981b082330ec4292804081db1474043c0cb010e04b400e81bf111a2134076800c820f2d7443640eda126041c07641178cb63162062c707018904561dc812c81931afc064410780d600342c38a7881f709f40db40f991ee005207ac707071e45fcacd87ec81df1fbc3f68835201650bc43b40ed80920052070c7072665037653c8a0f15862ba41278b2e81b73f247e2853b1e1501460dc899a800f001c02840c9800e09ea05fc0070e3d009e0038026815b001c5d0409d800e088a04dc007235502660038950812b001caa2408d800e538a041c00726b101de0038bbe80eb001c9374073800e40fa031c0070b89018600386c480bb0dcc832404b800e1afc1954039907a1364131807b16b6303a019c7630ea100be2bc80148023010c06586f72d2e00cc00880bd17d60ca401c808d015e00ba008cbeb008600cc00881b50cc6032ca5e920f075a) (ReplayFast.packedGroup 6 0x5234004400380061c1c065801c8007003c00b800d00065a34004c7ef001101061fe8040808f01e4020403d8c6a0102018c63b008100b629c8580802b10cc00a40298a9a0052013c5770029008e2698014802715fcacf400f8196008c3318013001e28ca009c01d002650940198031004e00341b18707000614aa013c033003a00c41b180230cc6004ca1287070006018c1c2906b21da002c28880270052005402784c706762d042a140238066004ca12801d008e00b4006802300620d8c383800300c60e143b3804f100d008e3a7801300020074383800306b607bc03a803d043a02342af829b00ce1764011402d808e00542b080330026509400e8707000606f41c2835f06ca0d8ca7e802d07da00c2023c013284a0074001804700d2003402b8043004a018c5534069808e00cc0099425003a000c013835b00c600c41b1876680af15ac023803300265094000801d0e0e000c16b8056808f007400180470d461b7c36e802d011a19ccae6800b015e00140208421004e010c01484510019015e03587668027015c0098047017a040479240578026010c02b80290ade4e5c018801d0e0e000c43687ef2ad600ca02bc0570062007402380330bba29640bd939d00ee00b202bc013008600542b28031003a000c0598033001a0d8c2c380f48027007438380030bba02cc00683f3004a4e5cb074003819600740198003002e197432f8001008602cc0068025212621343fa8009a22e004a001c0330196007402380690086196c00085dd00ae17fc0a6808d0dba000c2ee8047006201ecb48817b0cc60024016406981960074034874f00da00f403d40698066032c00e800d004a06bc0168069001e1362034c0cb003a01a403dc015009e00c4019807b0cce20ea03dc03100660d8c16f807b04aa566404686dd00fa198ca8d407d8caa1084927923900521444006407b80620d8c387870706761f84456807d00f641e42c3800d01660274000817d008501ee38786a30e4601ea03ec3630e1e444c97f86a3011a15042a1407b8a7e20ec41c87e11156089a012c583004901ae453835f06c6505401884d90059018e031851100d5018e2b8802880bb1d2c02ac8df1ff501261d88040806f01f40204019941229cca388ae2801f006400282632b3202341948843012e003a00cc04900320a84000807b00ba00dc02a82632b32023400c82a106b60a7416993970092139c1af806300024e5c273808f0c5e067c04240198092006403dc377014501ce250804080330124131805506be0064b4b8102803300dc000801900bb196c02140378e0e007200cd599011a00042ec820709ce006403985f68033566404680010bb2081c9cb84e700ba00dc00c8adc80bb566404686dd0bb2081c27385f70e221d9c02e866324c21b043fc4063a03a00da024c08904c60d6c1d09329009204241bc80b106ea046403d404986b602241d0932904c610c403180490d861af436082eb05e604741e48653117e54a404c82cf24360ca403f404986b60e840248bd9019e0d5a044c09b0002179479296970bba044c04a808881370104024801504c65664046862d0bb2026c0148039040e17d442d882f29ed00e61ad810906f200e4058409b876600a2042cb0b0a562b7202ac055010a0d6c3a780ad01a200f4a278bbb0d31021602a874f007a098c352405586b6009c00a821d0e9e00f40598063010a039c1ba81d503a20764194809b00aa036c8cc8c110b8e01fa02ac51900a9026e1ad80270e9e00f4059843903f60a6a042c09b06b61d3c05680d10109026e059835b06f6026c9948b7081371bb42cf40638396018c04d809f260902161ad80270e9e00f405980851fc20a6a04dc063039642ec970830f03964c14031c1cb0136018c34c87330d29018e03181cb03ce03f4428409b80c6072c84440638136002c031409b8396027c3a783870b96002c04d409f8e9e172c03a400180022ca204bc001021502460008090811f0004109404f8002013a046c0011659020e000950280e70004215406b8002526a033c0012d0101760008a5c80ab00041d7404b80020f9a023c001125901160008aa280870004582403780022e4a019c00115cd00c60008ad4805b0004560402980022c42010c001155100760008b30802f000453b401380022832008c62d00810026ab280768007040405e4001801209b400e8011002e06fc442888d105221340658021123a2cac009812d000a002c37a81150006134c0138073001a086402a80010a4201040148ae280032c34580804526c62604b0684490001000e00480110196008400e8013000a2c345808003164e1b640df88851052005437e94cd008a14840204013803a2cac490800b015e02740098014804b161c0354021801200440108f25241e527405987af2d2e005c37b85ad000a012c097850b18024794aa084b901c500860048f25241e5274059800d0f5e5a5c0658011006e16b4097850b160e2e340204011803a00840128003002204b479e8037006200b40618ac3165e1f7c5744031817a0022016c003005900960018011025a3cf400480370dee010c01880bd004900c601880150086000c01b8033157e0bec082403180861c8400880030c8a002401b80eb006200cc0f08ae50cc65a42019cb7f2b26223c3fb956b156100c6004804301d6000c008812d1e7a)) (q (ReplayFast.packedGroup 6 0x19402382c500122c041e9801300e637540018fea801300bc51e81e51af5001e00080cb00860014018800f16262cbc02f85d9000e002401f8065002220b442c85f10e1e2cec3cc40118002032cb068b12801300040038009000a032c0078b1300be010c5978031005a17ac00c8ac304420044429885d0faa217c3df95e30fa6094456b866305a60d6c03a80290d2e00ec5e58d988023000400780cb158600240218b2f0bb20014589805f0062006400885f5160e081c01c802515ae01c401a82d30cc6008a003c0010012032c021800f165e17640028b1300be00c400c804700ca00fc5618007002217d45838207048e00e40388ad6800f032c021800f165e00140238065007e2b0c00489330bd6006442987d510be578c3e98ad70cc6001a004c001000a032c0078b1300be010c00c8a7901ba002401f804700c9003e00080050062010c00c804f007e0194023800f003e29b4587801b1fd1007e0078005009e00fc03280470062010c00c805f001229d42ec801f0be21c3c0208798803f00fc032885b105e5832004c0310012006e3de802a801f0014027803f00ca011c0188043001e006c000803f00ca2c3c02f80190e0e17ac310865b16060084213803715a5003e0008005009e00fc03280470032007c019835f06c6003c000803f00ca017c26c859b0f3100ce00580ff0031007e00586dd00320014018801f06c601ba00fc001005a157c03a81728033001400c801715c500660218ae50032032c5744019800217644fe801f15ba017c0198a670cba2aac2fc885310be002ca2d8ab1007e0062019c0cb002e2ba4571804315ca1b740058055000a00044fe8ae300862b9431785d915ba00cc416885910c617d4a2d860f156208f401f804500ca04f449f81331a6d00ce0008add2c1a00ca022c001005a2b8c4fe8add007e019434c8049000a0004317860500be011c6ea886507a6119414f40418002006420640138002004a01bd46d2ad500d631785d906dd008e016869280370004011400b809e00b430286630d26002c025931b009a0324329400b800a0104331860500a600b43498691021a013c0248035007e3e3c39280df0036200490c80370016143c35f818c806f18140298017008a2e2c1e9803680a700b4029869080ab0004002805f15b9014e24583dd07ea0e943284007946649841ad826300a650c435f86c10d72276c00340539ad228cc93082632a4a1b0426a402983da00a2027c64f005101361858028807f00fc014404b860e00a200dc3090051006600a804f009a04f402584e703ca005c0298c5d04da0854727911700361fbc00c87a701f5014e02984e718ba0e4c3f7948d1411014e136821509ce012c62e8e4f04f209dc079404f809a04f400a89fd03ca3994002801e809b0134021842700a2005c3f49362806700740324029806600b4014404d81562b72012c02511ca2ba2025c6cd001d000e02e80028093015400140458a4e000a021c0e9000501061a08002807f0c9400140358dd2000a019c6e7000500b63a5800280531c14001401f800600c400f8ae2804f00540064025871a54c2007c00f00470054273400f801e005c586400f8006003c28d8b0a8017002c05f400f801e032c589401d8a46000a007c70715ba003c5018a6d00375234a72400f8036003c55b80030bd6002c99492b10a3e1b9c3a58add0b66237c0f280a9004a00b40118027003a1364175826306ea4a440038b7100524842013c7070d962b740ae865b15f500962d981e5005e008402b801c804302d47f08038803b04f4032859b008e3492007c01b000609b43838add0d96147c00e8a3f009201cc32d817d08ae45fc83d87f7014a242c007401d8006002c95880e90e422b74017801d071e1fb48058391149100761af8add13ba136450a401b95ba1b2c0d789530cb6009457d4017803e000a00ac51b0005004600881aa802700fc0ad4009806248ea002c51f000700cc00093970005000600085150a26001417485150a2e1444000805a800b483c28985150a22000428b800507a2022c0274005800a145c000850102ca048c0608f24800b145c1e895b90a22144c28a800109960364002850102be2f8c01a85ff03f20182002c0d3172e013a000c001003e000400485110a2e0194002804d00b2014c0f28017002a127c00983310106011c6b64017800200240028059168d00560f283d1269a0cc47978f331ada03c40208f30800b000428b85110a264a7c0f2800500420cc47fd8f32800b000400483d1099613bc01385170a22079494f851300ca001400b80210029005e0f2801b29ce02e4b1c8176802b3d046bb87b900820332004c001002a4a7c28885170a26001403181e50176032c01080170086003400e865f001250ca010c04300e6003200ac001000a50a40a380150bb63c3c3004015a852145c04040018a2a00542bf8005009650940008513000a009c384857f0af6157c44b884d00ce008402280731301019e013855f0afe15ec0218709014e003403384570a2601ca00ac4cb0a2214542898001284a01a432e80630196003400e80e10e0e34bc2c1858700e6021c00a804280d31454002801680cf144c02440578b0e55ac1b1819901dd013e0f2832f09da01fa007c39306d20d9c2c580928013024461c40038006003c00b8063019602cc00e80010e0e) (q (ReplayFast.packedGroup 1 0xc00e8a03000a139c00b8a0900be00b4028901509c9000e0018007002e010c5934003804e005c0008005007a16cc00380cb16561b74005804f007e) (ReplayFast.packedGroup 0 0x540008019001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34879 : (runProg 6 (evenMask 217) (s34879,get4 s34879 0) p34879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h90 h96 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34879 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,Z5830,Z1825,Z1825⟩,⟨(R Z2611 u118 118),(R Z6899 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z165,Z3854,Z165,Z165⟩,⟨(R Z1098 u30 30),Z5214,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1993 7),Z6214,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2864 117),Z7155,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4265 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1368,(R (R Z5367 u26 26) u90 90),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6630,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u108 Z3107 108),(R Z7304 u16 16),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z582 108),Z4650,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1600 u96 96),Z5580,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2396 u78 78),Z6795,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3385,(R Z7592 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3691,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R Z5109 u84 84),Z926,Z926⟩,⟨Z1871,Z5993,Z1871,Z1871⟩,⟨(R Z2660 u116 116),(R (R Z6944 u16 16) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z247,Z3879,Z247,Z247⟩,⟨(R Z1126 u118 118),Z5258,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2041,(R Z6322 u16 16),Z2041,Z2041⟩,⟨(R u57 Z2939 57),Z7203,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4292 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R (R Z5398 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6728,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3211,(R (R Z7424 u16 16) u28 28),Z3211,Z3211⟩⟩,⟨⟨Z644,(R (R Z4755 u84 84) u96 96),Z644,Z644⟩,⟨(R u65 Z1695 65),(R Z5652 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2437,Z6815,Z2437,Z2437⟩,⟨Z3447,(R (R Z7650 u28 28) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,(R Z5141 u84 84),Z976,Z976⟩,⟨Z1928,Z6051,Z1928,Z1928⟩,⟨(R Z2689 u56 56),Z7048,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4042,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R (R Z5325 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2076 120),Z6398,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2962 121),Z7243,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4368,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1476,(R Z5437 u96 96),Z1476,Z1476⟩,⟨Z2319,(R Z6754 u28 28),Z2319,Z2319⟩,⟨(R Z3261 u125 125),(R Z7463 u16 16),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4791 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z5682,Z1746,Z1746⟩,⟨(R u108 Z2485 108),(R Z6843 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3517,(R (R Z7739 u28 28) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3787,Z88,Z88⟩,⟨(R u117 Z1056 117),(R Z5192 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,Z6118,Z1957,Z1957⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z7077 u16 16),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4182 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1212 120),(R (R (R Z5345 u26 26) u90 90) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2159 u44 44),(R Z6535 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z3033 57),Z7278,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4474,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1554,(R Z5515 u96 96),Z1554,Z1554⟩,⟨(R u62 Z2351 62),Z6774,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3333,Z7516,Z3333,Z3333⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4844,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1768,Z5736,Z1768,Z1768⟩,⟨(R u121 Z2542 121),(R Z6876 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,(R (R Z7768 u28 28) u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z868,(R (R (R Z5082 u26 26) u84 84) u90 90),Z868,Z868⟩,⟨Z1834,Z5846,Z1834,Z1834⟩,⟨Z2620,Z6906,Z2620,Z2620⟩⟩,⟨⟨(R Z190 u84 84),Z3861,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1103,Z5223,Z1103,Z1103⟩,⟨(R u71 Z2007 71),(R Z6234 u16 16),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2912 120),(R Z7165 u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4272 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1373,(R (R Z5374 u26 26) u90 90),Z1373,Z1373⟩,⟨(R u107 Z2233 107),(R Z6666 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7353 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u108 Z587 108),Z4674,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1604 u96 96),(R Z5590 u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2405,Z6800,Z2405,Z2405⟩,⟨Z3422,Z7598,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R (R Z5115 u84 84) u96 96),Z941,Z941⟩,⟨(R Z1897 u53 53),Z6010,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2665,Z6962,Z2665,Z2665⟩⟩,⟨⟨Z270,Z3883,Z270,Z270⟩,⟨(R u7 Z1132 7),Z5296,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2054 u56 56),(R (R Z6342 u16 16) u116 116),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2945 57),Z7210,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4306 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5406 u26 26) u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u108 Z2281 108),Z6737,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z3233 u64 64),(R Z7437 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4763 u84 84),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1704 65),Z5657,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2441,Z6821,Z2441,Z2441⟩,⟨Z3454,(R Z7690 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z983,(R Z5152 u84 84),Z983,Z983⟩,⟨Z1937,Z6066,Z1937,Z1937⟩,⟨(R u117 Z2757 117),Z7061,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R (R Z5329 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),(R Z6442 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7252 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z514,Z4392,Z514,Z514⟩,⟨Z1484,Z5444,Z1484,Z1484⟩,⟨Z2325,Z6759,Z2325,Z2325⟩,⟨(R u126 Z3293 126),(R (R Z7472 u16 16) u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4797 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1754,Z5688,Z1754,Z1754⟩,⟨(R u108 Z2491 108),Z6850,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3528,(R Z7745 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3795,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1067 117),(R (R Z5196 u26 26) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1971 u118 118),Z6138,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2850 u56 56),Z7096,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4191 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5351 u26 26) u90 90) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,(R Z6550 u28 28),Z2171,Z2171⟩,⟨(R u121 Z3048 121),(R Z7285 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z548,Z4486,Z548,Z548⟩,⟨Z1563,Z5522,Z1563,Z1563⟩,⟨(R u62 Z2360 62),(R Z6781 u16 16),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3351,Z7546,Z3351,Z3351⟩⟩,⟨⟨(R Z809 u96 96),Z4867,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1790 u43 43),Z5742,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6886 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3611,(R Z7801 u116 116),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3666,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R Z5088 u84 84),Z909,Z909⟩,⟨Z1848,Z5954,Z1848,Z1848⟩,⟨Z2637,(R Z6932 u16 16),Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z5239 u96 96),Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z6294 u16 16),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z7183,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨Z387,(R (R Z4276 u26 26) u90 90),Z387,Z387⟩,⟨Z1381,(R (R Z5380 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6714,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7398 u16 16),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u108 Z591 108),Z4692,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5597 u96 96),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2426 u43 43),Z6806,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3428,(R Z7616 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R (R Z5126 u84 84) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1903 117),Z6029,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2674,(R Z6994 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z292,(R Z3979 u84 84),Z292,Z292⟩,⟨(R u7 Z1141 7),(R (R (R Z5314 u26 26) u90 90) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2062 120),(R Z6362 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2949 121),Z7222,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4311 u26 26) u90 90),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5417 u26 26) u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u108 Z2286 108),Z6742,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3245,(R (R Z7446 u16 16) u28 28),Z3245,Z3245⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z4773,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1724,Z5664,Z1724,Z1724⟩,⟨Z2451,(R Z6829 u28 28),Z2451,Z2451⟩,⟨Z3498,Z7713,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z995 u28 28),(R Z5172 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1945,Z6082,Z1945,Z1945⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7069 u16 16),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4136 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1177,(R (R Z5334 u26 26) u90 90),Z1177,Z1177⟩,⟨(R u121 Z2119 121),Z6462,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7262,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4420,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1495 u125 125),Z5453,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2336,(R Z6764 u16 16),Z2336,Z2336⟩,⟨Z3317,(R Z7491 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z745 71),Z4801,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,Z5697,Z1758,Z1758⟩,⟨(R u108 Z2498 108),Z6857,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3547,(R Z7749 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3818,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R (R Z5201 u26 26) u90 90),Z1079,Z1079⟩,⟨(R Z1976 u118 118),(R Z6162 u116 116),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7126 u116 116),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4232,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R (R Z5356 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6570,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7293 u16 16),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z573,Z4510,Z573,Z573⟩,⟨Z1579,Z5531,Z1579,Z1579⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6785 u16 16),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3357,(R Z7568 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z817 1),(R Z5059 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1805 107),Z5767,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2581,Z6890,Z2581,Z2581⟩,⟨Z3616,(R Z7825 u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5101 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1857,Z5974,Z1857,Z1857⟩,⟨Z2656,(R (R Z6936 u16 16) u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,Z5250,Z1116,Z1116⟩,⟨(R u71 Z2022 71),(R (R Z6310 u16 16) u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z7195 u16 16),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4286 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R (R Z5392 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6719,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3205 126),(R Z7412 u16 16),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u14 Z609 14),Z4732,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u1 Z1672 1),(R Z5638 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2430,Z6810,Z2430,Z2430⟩,⟨Z3439,Z7631,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R Z5133 u84 84),Z969,Z969⟩,⟨Z1919,(R Z6041 u16 16),Z1919,Z1919⟩,⟨Z2681,Z7004,Z2681,Z2681⟩⟩,⟨⟨(R Z297 u78 78),(R Z3998 u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1148 7),(R (R Z5319 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z6378,Z2071,Z2071⟩,⟨(R u121 Z2955 121),Z7232,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4327,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1470 u30 30),Z5426,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2295,Z6748,Z2295,Z2295⟩,⟨Z3257,(R (R Z7452 u16 16) u28 28),Z3257,Z3257⟩⟩,⟨⟨Z705,(R (R (R Z4786 u26 26) u90 90) u96 96),Z705,Z705⟩,⟨Z1739,Z5670,Z1739,Z1739⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6839 u28 28),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3505,(R Z7733 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1046 u53 53),(R Z5181 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1951,Z6106,Z1951,Z1951⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7073 u16 16),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4167 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,(R (R (R Z5340 u26 26) u90 90) u96 96),Z1193,Z1193⟩,⟨(R u121 Z2126 121),Z6506,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),Z7272,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z525,(R Z4452 u96 96),Z525,Z525⟩,⟨(R Z1499 u125 125),Z5502,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2345 u125 125),(R Z6769 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3322,(R Z7510 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z751 71),Z4821,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1762,Z5711,Z1762,Z1762⟩,⟨(R u57 Z2509 57),Z6864,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,(R (R Z7757 u28 28) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z161,Z3825,Z161,Z161⟩,⟨Z1089,(R (R Z5207 u26 26) u90 90),Z1089,Z1089⟩,⟨(R u7 Z1986 7),(R Z6194 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2859 120),(R (R Z7135 u28 28) u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4259 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,(R (R Z5362 u26 26) u90 90),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6610,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7297 u16 16) u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z578,Z4570,Z578,Z578⟩,⟨Z1594,Z5571,Z1594,Z1594⟩,⟨(R u126 Z2382 126),(R Z6790 u16 16),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3375,(R Z7588 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,Z5777,Z1819,Z1819⟩,⟨Z2586,Z6894,Z2586,Z2586⟩,⟨Z3620,(R Z7832 u116 116),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,Z5831,Z1828,Z1828⟩,⟨(R (R Z2612 u116 116) u118 118),Z6900,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z166,Z3858,Z166,Z166⟩,⟨(R Z1100 u30 30),Z5215,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1995 7),Z6222,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2865 117),(R Z7156 u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4266 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1369,(R (R Z5368 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u107 Z2226 107),Z6634,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u108 Z3116 108),(R (R Z7305 u16 16) u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z584,Z4654,Z584,Z584⟩,⟨(R Z1601 u96 96),Z5586,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2401,(R Z6796 u28 28),Z2401,Z2401⟩,⟨Z3386,(R Z7594 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3694,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R Z5110 u84 84),Z935,Z935⟩,⟨Z1893,Z5994,Z1893,Z1893⟩,⟨(R Z2661 u116 116),Z6948,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u14 Z261 14),Z3880,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1127 u118 118),Z5266,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2048,(R Z6326 u16 16),Z2048,Z2048⟩,⟨(R u57 Z2940 57),Z7204,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4293 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R (R Z5401 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6732,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3228,(R Z7427 u16 16),Z3228,Z3228⟩⟩,⟨⟨(R Z646 u78 78),(R Z4756 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1698 65),Z5653,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2438 107),(R Z6816 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3449,(R Z7658 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z977,(R Z5142 u84 84),Z977,Z977⟩,⟨Z1930,Z6054,Z1930,Z1930⟩,⟨Z2690,(R Z7051 u116 116),Z2690,Z2690⟩⟩,⟨⟨(R u7 Z306 7),Z4046,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R (R Z5326 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2078,(R Z6410 u28 28),Z2078,Z2078⟩,⟨(R u121 Z2963 121),(R Z7246 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4372 u96 96),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1478,(R Z5438 u96 96),Z1478,Z1478⟩,⟨Z2320,Z6756,Z2320,Z2320⟩,⟨(R Z3263 u125 125),(R (R Z7466 u16 16) u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4792 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1750,Z5685,Z1750,Z1750⟩,⟨(R u108 Z2487 108),(R Z6845 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3519,(R Z7741 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1058 117),(R (R Z5193 u26 26) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1961,(R Z6130 u28 28),Z1961,Z1961⟩,⟨Z2825,(R Z7079 u16 16),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),(R Z4184 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5346 u26 26) u90 90) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2161,(R Z6538 u28 28),Z2161,Z2161⟩,⟨(R u121 Z3045 121),Z7280,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4475,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1557,(R Z5516 u96 96),Z1557,Z1557⟩,⟨(R u62 Z2354 62),Z6776,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3337,(R Z7520 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z806 u78 78),Z4847,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1787 u43 43),Z5737,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6883 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3608,(R Z7780 u116 116),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3661,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z877,(R (R (R Z5083 u26 26) u84 84) u90 90),Z877,Z877⟩,⟨Z1837,Z5855,Z1837,Z1837⟩,⟨Z2623,Z6910,Z2623,Z2623⟩⟩,⟨⟨(R Z191 u84 84),Z3862,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1104,Z5234,Z1104,Z1104⟩,⟨(R u71 Z2010 71),Z6238,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2913 120),(R Z7170 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4273 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1375,(R (R Z5375 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u107 Z2234 107),(R Z6682 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7354 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u108 Z588 108),Z4676,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1605,(R Z5591 u96 96),Z1605,Z1605⟩,⟨Z2409,Z6803,Z2409,Z2409⟩,⟨Z3424,(R Z7603 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z942,(R (R Z5121 u84 84) u96 96),Z942,Z942⟩,⟨Z1899,Z6018,Z1899,Z1899⟩,⟨Z2668,(R Z6980 u116 116),Z2668,Z2668⟩⟩,⟨⟨Z285,Z3885,Z285,Z285⟩,⟨(R u7 Z1135 7),Z5301,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u56 56),(R Z6346 u16 16),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2946 57),(R Z7213 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,(R (R Z4307 u26 26) u90 90),Z436,Z436⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5407 u26 26) u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u108 Z2282 108),(R Z6738 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R Z3234 u64 64),(R (R Z7442 u16 16) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z651,(R Z4766 u84 84),Z651,Z651⟩,⟨Z1706,Z5658,Z1706,Z1706⟩,⟨Z2443,Z6823,Z2443,Z2443⟩,⟨Z3456,(R (R Z7695 u28 28) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,(R Z5156 u84 84),Z986,Z986⟩,⟨Z1940,Z6067,Z1940,Z1940⟩,⟨(R u117 Z2758 117),Z7062,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R (R Z5330 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6446,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7255 u28 28) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),Z4399,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1485,Z5447,Z1485,Z1485⟩,⟨Z2326,Z6761,Z2326,Z2326⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7473 u16 16),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4798 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1755,Z5692,Z1755,Z1755⟩,⟨(R u108 Z2493 108),Z6851,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3531,(R (R Z7746 u28 28) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3799,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,(R (R Z5197 u26 26) u90 90),Z1070,Z1070⟩,⟨(R Z1973 u118 118),Z6146,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7097 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4205,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1274 121),(R (R Z5352 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2173 108),(R Z6558 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u121 Z3055 121),Z7286,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4492,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1566,Z5524,Z1566,Z1566⟩,⟨(R u62 Z2362 62),(R Z6782 u16 16),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3352,Z7547,Z3352,Z3352⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4889,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1791 u43 43),Z5746,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2560,Z6887,Z2560,Z2560⟩,⟨Z3613,(R Z7810 u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3668,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5089 u84 84) u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u108 Z1849 108),Z5958,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2651,(R Z6933 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1110,(R Z5246 u96 96),Z1110,Z1110⟩,⟨(R u71 Z2018 71),(R Z6298 u16 16),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7185,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4282 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R (R Z5381 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6715,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3200 126),(R (R Z7401 u16 16) u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u108 Z592 108),Z4702,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5606 u96 96),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2427 u43 43),Z6807,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3430,Z7617,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z5127 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1905 117),Z6030,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2675,(R Z6996 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R Z294 u78 78),Z3984,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1143 7),(R (R Z5315 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2064 120),Z6366,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2951 121),Z7226,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4312 u26 26) u90 90),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1447,Z5419,Z1447,Z1447⟩,⟨(R u108 Z2287 108),Z6743,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3246,(R (R Z7448 u16 16) u28 28),Z3246,Z3246⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z4778,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1726,Z5665,Z1726,Z1726⟩,⟨Z2454,Z6830,Z2454,Z2454⟩,⟨Z3500,(R Z7716 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z996 u28 28),(R Z5173 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1948,Z6090,Z1948,Z1948⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7070 u16 16),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4140 u84 84) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R (R Z5335 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6466,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7266,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z520,(R Z4422 u96 96),Z520,Z520⟩,⟨(R Z1496 u125 125),Z5482,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2339,Z6766,Z2339,Z2339⟩,⟨Z3318,(R Z7499 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z746 71),Z4812,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1759,Z5700,Z1759,Z1759⟩,⟨Z2500,Z6858,Z2500,Z2500⟩,⟨Z3550,(R Z7751 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,⟨Z1082,(R (R Z5202 u26 26) u90 90),Z1082,Z1082⟩,⟨Z1977,Z6166,Z1977,Z1977⟩,⟨(R u120 Z2856 120),(R Z7128 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4254 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),(R (R Z5357 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6574,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u121 Z3059 121),(R Z7294 u16 16),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z575,Z4512,Z575,Z575⟩,⟨Z1590,Z5541,Z1590,Z1590⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6786 u16 16),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3359,(R Z7578 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z823 1),(R Z5062 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1808 107),Z5772,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2582,(R Z6891 u28 28),Z2582,Z2582⟩,⟨Z3617,Z7826,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R (R Z5102 u84 84) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u108 Z1859 108),Z5978,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2657,(R Z6937 u16 16),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3876,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1119,Z5251,Z1119,Z1119⟩,⟨(R u71 Z2023 71),(R (R Z6311 u16 16) u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2933 57),(R Z7197 u16 16),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4288 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R (R Z5395 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6721 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3206 126),(R (R Z7413 u16 16) u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z625,(R (R (R Z4752 u26 26) u84 84) u90 90),Z625,Z625⟩,⟨(R u65 Z1689 65),(R Z5642 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2433 107),Z6811,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3443,(R Z7632 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R Z5136 u84 84),Z971,Z971⟩,⟨Z1924,(R Z6042 u16 16),Z1924,Z1924⟩,⟨Z2682,(R Z7007 u116 116),Z2682,Z2682⟩⟩,⟨⟨(R Z298 u78 78),Z4006,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1149 7),(R (R Z5320 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2072 120),Z6382,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2956 121),Z7233,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4340,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1471 u30 30),Z5429,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2310,(R Z6749 u16 16),Z2310,Z2310⟩,⟨(R Z3258 u125 125),(R Z7454 u16 16),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4787 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,Z5671,Z1741,Z1741⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z6840 u28 28),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3506,(R Z7734 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1049 u53 53),(R Z5182 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1952,(R Z6110 u16 16),Z1952,Z1952⟩,⟨(R u62 Z2789 62),(R Z7074 u16 16),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4168 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1199,(R (R (R Z5341 u26 26) u90 90) u96 96),Z1199,Z1199⟩,⟨(R u121 Z2128 121),(R Z6526 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z7273,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4468 u96 96),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u126 Z1535 126),Z5508,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2346 u125 125),Z6770,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3323,(R Z7512 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z754,Z4825,Z754,Z754⟩,⟨Z1763,Z5712,Z1763,Z1763⟩,⟨(R u121 Z2535 121),(R Z6867 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,(R (R Z7761 u28 28) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z162,Z3830,Z162,Z162⟩,⟨Z1092,Z5208,Z1092,Z1092⟩,⟨(R u7 Z1987 7),Z6198,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2860 120),Z7145,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4260 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R (R Z5363 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6618,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7298 u16 16),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u108 Z579 108),Z4624,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1595,Z5572,Z1595,Z1595⟩,⟨(R u126 Z2386 126),(R (R Z6791 u16 16) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3380,(R Z7589 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,Z5788,Z1821,Z1821⟩,⟨Z2596,Z6895,Z2596,Z2596⟩,⟨Z3632,Z7834,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,Z5838,Z1830,Z1830⟩,⟨Z2613,Z6903,Z2613,Z2613⟩⟩,⟨⟨(R Z188 u84 84),Z3859,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1101 u30 30),Z5221,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1996 7),(R Z6226 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2866 117),Z7158,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4268 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1370,(R (R Z5371 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u107 Z2230 107),(R Z6646 u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3119 u116 116),Z7309,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u108 Z585 108),Z4666,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1602 u96 96),(R Z5587 u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2403,Z6797,Z2403,Z2403⟩,⟨Z3388,(R (R Z7595 u28 28) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,(R Z5113 u84 84),Z938,Z938⟩,⟨(R Z1894 u53 53),Z5998,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2663 u116 116),(R Z6957 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u14 Z262 14),Z3881,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1128 u118 118),Z5267,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2052,(R Z6330 u16 16),Z2052,Z2052⟩,⟨(R u57 Z2941 57),Z7208,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4295 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1430,(R (R Z5402 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u108 Z2279 108),(R Z6733 u16 16),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3231,(R (R Z7432 u16 16) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R Z647 u78 78),(R Z4761 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1701 65),Z5655,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2439 107),Z6817,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3451,Z7667,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,(R Z5146 u84 84),Z980,Z980⟩,⟨Z1931,Z6058,Z1931,Z1931⟩,⟨(R Z2691 u56 56),(R Z7053 u16 16),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4124 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5327 u26 26) u90 90) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u125 125),Z7247,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z493,Z4376,Z493,Z493⟩,⟨Z1479,(R Z5441 u96 96),Z1479,Z1479⟩,⟨Z2322,Z6757,Z2322,Z2322⟩,⟨(R u126 Z3291 126),(R Z7468 u16 16),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4793 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1751,Z5686,Z1751,Z1751⟩,⟨Z2488,(R (R Z6846 u28 28) u116 116),Z2488,Z2488⟩,⟨Z3521,(R Z7742 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3792,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1062 117),(R (R Z5194 u26 26) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,(R Z6131 u28 28),Z1963,Z1963⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z7080 u16 16) u116 116),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4188 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5347 u26 26) u90 90) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2162 u44 44),(R Z6542 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z3046 121),(R Z7281 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z540,Z4482,Z540,Z540⟩,⟨Z1560,(R Z5519 u96 96),Z1560,Z1560⟩,⟨(R u62 Z2356 62),(R Z6779 u16 16),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3339,(R Z7524 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4848,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1788,Z5738,Z1788,Z1788⟩,⟨(R u121 Z2548 121),Z6884,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,(R Z7789 u116 116),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z887,(R (R (R Z5086 u26 26) u84 84) u90 90),Z887,Z887⟩,⟨Z1845,Z5856,Z1845,Z1845⟩,⟨Z2632,Z6911,Z2632,Z2632⟩⟩,⟨⟨(R Z192 u84 84),Z3863,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1105,(R Z5235 u96 96),Z1105,Z1105⟩,⟨(R u71 Z2012 71),(R Z6254 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2914 120),(R Z7172 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4274 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1376,(R (R Z5376 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u107 Z2235 107),(R Z6710 u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 Z3181 62),(R (R Z7360 u28 28) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z589,Z4688,Z589,Z589⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5592 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2411,(R Z6804 u116 116),Z2411,Z2411⟩,⟨Z3425,Z7613,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R (R Z5122 u84 84) u96 96),Z943,Z943⟩,⟨(R u117 Z1900 117),(R Z6022 u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2669,(R Z6990 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z286,Z3886,Z286,Z286⟩,⟨(R u7 Z1137 7),Z5302,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,Z6350,Z2058,Z2058⟩,⟨(R u57 Z2947 57),Z7216,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,(R (R Z4308 u26 26) u90 90),Z440,Z440⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5410 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 Z2283 108),Z6740,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R Z3235 u64 64),(R (R Z7444 u16 16) u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4767 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1712,Z5661,Z1712,Z1712⟩,⟨(R u107 Z2444 107),Z6824,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3458,(R Z7703 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R Z5167 u84 84),Z989,Z989⟩,⟨Z1942,Z6070,Z1942,Z1942⟩,⟨(R u117 Z2761 117),Z7063,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4131 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R (R Z5332 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R Z6454 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7256 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z517 u43 43),Z4400,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1487,Z5448,Z1487,Z1487⟩,⟨Z2330,(R Z6762 u116 116),Z2330,Z2330⟩,⟨(R u126 Z3302 126),(R (R Z7481 u16 16) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4799,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1756,Z5693,Z1756,Z1756⟩,⟨Z2495,Z6853,Z2495,Z2495⟩,⟨Z3545,(R Z7747 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3800,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R Z5198 u26 26) u90 90),Z1076,Z1076⟩,⟨(R Z1974 u118 118),Z6150,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7100,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z334,Z4208,Z334,Z334⟩,⟨(R u121 Z1276 121),(R (R Z5353 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2177 108),(R (R Z6562 u28 28) u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7291,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4496,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1569,Z5526,Z1569,Z1569⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z6783 u16 16) u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3353,Z7560,Z3353,Z3353⟩⟩,⟨⟨Z811,Z4903,Z811,Z811⟩,⟨Z1797,Z5752,Z1797,Z1797⟩,⟨Z2573,Z6888,Z2573,Z2573⟩,⟨Z3614,Z7818,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5092 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u108 Z1853 108),Z5962,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2652,(R Z6934 u16 16),Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3873,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1113,Z5247,Z1113,Z1113⟩,⟨(R u71 Z2019 71),(R Z6302 u16 16),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z7189 u16 16),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4283 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1385,(R (R Z5390 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6716 u16 16),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3202 126),(R Z7404 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z593,Z4704,Z593,Z593⟩,⟨(R u1 Z1663 1),(R Z5610 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2428 107),(R Z6808 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3434,Z7626,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z5128 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1911 117),Z6031,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2676,(R (R Z6999 u28 28) u116 116),Z2676,Z2676⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z3986 u26 26) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1145 7),(R (R Z5316 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2068 120),Z6370,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2952 121),Z7227,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u14 Z458 14),Z4316,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1461,Z5424,Z1461,Z1461⟩,⟨(R u108 Z2288 108),Z6745,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3254,(R (R Z7450 u16 16) u28 28),Z3254,Z3254⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z4784 u26 26) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1729,Z5666,Z1729,Z1729⟩,⟨(R (R Z2475 u44 44) u64 64),Z6832,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3501,Z7717,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5176 u84 84),Z1023,Z1023⟩,⟨Z1949,(R Z6094 u116 116),Z1949,Z1949⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7071 u16 16),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4142 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1183,(R (R Z5338 u26 26) u90 90),Z1183,Z1183⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6474,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3018,Z7267,Z3018,Z3018⟩⟩,⟨⟨Z522,(R Z4440 u96 96),Z522,Z522⟩,⟨(R Z1497 u125 125),Z5493,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2342 u125 125),Z6767,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3319,Z7500,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z748 71),(R Z4813 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1760,Z5701,Z1760,Z1760⟩,⟨Z2504,(R Z6861 u116 116),Z2504,Z2504⟩,⟨Z3572,(R (R Z7752 u28 28) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z158,Z3823,Z158,Z158⟩,⟨Z1083,(R (R Z5203 u26 26) u90 90),Z1083,Z1083⟩,⟨(R u7 Z1981 7),(R Z6174 u16 16),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2857 120),(R Z7130 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4255 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1282 u90 90),(R (R Z5358 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6594 u116 116),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7295 u16 16),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u108 Z576 108),Z4531,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1591,Z5544,Z1591,Z1591⟩,⟨(R u126 Z2377 126),(R Z6787 u16 16),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,Z7581,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z840 65),(R Z5068 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z5773,Z1814,Z1814⟩,⟨Z2584,Z6892,Z2584,Z2584⟩,⟨Z3618,(R Z7830 u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5105 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u108 Z1862 108),Z5982,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2658,(R Z6938 u16 16),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3877,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u118 118),Z5252,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2024,(R Z6314 u16 16),Z2024,Z2024⟩,⟨(R u57 Z2937 57),(R (R Z7200 u16 16) u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4289 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R (R Z5396 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6722,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3209 126),(R Z7416 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z638,(R Z4753 u84 84),Z638,Z638⟩,⟨(R u65 Z1692 65),(R Z5645 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2434 107),Z6812,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3445,(R Z7641 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3752,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R Z5137 u84 84),Z973,Z973⟩,⟨Z1925,Z6046,Z1925,Z1925⟩,⟨Z2686,Z7016,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z302 7),Z4026,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),(R (R Z5321 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2073 120),Z6390,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2957 121),Z7241,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4347,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1472 u30 30),(R Z5431 u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2316,Z6751,Z2316,Z2316⟩,⟨(R Z3259 u125 125),(R (R Z7459 u16 16) u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4788 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z5680,Z1743,Z1743⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R Z6841 u28 28),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3509,(R Z7736 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1053 117),(R Z5185 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1954,(R Z6111 u16 16),Z1954,Z1954⟩,⟨(R u62 Z2790 62),(R Z7075 u16 16),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4170 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5342 u26 26) u90 90) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2136,(R Z6533 u28 28),Z2136,Z2136⟩,⟨(R u57 Z3029 57),Z7275,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 Z529 107),Z4472,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5509 u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R Z2347 u125 125),Z6771,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3326,Z7513,Z3326,Z3326⟩⟩,⟨⟨Z791,(R Z4837 u96 96),Z791,Z791⟩,⟨Z1764,Z5715,Z1764,Z1764⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6869,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3591,(R Z7762 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z163,Z3833,Z163,Z163⟩,⟨Z1095,(R Z5209 u96 96),Z1095,Z1095⟩,⟨(R u7 Z1990 7),Z6202,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2862 117),(R Z7150 u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4263 u26 26) u90 90) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),(R (R Z5365 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6622 u116 116),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7299 u16 16),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z580,Z4627,Z580,Z580⟩,⟨Z1597,Z5576,Z1597,Z1597⟩,⟨(R u126 Z2388 126),(R Z6792 u16 16),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3382,(R Z7590 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5075 u26 26) u84 84) u90 90) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z5818,Z1822,Z1822⟩,⟨(R (R Z2607 u116 116) u118 118),Z6896,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3633,(R Z7848 u116 116),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R (R (R Z5081 u26 26) u84 84) u90 90),Z864,Z864⟩,⟨Z1831,Z5845,Z1831,Z1831⟩,⟨Z2619,Z6905,Z2619,Z2619⟩⟩,⟨⟨Z189,Z3860,Z189,Z189⟩,⟨(R Z1102 u30 30),(R Z5222 u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1997 7),Z6230,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2868,(R Z7161 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4271 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1372,(R (R Z5372 u26 26) u90 90),Z1372,Z1372⟩,⟨(R u107 Z2232 107),Z6650,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7322 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z586,Z4668,Z586,Z586⟩,⟨(R Z1603 u96 96),(R Z5588 u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2404,Z6799,Z2404,Z2404⟩,⟨Z3390,(R Z7596 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R Z5114 u84 84),Z940,Z940⟩,⟨(R Z1895 u53 53),Z6002,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2664 u116 116),(R Z6961 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u14 Z267 14),Z3882,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1129,Z5271,Z1129,Z1129⟩,⟨(R Z2053 u56 56),(R Z6338 u16 16),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2942 57),Z7209,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4296 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5403 u26 26) u90 90),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u108 Z2280 108),Z6735,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3232 u64 64),(R (R Z7434 u16 16) u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4762 u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1703 65),Z5656,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2440 107),Z6820,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3452,(R Z7688 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z982,(R Z5151 u84 84),Z982,Z982⟩,⟨Z1934,(R Z6062 u28 28),Z1934,Z1934⟩,⟨(R Z2692 u56 56),Z7059,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R (R Z5328 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z6430,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2965,(R Z7248 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z499,Z4379,Z499,Z499⟩,⟨Z1481,Z5443,Z1481,Z1481⟩,⟨Z2323,Z6758,Z2323,Z2323⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7469 u16 16),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4794 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1752,Z5687,Z1752,Z1752⟩,⟨Z2489,Z6848,Z2489,Z2489⟩,⟨Z3524,(R Z7743 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3793,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1064 117),(R (R (R Z5195 u26 26) u90 90) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,Z6134,Z1965,Z1965⟩,⟨(R (R Z2849 u53 53) u56 56),Z7084,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4189 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R (R (R Z5350 u26 26) u90 90) u96 96),Z1235,Z1235⟩,⟨(R u108 Z2164 108),(R Z6546 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7282,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z546,Z4484,Z546,Z546⟩,⟨Z1562,Z5521,Z1562,Z1562⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6780 u16 16),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3341,(R (R Z7529 u28 28) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4853,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R Z1789 u43 43),Z5741,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6885,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3610,Z7798,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R (R (R Z5087 u26 26) u84 84) u90 90),Z897,Z897⟩,⟨(R u108 Z1846 108),(R Z5947 u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2635,Z6912,Z2635,Z2635⟩⟩,⟨⟨Z194,Z3864,Z194,Z194⟩,⟨Z1107,(R Z5237 u96 96),Z1107,Z1107⟩,⟨(R u71 Z2013 71),Z6262,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2924 120),Z7179,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z386,(R (R Z4275 u26 26) u90 90),Z386,Z386⟩,⟨Z1378,(R (R Z5377 u26 26) u90 90),Z1378,Z1378⟩,⟨(R u107 Z2241 107),Z6713,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 Z3191 62),Z7367,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u108 Z590 108),Z4691,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5593 u96 96),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),Z6805,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3427,Z7615,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,(R (R Z5125 u84 84) u96 96),Z961,Z961⟩,⟨Z1902,Z6026,Z1902,Z1902⟩,⟨Z2670,(R Z6992 u28 28),Z2670,Z2670⟩⟩,⟨⟨Z289,(R Z3978 u84 84),Z289,Z289⟩,⟨(R u7 Z1139 7),(R (R Z5313 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2059 120),Z6354,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2948 57),(R Z7217 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z441 14),(R (R Z4310 u26 26) u90 90),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5411 u26 26) u90 90),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u108 Z2285 108),Z6741,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3242,(R (R Z7445 u16 16) u28 28),Z3242,Z3242⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z4768 u26 26) u90 90),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1723,Z5662,Z1723,Z1723⟩,⟨(R u107 Z2446 107),Z6826,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3489,Z7712,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z992 u28 28),(R Z5170 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1943,Z6074,Z1943,Z1943⟩,⟨(R u117 Z2764 117),(R Z7068 u16 16),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4132 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R (R Z5333 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),(R Z6455 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7260,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4404,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1490,Z5449,Z1490,Z1490⟩,⟨Z2332,Z6763,Z2332,Z2332⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7490,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4800 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,Z5696,Z1757,Z1757⟩,⟨(R u108 Z2497 108),Z6856,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3546,(R Z7748 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3816,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R (R Z5200 u26 26) u90 90),Z1077,Z1077⟩,⟨(R Z1975 u118 118),Z6158,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7105 u116 116),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4231,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R (R Z5355 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,(R (R Z6563 u28 28) u116 116),Z2187,Z2187⟩,⟨(R u121 Z3057 121),(R Z7292 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4508,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1574,Z5527,Z1574,Z1574⟩,⟨(R u62 Z2365 62),(R Z6784 u16 16),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3355,(R Z7566 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1799 107),Z5761,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2576,Z6889,Z2576,Z2576⟩,⟨Z3615,Z7820,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R Z5097 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 Z1855 108),(R Z5970 u16 16),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2655,(R Z6935 u16 16),Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3874,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z5248,Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z6306 u16 16),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R (R Z7192 u16 16) u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4284 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,(R (R Z5391 u26 26) u90 90),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6718,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3203 126),(R (R Z7409 u16 16) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z599,Z4708,Z599,Z599⟩,⟨(R u1 Z1666 1),(R Z5637 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2429,Z6809,Z2429,Z2429⟩,⟨Z3437,(R Z7630 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨(R Z968 u84 84),(R Z5132 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1914 117),Z6034,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2680,Z7002,Z2680,Z2680⟩⟩,⟨⟨Z296,(R (R Z3988 u26 26) u90 90),Z296,Z296⟩,⟨(R u7 Z1146 7),(R (R Z5317 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2070 120),Z6374,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2953 121),Z7231,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z481,(R Z4320 u96 96),Z481,Z481⟩,⟨(R Z1469 u30 30),Z5425,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u108 Z2294 108),(R Z6746 u116 116),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3255,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3255,Z3255⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R Z4785 u26 26) u90 90),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1735,Z5667,Z1735,Z1735⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z6837 u116 116),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3503,(R Z7732 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R Z5178 u84 84),Z1044,Z1044⟩,⟨Z1950,Z6102,Z1950,Z1950⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7072 u16 16) u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4144 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1187,(R (R Z5339 u26 26) u90 90),Z1187,Z1187⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6494 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3019 57),Z7271,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4448 u96 96),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1498 u125 125),Z5498,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2344 u125 125),Z6768,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3321,Z7501,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z749 71),Z4814,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1761,Z5710,Z1761,Z1761⟩,⟨Z2507,Z6862,Z2507,Z2507⟩,⟨Z3575,(R Z7753 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z159,Z3824,Z159,Z159⟩,⟨Z1088,(R (R Z5206 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z6178,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2858 120),(R Z7132 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4256 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,(R (R Z5361 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6602,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3071,(R Z7296 u16 16),Z3071,Z3071⟩⟩,⟨⟨Z577,Z4567,Z577,Z577⟩,⟨Z1592,Z5559,Z1592,Z1592⟩,⟨(R u126 Z2380 126),(R Z6788 u16 16),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3373,(R Z7586 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z843 65),(R Z5071 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5774,Z1818,Z1818⟩,⟨Z2585,Z6893,Z2585,Z2585⟩,⟨Z3619,Z7831,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z5108 u84 84),Z917,Z917⟩,⟨(R Z1867 u116 116),(R Z5990 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2659,(R Z6939 u16 16),Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3878,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1125 u118 118),Z5257,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2030,(R Z6318 u16 16),Z2030,Z2030⟩,⟨(R u57 Z2938 57),(R Z7201 u16 16),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4291 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R (R Z5397 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6725,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z7421 u16 16) u116 116),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z641,(R Z4754 u84 84),Z641,Z641⟩,⟨(R u65 Z1694 65),(R Z5646 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2435,Z6813,Z2435,Z2435⟩,⟨Z3446,(R Z7645 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3753,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z974,(R Z5138 u84 84),Z974,Z974⟩,⟨Z1927,Z6050,Z1927,Z1927⟩,⟨(R Z2687 u56 56),Z7037,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4030,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R (R Z5322 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2075 120),(R Z6394 u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2961 121),Z7242,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4352,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1475,(R Z5436 u96 96),Z1475,Z1475⟩,⟨Z2318,Z6752,Z2318,Z2318⟩,⟨(R Z3260 u125 125),(R Z7461 u16 16),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4789 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,Z5681,Z1744,Z1744⟩,⟨Z2482,(R Z6842 u28 28),Z2482,Z2482⟩,⟨Z3515,(R Z7738 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z87,Z3784,Z87,Z87⟩,⟨Z1054,(R Z5186 u84 84),Z1054,Z1054⟩,⟨Z1955,Z6114,Z1955,Z1955⟩,⟨(R u62 Z2792 62),(R Z7076 u16 16),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4172 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5344 u26 26) u90 90) u96 96),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2157 u44 44),(R Z6534 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z3031 57),Z7277,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u107 Z532 107),Z4473,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1553,(R Z5514 u96 96),Z1553,Z1553⟩,⟨Z2348,Z6773,Z2348,Z2348⟩,⟨Z3328,Z7515,Z3328,Z3328⟩⟩,⟨⟨Z802,Z4842,Z802,Z802⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨(R u121 Z2541 121),Z6871,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,(R (R Z7766 u28 28) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z164,Z3841,Z164,Z164⟩,⟨(R Z1097 u30 30),Z5210,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1992 7),Z6210,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2863 117),Z7153,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4264 u26 26) u90 90) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),(R (R Z5366 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6626,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7300 u16 16),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u108 Z581 108),Z4644,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1598,Z5579,Z1598,Z1598⟩,⟨(R u126 Z2391 126),Z6793,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3384,(R Z7591 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1824,Z5822,Z1824,Z1824⟩,⟨(R (R Z2608 u116 116) u118 118),Z6898,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3642,(R Z7852 u116 116),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34879 ok34879)
