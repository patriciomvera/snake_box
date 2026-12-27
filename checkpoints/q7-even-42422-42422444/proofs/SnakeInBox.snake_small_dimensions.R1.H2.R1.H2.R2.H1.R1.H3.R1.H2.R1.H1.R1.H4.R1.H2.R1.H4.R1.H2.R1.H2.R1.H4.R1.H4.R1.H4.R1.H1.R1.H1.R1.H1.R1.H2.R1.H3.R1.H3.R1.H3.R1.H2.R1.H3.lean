import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s37676 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277119) (lf 7305793463174249873470) (lf 57349)) (node (lf 10625756950164884619280) (lf 136349643374616) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907571876035) (lf 8486529204579442917448) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134568226422340206660) (lf 16845176912) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 9740205143287027277830) (lf 3309935) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131685) (lf 112162668904506) (lf 26941055131685) (lf 26941055131685)) (node (lf 981896882577490058) (lf 1144037459111002208) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13503584176538181550126) (lf 909801898499457032) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9731940489) (lf 13422911560) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 837764095804915756) (lf 12282388627) (lf 12282388627)) (node (lf 1531274456545771540) (lf 134700107366420) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 25233924214) (lf 7231817312605183361044) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805780631) (lf 1116994970222805003) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705567) (lf 8265123229802647207990) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241869909) (lf 134701181108260) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 7305676349792728727578) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 8043618169236979400728) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 981896876067078220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798886) (lf 5903624711100845686792) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5167521805) (lf 3375485) (lf 5167521805) (lf 5167521805)) (node (lf 95119232770189) (lf 136352864600136) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097464516) (lf 1103472077786349576) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974931) (lf 8191020978444014092300) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 16643981323) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 8043735273822407524396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023623) (lf 137998776270870) (lf 2023623) (lf 2023623)) (node (lf 2056429) (lf 8781370836397368541204) (lf 2056429) (lf 2056429))) (node (node (lf 6107160603) (lf 1144026464867303500) (lf 6107160603) (lf 6107160603)) (node (lf 140200551866551) (lf 8043681238323460374586) (lf 140200551866551) (lf 140200551866551)) (node (lf 1826911) (lf 1130507971483648042) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 891800694129475616) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642914) (lf 9150566928849641881624) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453701) (lf 8412697198885266473044) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755017) (lf 693629116385280008) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647179) (lf 10200743947) (lf 647179) (lf 647179)) (node (lf 4228243495) (lf 139652204838996) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 1103463281961631756) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 6051252709085342334988) (lf 2023635) (lf 2023635))) (node (node (lf 954846693886673028) (lf 1026915279751708683) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925142) (lf 9150611975841031946284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1646745) (lf 137999044706330) (lf 1646745) (lf 1646745)) (node (lf 14093884496544902529086) (lf 909808493958610964) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214764557) (lf 1026940568519524363) (lf 2214764557) (lf 2214764557)) (node (lf 104466222612640) (lf 9371927876426256826426) (lf 104466222612640) (lf 104466222612640)) (node (lf 140202833862815) (lf 138002266783818) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244331) (lf 891802893152731172) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7231862348606289805445) (lf 3375461) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 126455380754476) (lf 1400875) (lf 1400875)) (node (lf 110514207752328) (lf 9372062998708729348180) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315742797) (lf 7305703361494888349704) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695879) (lf 1026904286984699928) (lf 1695879) (lf 1695879)) (node (lf 1369121227842879504) (lf 15435907174) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1728595) (lf 137998105378828) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 7010528436916257636364) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671546515) (lf 1035927978913873974) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276715) (lf 8265042165009354391606) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357895706) (lf 137999447556128) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3350935) (lf 999881587628425238) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 136347495776267) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 9371864833728054919240) (lf 13624729795) (lf 13624729795)) (node (lf 15101321377) (lf 1130525565414785092) (lf 15101321377) (lf 15101321377)) (node (lf 3424565) (lf 8191264189316566958122) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548869) (lf 3178821) (lf 891820483728162884) (lf 548869)) (node (lf 10805780625) (lf 7527046284777389129752) (lf 10805780625) (lf 10805780625)) (node (lf 117111747322053) (lf 1117002666804592712) (lf 117111747322053) (lf 117111747322053)) (node (lf 125909316706469) (lf 134706147213416) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 900803497552822404) (lf 3391859) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403964965) (lf 125356808634426) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388921869) (lf 1144039658134257764) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718415) (lf 5682263784414951669772) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456905) (lf 14228217940) (lf 11879456905) (lf 11879456905)) (node (lf 20669939748) (lf 8043681230626878980140) (lf 20669939748) (lf 20669939748)) (node (lf 14295916741) (lf 1103469879702585366) (lf 14295916741) (lf 14295916741)) (node (lf 2056315) (lf 693635713455046676) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349909) (lf 954873081494143048) (lf 101715631349909) (lf 101715631349909)) (node (lf 11732696719070564040734) (lf 9371927874227233570870) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6510321741) (lf 138001058676774) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 909828290133966874) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204359) (lf 3490125) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 9150485864056349065240) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 1008918473831350348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941383) (lf 7453151213295266594824) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112709673787525) (lf 3473789) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707655931444491223180) (lf 123158993305676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 1130500272620437512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007667) (lf 6272568601973985820684) (lf 1007667) (lf 1007667))) (node (node (lf 7748434236364146507923) (lf 17046790270) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 954857686116761644) (lf 101717107957911) (lf 101717107957911)) (node (lf 14161600663) (lf 1130534358420930582) (lf 14161600663) (lf 14161600663)) (node (lf 2007261) (lf 855785094202769428) (lf 2007261) (lf 2007261))) (node (node (lf 85232590957989897410068490) (lf 1026937272333533268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551833759) (lf 900822187169611834) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701855) (lf 138000118448170) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244321) (lf 828753601907441700) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 9371972893730832941080) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 9371927890719907987540) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030211084331) (lf 8191075019440519381000) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 647215) (lf 819738704393715736) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 14630600794) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 1130488178260787212) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 7231844329804901122060) (lf 2056371) (lf 2056371))) (node (node (lf 116558434312324) (lf 1116987273641295883) (lf 116558434312324) (lf 116558434312324)) (node (lf 12416639129) (lf 1116987273641803820) (lf 12416639129) (lf 12416639129)) (node (lf 14295834777) (lf 1103472079396962336) (lf 14295834777) (lf 14295834777)) (node (lf 1148555360443678942) (lf 6272586621870053474326) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1279072873453092876) (lf 1117012563684425818) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1597507) (lf 9371972912422530613306) (lf 1597507) (lf 1597507)) (node (lf 140202699612367) (lf 138004682702958) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391789) (lf 891803991053746214) (lf 3391789) (lf 3391789)))) (node (node (node (lf 319495) (lf 3506533) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 102266795671606) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979639883) (lf 9150593986731289870426) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315497005) (lf 101164197412872) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842271574581133446) (lf 83572212711448) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450159) (lf 17046683754) (lf 1450159) (lf 1450159)) (node (lf 6107586579) (lf 1130488178797658132) (lf 6107586579) (lf 6107586579)) (node (lf 16712130791) (lf 855785093665898508) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 900822189384204346) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029098) (lf 8043699250522946633782) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733373595) (lf 1130496975964553252) (lf 121510733373595) (lf 121510733373595)) (node (lf 3383707) (lf 7231844337501482516506) (lf 3383707) (lf 3383707))) (node (node (lf 14966595743) (lf 1144050654123114616) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 8486457146985404858440) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 134703462613062) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 7305766433879904206896) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286731) (lf 3211591) (lf 909835983359918150) (lf 286731)) (node (lf 1335331) (lf 6863008534118911098904) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 8265096220299510841420) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074083391570215076) (lf 5903588682303826657288) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 221195) (lf 3408249) (lf 221195) (lf 221195)) (node (lf 11068532859376786292772) (lf 139650460008506) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132727140365) (lf 1130480481410842632) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040960177) (lf 6272559594774731063308) (lf 16040960177) (lf 16040960177))) (node (node (lf 1543675923) (lf 15301640203) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 900814490588217388) (lf 1499191) (lf 1499191)) (node (lf 14295802005) (lf 1130494776001740822) (lf 14295802005) (lf 14295802005)) (node (lf 1007675) (lf 828750302298767380) (lf 1007675) (lf 1007675))) (node (node (lf 12416393365) (lf 109960491778120) (lf 12416393365) (lf 12416393365)) (node (lf 12819325087) (lf 8486529194683838267446) (lf 12819325087) (lf 12819325087)) (node (lf 761933) (lf 1130514568285077542) (lf 761933) (lf 761933)) (node (lf 3326231) (lf 6272631663363885400096) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3260753) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 9150503878454858579992) (lf 1351717) (lf 1351717)) (node (lf 113812943986883) (lf 9150611993433217990732) (lf 113812943986883) (lf 113812943986883)) (node (lf 1108016365720846534) (lf 828744803935240200) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 136353133035596) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 1130511267736879112) (lf 5436465223) (lf 5436465223)) (node (lf 13651140118577370775602) (lf 6493947545257412608012) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 204821) (lf 900814488306286603) (lf 204821) (lf 204821)) (node (lf 135802102669479) (lf 8412697176895033917484) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843413) (lf 1130494776270176282) (lf 1843413) (lf 1843413)) (node (lf 1810621) (lf 855765300040679444) (lf 1810621) (lf 1810621))) (node (node (lf 981871590588432522) (lf 116555346771979) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12819308721) (lf 9371864826031473524794) (lf 12819308721) (lf 12819308721)) (node (lf 12913288357382577569822) (lf 1130534359763107882) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162407) (lf 7453250307880231714852) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3277151) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 100067101294636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 1026937270387376212) (lf 57729259970569) (lf 57729259970569)) (node (lf 58830516477995) (lf 7305658325498614562824) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302673) (lf 954846692946640920) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 126458870415456) (lf 12819226795) (lf 12819226795)) (node (lf 53331750412361) (lf 1130496974353940492) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056518695862450) (lf 6272631652368769122316) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256632915856673923078) (lf 837769595577647158) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 136351858475160) (lf 7527109351664846848054) (lf 136351858475160) (lf 136351858475160)) (node (lf 1794139) (lf 1130500274231050272) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 720658410730946582) (lf 3162371) (lf 3162371))) (node (node (lf 2214846487) (lf 1117015860944044043) (lf 2214846487) (lf 2214846487)) (node (lf 5570617411) (lf 9372062984415078187066) (lf 5570617411) (lf 5570617411)) (node (lf 9371954918371161129118) (lf 138001460625470) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522861) (lf 7305703380186586021930) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 119858981978166) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918090) (lf 9371972930014716657754) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941677) (lf 7305793433487435923464) (lf 1941677) (lf 1941677))) (node (node (lf 3288473613) (lf 11543085067) (lf 3288473613) (lf 3288473613)) (node (lf 1450129) (lf 8264961094718503436332) (lf 1450129) (lf 1450129)) (node (lf 1794259) (lf 1130494775867523092) (lf 1794259) (lf 1794259)) (node (lf 2089207) (lf 909804097522712588) (lf 2089207) (lf 2089207))) (node (node (lf 18143619751945) (lf 981886979388424203) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227823600260169882) (lf 9371864823832450269238) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 120410684874907) (lf 138001058660388) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 6272631660065350516762) (lf 3293449) (lf 3293449))) (node (node (lf 12819095703) (lf 109961363914776) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 8412697192288196706376) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 138001997692998) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 891820490707484740) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548899) (lf 3342663) (lf 548899) (lf 548899)) (node (lf 3422904355) (lf 819738702179123224) (lf 3422904355) (lf 3422904355)) (node (lf 8412670172896167502018) (lf 9150539935839179931724) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616103) (lf 7305541231908302716936) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1269899) (lf 3506553) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 123158724870216) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939107644646129676) (lf 1130485978969063432) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1949872) (lf 7231790286609372577804) (lf 1949872) (lf 1949872))) (node (node (lf 5570256915) (lf 15436177510) (lf 5570256915) (lf 5570256915)) (node (lf 34638307581975) (lf 8412634126500250615852) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728663) (lf 1130507970141470742) (lf 1728663) (lf 1728663)) (node (lf 1007725) (lf 7453205263087864905748) (lf 1007725) (lf 1007725))) (node (node (lf 12416393353) (lf 1026932871938015243) (lf 12416393353) (lf 12416393353)) (node (lf 17114325175) (lf 9371981917422762115126) (lf 17114325175) (lf 17114325175)) (node (lf 15101305045) (lf 137999850209318) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 101165808025632) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3391829) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 8486457120597125791768) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503777987) (lf 1117004865827848268) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720617126) (lf 675614717875765256) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 253969) (lf 83571943604235) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 125358553464916) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1130525561388253192) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 7305604284502109274124) (lf 2007251) (lf 2007251))) (node (node (lf 696341) (lf 954857684640038923) (lf 696341) (lf 696341)) (node (lf 105015642742935) (lf 8412724198492798189612) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843401) (lf 1130507970409906202) (lf 1843401) (lf 1843401)) (node (lf 69826975227967) (lf 882786897804951572) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 2214813717) (lf 1144030862041055243) (lf 2214813717) (lf 2214813717)) (node (lf 12685090977) (lf 8265123232001670463546) (lf 12685090977) (lf 12685090977)) (node (lf 15101321423) (lf 138000521101360) (lf 15101321423) (lf 15101321423)) (node (lf 3309863) (lf 7305793448880598712356) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583015338118) (lf 116559775957036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 9150621005030519259220) (lf 13490512069) (lf 13490512069)) (node (lf 109412288167125515646877738) (lf 6494019600652427411464) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433739) (lf 981868287690473483) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 126459138850916) (lf 16040583343) (lf 16040583343)) (node (lf 12396576851988690042896) (lf 1130514566540247052) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023543) (lf 738667311682322444) (lf 2023543) (lf 2023543))) (node (node (lf 100615985504407) (lf 981884780365135883) (lf 100615985504407) (lf 100615985504407)) (node (lf 11585104751532957909034) (lf 8412553067204515938358) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909840411) (lf 1130514567882424352) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 891795194960723990) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 1117018059967332363) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 8412634141893413404744) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457348688) (lf 1130534361105285182) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309873) (lf 7453376411968333201450) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9739988966106397196292) (lf 3506539) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837765199746654346) (lf 12214681654) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 120410282221763) (lf 9372063002007264231514) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 891787498379329544) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 12214951990) (lf 5435957257) (lf 5435957257)) (node (lf 417811) (lf 9371765739143089799212) (lf 417811) (lf 417811)) (node (lf 14698569875) (lf 1130512368053829652) (lf 14698569875) (lf 14698569875)) (node (lf 2023607) (lf 675621314945531924) (lf 2023607) (lf 2023607))) (node (node (lf 101715094462613) (lf 1026922976333217803) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 8486457137089800208438) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 1130514568150859812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326221) (lf 6494019610548032061466) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 123155503644696) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 9371927884122838220872) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1035953273856082082) (lf 138002266128458) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506491) (lf 108864000032838) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90117) (lf 3309887) (lf 7453376422963449479230) (lf 90117)) (node (lf 10805829785) (lf 139648178307096) (lf 10805829785) (lf 10805829785)) (node (lf 117111747289283) (lf 1026930673317609544) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134568226422340206628) (lf 138004682096720) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 684626317392527492) (lf 3342703) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055131661) (lf 116560715481146) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982089117834) (lf 9372063005305799114848) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114718439) (lf 74773770665992) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 13690830859) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 9150422824656682041388) (lf 12550824099) (lf 12550824099)) (node (lf 12544200348022960848916) (lf 137998642249748) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 25233924200) (lf 7305604288900155785236) (lf 25233924200) (lf 25233924200))) (node (node (lf 101715094462601) (lf 1116994971498381370) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216672815) (lf 8412697182392592056374) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241869901) (lf 1130534359360454692) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 7453250302382673575962) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 837753100688637976) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167501956) (lf 9150566957436944203852) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526599) (lf 828743704423596040) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5167751181) (lf 3391869) (lf 5167751181) (lf 5167751181)) (node (lf 97318390243469) (lf 139651399532616) (lf 97318390243469) (lf 97318390243469)) (node (lf 990904631520952460) (lf 1130493675550572552) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974899) (lf 666609717644263436) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 16644137080) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 8265096202707324796972) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1630359) (lf 1130525562327777302) (lf 1630359) (lf 1630359)) (node (lf 2056413) (lf 7231862348601457147924) (lf 2056413) (lf 2056413))) (node (node (lf 3959644179) (lf 981901276328181844) (lf 3959644179) (lf 3959644179)) (node (lf 140200551866543) (lf 8265042167208377647162) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690034767) (lf 1130511270018580522) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440925) (lf 909815091028377632) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 125355399856260) (lf 9371927857734559154200) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259987013) (lf 8486484175180238897236) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 828750301493461000) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385031) (lf 10201686040) (lf 385031) (lf 385031)) (node (lf 7449468967) (lf 123159932829786) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 1130484879725854732) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 6272613637970259607564) (lf 2023603) (lf 2023603))) (node (node (lf 116558434312338) (lf 1035922481624170540) (lf 116558434312338) (lf 116558434312338)) (node (lf 9076626847213796245654) (lf 9371972904725949218860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2039961) (lf 1130525562596212762) (lf 2039961) (lf 2039961)) (node (lf 14093884496544902398014) (lf 909808495569223700) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10478164982626674442252) (lf 119853881704459) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 104466222547104) (lf 8412724206189379584058) (lf 104466222547104) (lf 104466222547104)) (node (lf 14967070927) (lf 16845832272) (lf 14967070927) (lf 14967070927)) (node (lf 3309867) (lf 999889283538616356) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (node (lf 32438613270563) (lf 11543593004) (lf 32438613270563) (lf 32438613270563)) (node (lf 1663051) (lf 8412724223781565628506) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 882806691161735176) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433759) (lf 1026904287253135384) (lf 1433759) (lf 1433759)) (node (lf 167129056133136) (lf 136354877866086) (lf 167129056133136) (lf 167129056133136)) (node (lf 6107603027) (lf 1130534357749841932) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 7453250294686092181516) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159251) (lf 100064887128118) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276699) (lf 8412616117599299239990) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584816600607743361050) (lf 1130534359092019232) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3449251) (lf 6272613645666841002010) (lf 3449251) (lf 3449251))) (node (node (lf 10805829787) (lf 136348770959466) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 8043735289215570313288) (lf 14161600707) (lf 14161600707)) (node (lf 15101304993) (lf 134703328591940) (lf 15101304993) (lf 15101304993)) (node (lf 3473717) (lf 909820590197129258) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286727) (lf 3195205) (lf 8191246189211708604484) (lf 286727)) (node (lf 15100813465) (lf 7822194189957278826520) (lf 15100813465) (lf 15100813465)) (node (lf 125907840344261) (lf 1144024264971468872) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820260036) (lf 138004682096744) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 900803498022609030) (lf 3424627) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926403964941) (lf 126456320278586) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 9372063007504822370404) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718383) (lf 5903624713299868942348) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879587985) (lf 14630871130) (lf 11879587985) (lf 11879587985)) (node (lf 20669939732) (lf 8265042159511796252716) (lf 20669939732) (lf 20669939732)) (node (lf 117112149942421) (lf 1130491477466808342) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040507) (lf 8781343814799604269076) (lf 1040507) (lf 1040507))) (node (node (lf 10805780629) (lf 981894679258415176) (lf 10805780629) (lf 10805780629)) (node (lf 96114251522628260181950494) (lf 8412724203990356328502) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 794717) (lf 1130507971215212582) (lf 794717) (lf 794717)) (node (lf 3227927) (lf 101165405175834) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3539277) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 9371846792941266337816) (lf 12013887651) (lf 12013887651)) (node (lf 12027736542807803314182) (lf 9150593979034708475980) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805726941351) (lf 666607517010395144) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 125358016593996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097415308) (lf 134702523547656) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 811091) (lf 6051225687487578062860) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 819749699509993516) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 9150539918246993887276) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577716423) (lf 1103469879971020826) (lf 16577716423) (lf 16577716423)) (node (lf 2007229) (lf 891813891221798932) (lf 2007229) (lf 2007229))) (node (node (lf 120409073901723) (lf 1026937269984591883) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371806279240076607646) (lf 8043699252721969889338) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 69825364451407) (lf 1130525563669954602) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277089) (lf 828755800930730020) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 1116976278525526040) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 8412724220483030745172) (lf 57729259986953) (lf 57729259986953)) (node (lf 59930564976683) (lf 720650714149552136) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 81605370723245044590002182) (lf 900803497686532120) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 136354072559706) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 1130491476795719692) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 7305631306099873546252) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 1116987274916986924) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 1144008871808679980) (lf 16711622839) (lf 16711622839)) (node (lf 16711852185) (lf 1130493677161185312) (lf 16711852185) (lf 16711852185)) (node (lf 1148555360443678910) (lf 828747003898052630) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1279072873855746060) (lf 1144034161180262490) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 4765294659) (lf 9371981919621785370682) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612319) (lf 1130511271360757822) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440941) (lf 891803992664358950) (lf 3440941) (lf 3440941)))) (node (node (node (lf 581639) (lf 3539301) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 109963377180726) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979607107) (lf 9371954915616207143002) (lf 58829979607107) (lf 58829979607107)) (node (lf 13429720636300764741676) (lf 7305766411889671651336) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1187857) (lf 1116976279532273688) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 139654620758136) (lf 11879686289) (lf 11879686289)) (node (lf 1745107) (lf 1130491477332590612) (lf 1745107) (lf 1745107)) (node (lf 2040055) (lf 101164465848332) (lf 2040055) (lf 2040055))) (node (node (lf 18143619768341) (lf 918836587893719098) (lf 18143619768341) (lf 18143619768341)) (node (lf 9224227824150620029082) (lf 8412634131997808754742) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066955) (lf 1130500274499485732) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 7305631313796454940698) (lf 3178761) (lf 3178761))) (node (node (lf 10671579287) (lf 94568200896536) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 954873079279550536) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 138001997496390) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 891809488611885104) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 108858631127110) (lf 548875)) (node (lf 2617548835) (lf 7822239225953552613400) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 8412670172889455689804) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820014244) (lf 6051162634893771505672) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 352267) (lf 3424633) (lf 352267) (lf 352267)) (node (lf 11068532859376786292748) (lf 112163608428616) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928551661581) (lf 1103463281693196296) (lf 59928551661581) (lf 59928551661581)) (node (lf 1949932) (lf 6493920523659648335884) (lf 1949932) (lf 1949932))) (node (node (lf 1812111379) (lf 15301959780) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 7822338316140471222316) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002017000365523092) (lf 1130496975025029142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089211) (lf 7010483405318030360596) (lf 2089211) (lf 2089211))) (node (node (lf 101715631349897) (lf 954875280517398604) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114325179) (lf 1026920777712959542) (lf 17114325179) (lf 17114325179)) (node (lf 15101305051) (lf 137999850012710) (lf 15101305051) (lf 15101305051)) (node (lf 3424537) (lf 828755800662294560) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3293521) (lf 1597579) (lf 1597579)) (node (lf 6778298403) (lf 9371864807339775852568) (lf 6778298403) (lf 6778298403)) (node (lf 13893181639) (lf 9371972922318135263308) (lf 13893181639) (lf 13893181639)) (node (lf 1108016365720846502) (lf 7305586267904576503816) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 918828891648401546) (lf 3408255) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288719403) (lf 139651667968076) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 1130512367248523272) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 828747003226963980) (lf 2023669) (lf 2023669))) (node (node (lf 5704458261) (lf 900814492802809900) (lf 5704458261) (lf 5704458261)) (node (lf 105015642841255) (lf 981879283881033772) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745097) (lf 1130496975293464602) (lf 1745097) (lf 1745097)) (node (lf 1126034063100707004) (lf 7305793440084505690132) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 981886983952621706) (lf 116557561544788) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819308705) (lf 8043735281518988918842) (lf 12819308705) (lf 12819308705)) (node (lf 15101321435) (lf 1130507971886301232) (lf 15101321435) (lf 15101321435)) (node (lf 3211559) (lf 765702103586127908) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912193109417990) (lf 102266124582956) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874249) (lf 9150611997831264501844) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288176133265261609034) (lf 747672310303211528) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1433745) (lf 954846689523597323) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 15033253984) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 138001058463756) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040053) (lf 828752500785184780) (lf 2040053) (lf 2040053))) (node (node (lf 10256632915856606773254) (lf 918834388870463542) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1531963) (lf 7822257256844736544822) (lf 1531963) (lf 1531963)) (node (lf 52233044189211) (lf 138001058627616) (lf 52233044189211) (lf 52233044189211)) (node (lf 3187075) (lf 6272631657866327261206) (lf 3187075) (lf 3187075))) (node (node (lf 4228128799) (lf 1144037459983581280) (lf 4228128799) (lf 4228128799)) (node (lf 6644359235) (lf 7822338331533634011208) (lf 6644359235) (lf 6644359235)) (node (lf 1843297) (lf 1130525565012131902) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 792726999885283370) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 123157516910646) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385788735498) (lf 1035947768177016922) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676941) (lf 882780299124572168) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 11543863340) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 8412535047308448284716) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 1130496974890811412) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 828744804740546580) (lf 17114783927) (lf 17114783927))) (node (node (lf 1261025489527668744) (lf 981886982677020730) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1548475) (lf 8043735279319965663286) (lf 1548475) (lf 1548475)) (node (lf 9224371956933029675210) (lf 1130507971080994852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326217) (lf 6493992588950267789338) (lf 3326217) (lf 3326217))) (node (node (lf 14966579351) (lf 112160387203096) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 8486484168583169130568) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 1130534361642156102) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 107764488208452) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6644129827) (lf 9150404799263056248856) (lf 6644129827) (lf 6644129827)) (node (lf 7822338331541218279556) (lf 9371900864724097204300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273252903) (lf 630578719991365640) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1400971) (lf 3539321) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 125357748158536) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114897932) (lf 1130488177992351752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1933488) (lf 7305577262904345001996) (lf 1933488) (lf 1933488))) (node (node (lf 10134659219) (lf 1106026) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161703) (lf 918828889097732140) (lf 65425170161703) (lf 65425170161703)) (node (lf 1827015) (lf 1130511268676403222) (lf 1827015) (lf 1827015)) (node (lf 1007709) (lf 720657309608706068) (lf 1007709) (lf 1007709))) (node (node (lf 6789122479188201341064) (lf 112157300195339) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114325167) (lf 1116992771199942710) (lf 17114325167) (lf 17114325167)) (node (lf 15101305037) (lf 1130534359494672422) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 7305793446681575456800) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 954846691000483864) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503843527) (lf 1144026463994724428) (lf 15503843527) (lf 15503843527)) (node (lf 9076870067985174806694) (lf 5903651732698609958920) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385041) (lf 100064886702087) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 126458065109076) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 134699302060040) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 7453178237092054122508) (lf 2007219) (lf 2007219))) (node (node (lf 117108257235091) (lf 954857688331354156) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 1008900881645305900) (lf 135801968320663) (lf 135801968320663)) (node (lf 2040033) (lf 1130511268944838682) (lf 2040033) (lf 2040033)) (node (lf 69826975096895) (lf 891794095449096212) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 2214813709) (lf 1144030862913814612) (lf 2214813709) (lf 2214813709)) (node (lf 12685025441) (lf 8412697184591615311930) (lf 12685025441) (lf 12685025441)) (node (lf 17114603743) (lf 1130525564072607792) (lf 17114603743) (lf 17114603743)) (node (lf 3326247) (lf 882795692287361060) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 119858310889516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 9371981933915436531796) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176132714901618730) (lf 7305676339897124077576) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1695883) (lf 981868290979348504) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 15301689444) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502292496) (lf 137998105182220) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523817079) (lf 6272640659568023879692) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671562903) (lf 981884783653765174) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909018) (lf 837769593363054646) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 50033349713947) (lf 137999447359520) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260675) (lf 8191246163922941165590) (lf 3260675) (lf 3260675))) (node (node (lf 6375596059) (lf 1117018061242564708) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 8486421118188385828936) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457348640) (lf 1103490773510832196) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326257) (lf 891806190077001770) (lf 3326257) (lf 3326257)))) (node (node (node (lf 79791760533807327459983364) (lf 3539307) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 837764100167843978) (lf 136351656640566) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8043708269824413548682) (lf 1026943867457142880) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324327) (lf 8191246156226359771144) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288604689) (lf 12482723847) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 7379535393577343860780) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 1130514567077117972) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 6272586620770541846548) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 102261695397895) (lf 10268893333) (lf 10268893333)) (node (lf 34638576148527) (lf 954863183674900534) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956382669815962) (lf 134701180911652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162383) (lf 828755800259641370) (lf 3162383) (lf 3162383))) (node (node (lf 6509830175) (lf 125354526933016) (lf 6509830175) (lf 6509830175)) (node (lf 97926681079912863791333380) (lf 8412724213885960978504) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1130534361910591562) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 122058139484240) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 891817185193279550) (lf 155653)) (node (lf 123705863954585) (lf 6715389545532692463640) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907840311491) (lf 9150611991234194735176) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134568224772871192612) (lf 138003608305758) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 7379382255801213173892) (lf 3482023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416811) (lf 119859250413626) (lf 59926672416811) (lf 59926672416811)) (node (lf 1679437) (lf 9150621013826612281444) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 999873891047030792) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 13691347020) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 7527172396562072010796) (lf 12550824083) (lf 12550824083)) (node (lf 1531274456545656852) (lf 1130534358286712852) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 16712130745) (lf 7453178241490100633620) (lf 16712130745) (lf 16712130745))) (node (node (lf 10268893321) (lf 1144016569262653498) (lf 10268893321) (lf 10268893321)) (node (lf 11732412989545260630046) (lf 981884781439172662) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 761947) (lf 1130496976098770982) (lf 761947) (lf 761947)) (node (lf 3326223) (lf 765696604417376282) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597573) (lf 3440973) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 7822320290746845429784) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 9371927886321861476428) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 7231790284410349322248) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 116561923440716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062962225558880396) (lf 1130494775062216712) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1007715) (lf 8781316788803793485836) (lf 1007715) (lf 1007715))) (node (node (lf 12013756563) (lf 17046683655) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 8412670155297269645356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2023575) (lf 134700241584150) (lf 2023575) (lf 2023575)) (node (lf 2056381) (lf 8191102047635353419796) (lf 2056381) (lf 2056381))) (node (node (lf 6107127827) (lf 1008922873824018516) (lf 6107127827) (lf 6107127827)) (node (lf 140200551866527) (lf 8412616119798322495546) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825498701915) (lf 1130512369530224682) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490077) (lf 87967910199328) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 8412724187497681911832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 981901274113589332) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 7305631303900850290696) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 385055) (lf 819738704125280280) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 125358956118106) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 1130485979237498892) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 828750301761896460) (lf 2056419) (lf 2056419))) (node (node (lf 954846693886673028) (lf 94565113888779) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651826838) (lf 9150620983040286703660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101239497) (lf 137999044902938) (lf 15101239497) (lf 15101239497)) (node (lf 140204310388959) (lf 81370840432660) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1279072873855795220) (lf 119856096428122) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 104465954111648) (lf 9371954898024021098554) (lf 104465954111648) (lf 104465954111648)) (node (lf 17114587355) (lf 138003608961118) (lf 17114587355) (lf 17114587355)) (node (lf 3326251) (lf 828755801064947750) (lf 3326251) (lf 3326251)))) (node (node (node (lf 73735) (lf 3424613) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 136350985551916) (lf 58827831877675) (lf 58827831877675)) (node (lf 50032947060803) (lf 8486511200076538052698) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315693645) (lf 891813890416492552) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695903) (lf 1035911486239457304) (lf 1695903) (lf 1695903)) (node (lf 167129056116752) (lf 139653412798566) (lf 167129056116752) (lf 167129056116752)) (node (lf 5704933395) (lf 1130485979774369812) (lf 5704933395) (lf 5704933395)) (node (lf 7986798647) (lf 765688909446594572) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282224791) (lf 1116992771199516683) (lf 12282224791) (lf 12282224791)) (node (lf 105015911211163) (lf 8486403093894271664182) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350219) (lf 1130494776941264932) (lf 122610379350219) (lf 122610379350219)) (node (lf 3514795) (lf 828750302701420570) (lf 3514795) (lf 3514795))) (node (node (lf 10805829783) (lf 139647305891946) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 8265096218100487585864) (lf 15235342531) (lf 15235342531)) (node (lf 123709958095008) (lf 1130534361507938372) (lf 123709958095008) (lf 123709958095008)) (node (lf 3506485) (lf 882806693846089776) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548871) (lf 3227973) (lf 891820485338775620) (lf 548871)) (node (lf 15100813457) (lf 774702705905336344) (lf 15100813457) (lf 15100813457)) (node (lf 125908377215173) (lf 9372062992111659581512) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099008066820260004) (lf 5460866824533992112136) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 12483117114) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710733) (lf 1144040757645885542) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773452495) (lf 6051198665889813790732) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 792721505079361672) (lf 15033491552) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 169328146415636) (lf 8412616112101741101100) (lf 169328146415636) (lf 169328146415636)) (node (lf 14832804037) (lf 1103472078725873686) (lf 14832804037) (lf 14832804037)) (node (lf 1007723) (lf 6051252713483388846100) (lf 1007723) (lf 1007723))) (node (node (lf 101715094446217) (lf 1026930675532202056) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325111) (lf 1008906379203444790) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 1130511269750145062) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 891797393983979546) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 7822338305145354944536) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106405347334) (lf 9371954907919625748556) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407143297191) (lf 8191020976244990836744) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 774698310208405636) (lf 3539325) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 126457528238156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 138001058430984) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 6125012663782550487052) (lf 811059) (lf 811059))) (node (node (lf 172051) (lf 837764092583575563) (lf 172051) (lf 172051)) (node (lf 105015777091735) (lf 9371900847131911159852) (lf 105015777091735) (lf 105015777091735)) (node (lf 14966907031) (lf 1130491477735243802) (lf 14966907031) (lf 14966907031)) (node (lf 1941725) (lf 101165002719252) (lf 1941725) (lf 1941725))) (node (node (lf 120409073868947) (lf 1035944471588290644) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819341497) (lf 918836585679126586) (lf 12819341497) (lf 12819341497)) (node (lf 12913153249393756454942) (lf 134701583761450) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178789) (lf 7010528450110397169700) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 1143997876692402200) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 1008922871877861460) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076801067) (lf 6272631650169745866760) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1187979) (lf 918817895927611416) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 139652607492186) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 1130493675819008012) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 7453205258689818394636) (lf 1859763) (lf 1859763))) (node (node (lf 84022336846697872777953286) (lf 1144008872681259052) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136901614297241) (lf 9372062976718496792620) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101141145) (lf 1130494776672829472) (lf 15101141145) (lf 15101141145)) (node (lf 1148555360443547838) (lf 828750302432985110) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1302559) (lf 1144034161448697946) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 1116994970223198266) (lf 5033730115) (lf 5033730115)) (node (lf 17114587343) (lf 1130512370872401982) (lf 17114587343) (lf 17114587343)) (node (lf 3457325) (lf 91266445082662) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122439) (lf 3457383) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 112162400469046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 1026940568922259546) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941733) (lf 8191210127429340741640) (lf 1941733) (lf 1941733))) (node (node (lf 1140957193) (lf 1116976278524854283) (lf 1140957193) (lf 1140957193)) (node (lf 1450157) (lf 7379517379178834346028) (lf 1450157) (lf 1450157)) (node (lf 14698586323) (lf 1103472078591655956) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 891789697402585100) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 954865381221548043) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150619963546) (lf 918834386655871030) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066907) (lf 134702523777060) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 7453205266386399789082) (lf 3227913) (lf 3227913))) (node (node (lf 12819095707) (lf 100065759117336) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 9150539933640156676168) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 1130525565549002822) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 891809490222497840) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 999907975907491910) (lf 286739)) (node (lf 2885984291) (lf 8043600154838469885976) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 8486457149184428113996) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 6272523563778688778248) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 3449251) (lf 614411) (lf 614411)) (node (lf 11068532857727317475340) (lf 116561655005256) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947140) (lf 1130484879457419272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15973843120) (lf 828743704692031500) (lf 15973843120) (lf 15973843120))) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680279) (lf 8043699245025388494892) (lf 34638307680279) (lf 34638307680279)) (node (lf 1827027) (lf 1130500273559961622) (lf 1827027) (lf 1827027)) (node (lf 2056411) (lf 7231844334202947633172) (lf 2056411) (lf 2056411))) (node (node (lf 10805780617) (lf 981896878281670732) (lf 10805780617) (lf 10805780617)) (node (lf 12819292335) (lf 9150611981338590085174) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 1130525563401519142) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 7453250305681208459296) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (node (lf 6778363941) (lf 8043735262827291246616) (lf 6778363941) (lf 6778363941)) (node (lf 127007486189767) (lf 9150621000632472748108) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071983720075411622) (lf 675614716265152520) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 918828891447050372) (lf 3506559) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288719399) (lf 119860995244116) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 1130514566271811592) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 7010456379322219577356) (lf 2056437) (lf 2056437))) (node (node (lf 5704458261) (lf 918828887084204043) (lf 5704458261) (lf 5704458261)) (node (lf 105015642841239) (lf 9150566939844758159404) (lf 105015642841239) (lf 105015642841239)) (node (lf 2040021) (lf 1130500273828397082) (lf 2040021) (lf 2040021)) (node (lf 2089087) (lf 7453367392674450538516) (lf 2089087) (lf 2089087))) (node (node (lf 981886983751221386) (lf 1117009264881107028) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819243169) (lf 8412670162993851039802) (lf 12819243169) (lf 12819243169)) (node (lf 140202833862875) (lf 1130512369932877872) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227943) (lf 792723701350400036) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3342687) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 109962706092076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532526851584983048) (lf 9371972926716181774420) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 109412288176133265261609002) (lf 8191102041038283653128) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695889) (lf 954846693215076376) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 136354475212896) (lf 12819226791) (lf 12819226791)) (node (lf 53331750363153) (lf 1130507969470382092) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007269) (lf 7453223273088327909388) (lf 2007269) (lf 2007269))) (node (node (lf 100615582834835) (lf 954863182198259723) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576050203) (lf 8043618185729653817398) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398212635) (lf 1130507970812559392) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195139) (lf 8191102048734865047574) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 125351439925259) (lf 6375612447) (lf 6375612447)) (node (lf 5570650179) (lf 8043699260418551283784) (lf 5570650179) (lf 5570650179)) (node (lf 53332689952801) (lf 134702925938750) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 101166479114282) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3441003) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 125356540198966) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813212455107) (lf 1117012562409242714) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676909) (lf 882780300735184904) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731785) (lf 12214919222) (lf 2214731785) (lf 2214731785)) (node (lf 450611) (lf 819749697295401004) (lf 450611) (lf 450611)) (node (lf 1728659) (lf 138001058529300) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 7305586274501646270484) (lf 2023655) (lf 2023655))) (node (node (lf 88520954929301) (lf 1008908577555300359) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685107373) (lf 8265096208204882935862) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 1130511269615927332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 6272640667264605274138) (lf 3178765) (lf 3178765))) (node (node (lf 14966841503) (lf 116558433779736) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 981894677043822664) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 138002265931850) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 107764488405060) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 9371765728147973521432) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 8265123241897275113548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808136231) (lf 630578721601978376) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 3187075) (lf 1663115) (lf 1663115)) (node (lf 130304007577771) (lf 126457259802696) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713566560397) (lf 1103469878763061256) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007735) (lf 7453151215494289850380) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 1138794) (lf 10403094675) (lf 10403094675)) (node (lf 65425170161687) (lf 9150503889449974857772) (lf 65425170161687) (lf 65425170161687)) (node (lf 2023647) (lf 1130512368188047382) (lf 2023647) (lf 2023647)) (node (lf 893021) (lf 8191075026037589147668) (lf 893021) (lf 893021))) (node (node (lf 1269787) (lf 112159515033676) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 1144014369366818870) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 1130500274902138922) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 882793493264105504) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 9150539907251877609496) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 9372062994310682837068) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 6272586614173472079880) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647185) (lf 100064618266635) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 14227947604) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 137997836943368) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 693631313797922828) (lf 2056439) (lf 2056439))) (node (node (lf 117108257235077) (lf 981879286095626284) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 9150593961442522431532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843353) (lf 1130512368456482842) (lf 1843353) (lf 1843353)) (node (lf 69826438225983) (lf 8191246162823429537812) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6241394715) (lf 1008926169741606923) (lf 6241394715) (lf 6241394715)) (node (lf 12416589985) (lf 981886980462428218) (lf 12416589985) (lf 12416589985)) (node (lf 15101321375) (lf 138001461477438) (lf 15101321375) (lf 15101321375)) (node (lf 3162411) (lf 8781532974780047196196) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531652230) (lf 123156845821996) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512009) (lf 1117009263874359380) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 7453250292487068925960) (lf 1941613) (lf 1941613))) (node (node (lf 1302663) (lf 1008889888475185176) (lf 1302663) (lf 1302663)) (node (lf 1369121227842879504) (lf 136354743648356) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396644407632502259728) (lf 1130525561656688652) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 828753600296828940) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282175639) (lf 1008906378532012043) (lf 12282175639) (lf 12282175639)) (node (lf 11585104749883086422042) (lf 9371783759039157452854) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961290) (lf 1130525562998865952) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293443) (lf 891795196571336726) (lf 3293443) (lf 3293443))) (node (node (lf 4228112407) (lf 1144039659006836836) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 918844282260521032) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401323032608) (lf 1130512371275055172) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3375413) (lf 891806191687614506) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205138888510980100) (lf 3342701) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837765199679471754) (lf 139650191573046) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 927853687049044106) (lf 9150612004428334268512) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324303) (lf 891787499989942280) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5436088337) (lf 12483387450) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 7527109346167288709164) (lf 12550856883) (lf 12550856883)) (node (lf 51132995510293) (lf 137998642053140) (lf 51132995510293) (lf 51132995510293)) (node (lf 206716307161192) (lf 828747003763834900) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 88520954929289) (lf 102261695397899) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823216705591) (lf 9150539923744552026166) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810525) (lf 137999715794980) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 7010528444612839030810) (lf 3211535) (lf 3211535))) (node (node (lf 6509830169) (lf 126454038577176) (lf 6509830169) (lf 6509830169)) (node (lf 97926681115943859833552900) (lf 8486511190180933402696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 59930430971941) (lf 138003608223824) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162431) (lf 12348883024) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 891817186803892286) (lf 286725)) (node (lf 15100813471) (lf 6862963498122637312024) (lf 15100813471) (lf 15100813471)) (node (lf 125908377182403) (lf 1035937872572366920) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134568226422339960868) (lf 1130534363252768862) (lf 13134568226422339960868) (lf 13134568226422339960868))) (node (node (lf 900799099506311300) (lf 3359091) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 123157785346106) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 1117018059967381604) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 5534689831825006821388) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715081) (lf 14228185172) (lf 10805715081) (lf 10805715081)) (node (lf 837769598262853778) (lf 7822320301741961707564) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832804051) (lf 1130488178931875862) (lf 14832804051) (lf 14832804051)) (node (lf 136905708437688) (lf 693635711844433940) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12416393367) (lf 918844284475113544) (lf 12416393367) (lf 12416393367)) (node (lf 11732696719070832476190) (lf 9150566945342316298294) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6510321749) (lf 1130500274633703462) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 855785094605422618) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 12013854883) (lf 8412616101106624823320) (lf 12013854883) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 8412724216084984234060) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 127008828350631) (lf 7305577260705321746440) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488486564) (lf 119860458373196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472097464460) (lf 1130496974085505032) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1007699) (lf 5682272791614206427148) (lf 1007699) (lf 1007699))) (node (node (lf 14161240211) (lf 17046683659) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 8486457131592242069548) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967005383) (lf 137998776467478) (lf 14967005383) (lf 14967005383)) (node (lf 2007277) (lf 828755799856988180) (lf 2007277) (lf 2007277))) (node (node (lf 6107389979) (lf 1008922874092453972) (lf 6107389979) (lf 6107389979)) (node (lf 140200551833775) (lf 8486403096093294919738) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701903) (lf 1130514568553513002) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522845) (lf 6272640672762163413028) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 2483134469) (lf 2483134469)) (node (lf 125355869642884) (lf 9150611964845915668504) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729796874311) (lf 9150566961834990714964) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030211084363) (lf 720650712538939400) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 647199) (lf 819738698689216523) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 126458467762266) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 1103466580496564236) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 7010483400919983849484) (lf 2056403) (lf 2056403))) (node (node (lf 116558232961156) (lf 94567328989228) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653868811560468630) (lf 9371981911925203976236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101239449) (lf 1130534358689366042) (lf 15101239449) (lf 15101239449)) (node (lf 140203773386943) (lf 999880488116797460) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1279072873855795212) (lf 1117012562409111563) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 103366442483872) (lf 1026922976736215098) (lf 103366442483872) (lf 103366442483872)) (node (lf 14967070879) (lf 16443179112) (lf 14967070879) (lf 14967070879)) (node (lf 3375405) (lf 7305793449980110340134) (lf 3375405) (lf 3375405)))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 139649520484396) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979623499) (lf 1008926170412744794) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693613) (lf 101164197216264) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695919) (lf 83571944275992) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 16643981418) (lf 11879702701) (lf 11879702701)) (node (lf 6107586627) (lf 1103466581033435156) (lf 6107586627) (lf 6107586627)) (node (lf 17114800375) (lf 792710507210866700) (lf 17114800375) (lf 17114800375))) (node (node (lf 6715326495144419672198) (lf 1116992772475125814) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 102816351084699) (lf 7822338321638029361206) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350171) (lf 1103475378200330276) (lf 122610379350171) (lf 122610379350171)) (node (lf 3547567) (lf 7010483408616565243930) (lf 3547567) (lf 3547567))) (node (node (lf 12819112095) (lf 1144050653250650123) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 8412670170690432434248) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 1130514570432561222) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 891813893100847152) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 107759119499332) (lf 155659)) (node (lf 1008894837821472912) (lf 9150359763266782461976) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907571875973) (lf 8043735291414593568844) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099004218327990436) (lf 5682227753418909384712) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 106507) (lf 3375481) (lf 106507) (lf 106507)) (node (lf 59926403915789) (lf 136351925076026) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 1144050653250650218) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712428351662) (lf 6124985642184786214924) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1204243) (lf 15033171979) (lf 1204243) (lf 1204243)) (node (lf 20669825044) (lf 8486403088396713525292) (lf 20669825044) (lf 20669825044)) (node (lf 14832803989) (lf 1130493676490096662) (lf 14832803989) (lf 14832803989)) (node (lf 1007707) (lf 6272613642368306118676) (lf 1007707) (lf 1007707))) (node (node (lf 10268876937) (lf 109958276907019) (lf 10268876937) (lf 10268876937)) (node (lf 12819325103) (lf 9371954895824997842998) (lf 12819325103) (lf 12819325103)) (node (lf 761941) (lf 1130512369261789222) (lf 761941) (lf 761941)) (node (lf 3293463) (lf 891797395594592282) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 8412634115505134338072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 1026932872340865100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805189808295) (lf 666607518621007880) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 918813498284261508) (lf 3359103) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488437388) (lf 13691076684) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465227) (lf 1130507969201946632) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 6272586616372495335436) (lf 679987) (lf 679987))) (node (node (lf 5704425491) (lf 900814488306286599) (lf 5704425491) (lf 5704425491)) (node (lf 101717107859607) (lf 8265123224305089069100) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568218308758) (lf 1130493676758532122) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1941693) (lf 8191210134026410508308) (lf 1941693) (lf 1941693))) (node (node (lf 837756402512576650) (lf 116557293109332) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819341489) (lf 9150503897146556252218) (lf 12819341489) (lf 12819341489)) (node (lf 105785658228184424664121374) (lf 138000118644778) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309861) (lf 7231889378995314442276) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3211615) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 9372062965723380514840) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 8486529211176512684116) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 6493992579054663139336) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 918817896196046872) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 125359358771296) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998051014) (lf 1130494775330652172) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1728691) (lf 720652911562194956) (lf 1728691) (lf 1728691))) (node (node (lf 10256524826167014998022) (lf 837769590141796363) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16711622809) (lf 7379535399074901999670) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867118911640) (lf 1130496975696117792) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1148555359906676926) (lf 7305631311597431685142) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 2214846491) (lf 123154631311456) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 1144016568390074426) (lf 5033746499) (lf 5033746499)) (node (lf 17114587295) (lf 1130514569895690302) (lf 17114587295) (lf 17114587295)) (node (lf 3506477) (lf 828759099868315690) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1237127) (lf 3309929) (lf 1237127) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 116560447045686) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291179273090748661770) (lf 9150612001129799385178) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941709) (lf 855758702970912776) (lf 1941709) (lf 1941709))) (node (node (lf 2214731789) (lf 1143997877296545816) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 7822239236948668891180) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 738671711003901972) (lf 14295916739) (lf 14295916739)) (node (lf 17114783975) (lf 891789699013197836) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143619768329) (lf 954865384912748602) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224218816401005428890) (lf 9150503894947532996662) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245001371) (lf 101166076616740) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 720660608143589402) (lf 3260681) (lf 3260681))) (node (node (lf 14966579355) (lf 102264782405656) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 8265123239698251857992) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504023779) (lf 134703462809670) (lf 15504023779) (lf 15504023779)) (node (lf 3522871) (lf 104465953325118) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3293511) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 8412535036313332006936) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 954875278302806092) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 6493884492663606050824) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155211) (lf 3473785) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786243596) (lf 119860189937736) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939109294114947084) (lf 1103464381204840456) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15973843120) (lf 7010429357724455305228) (lf 15973843120) (lf 15973843120))) (node (node (lf 3422773267) (lf 15435874315) (lf 3422773267) (lf 3422773267)) (node (lf 30239992635415) (lf 8265060173910305767468) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728711) (lf 138001058545686) (lf 1728711) (lf 1728711)) (node (lf 2056379) (lf 7305631310497920057364) (lf 2056379) (lf 2056379))) (node (node (lf 12416458905) (lf 1008918476045942860) (lf 12416458905) (lf 12416458905)) (node (lf 12819292319) (lf 9371972910223507357750) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 134701315325990) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 855785095008075808) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 6778298373) (lf 8412670144302153367576) (lf 6778298373) (lf 6778298373)) (node (lf 15503794375) (lf 9371981929517390020684) (lf 15503794375) (lf 15503794375)) (node (lf 1108012517094375590) (lf 8191029983444245594120) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 139275) (lf 3539327) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 123159530176596) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 137997836746760) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 7231817308207136849932) (lf 2007267) (lf 2007267))) (node (node (lf 5704425477) (lf 954857688062918700) (lf 5704425477) (lf 5704425477)) (node (lf 100617327796375) (lf 9371927868729675431980) (lf 100617327796375) (lf 100617327796375)) (node (lf 1745049) (lf 138001058578458) (lf 1745049) (lf 1745049)) (node (lf 69826975227999) (lf 882786896194338836) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 8043618172539877081226) (lf 1117009263874179083) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685090993) (lf 954865382698156090) (lf 12685090993) (lf 12685090993)) (node (lf 123710025195679) (lf 1130514568956166192) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260711) (lf 101166076461092) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (node (lf 819750800901554310) (lf 112161729380396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12101532530700077006856) (lf 1035944469642133588) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 109412288176133265261412394) (lf 747672311913824264) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1302667) (lf 981868290710913048) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 139653010145376) (lf 16040452263) (lf 16040452263)) (node (lf 101553310987325458780586000) (lf 1130512367516958732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007253) (lf 8191093036038052151308) (lf 2007253) (lf 2007253))) (node (node (lf 10268893331) (lf 954863185889493046) (lf 10268893331) (lf 10268893331)) (node (lf 32439015923739) (lf 8264979114614571089974) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905947) (lf 1130512368859136032) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227907) (lf 7305793441184017317910) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 125353654567012) (lf 2080595991) (lf 2080595991)) (node (lf 6644392003) (lf 8265060189303468556360) (lf 6644392003) (lf 6644392003)) (node (lf 53332555735073) (lf 138001460822078) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244337) (lf 7453367404769078444074) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40133852274697) (lf 3457387) (lf 40133852274697) (lf 40133852274697)) (node (lf 783720904639398026) (lf 126456051843126) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120410416455883) (lf 1144034160576118874) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 7453376393276635529224) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473609) (lf 12214255627) (lf 3288473609) (lf 3288473609)) (node (lf 483379) (lf 9150404810258172526636) (lf 483379) (lf 483379)) (node (lf 14698569923) (lf 1130507970007253012) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 8191029990041315360788) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 1008908580441292858) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548461) (lf 8412670160794827784246) (lf 1548461) (lf 1548461)) (node (lf 9224371956933029609626) (lf 1130512369127571492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 828753601236353050) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627843104918) (lf 119856968712216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042086981) (lf 9150566955237920948296) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 1130525565817438282) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 108863999836230) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1138821) (lf 1138821)) (node (lf 11476967587) (lf 7379535382582227583000) (lf 11476967587) (lf 11476967587)) (node (lf 8412670170696942895236) (lf 8412697194487219961932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798918) (lf 5682263782215928414216) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 13422641224) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793800333) (lf 1130491476527284232) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 666609716033650700) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 16644104312) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 9371864818334892130348) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826967) (lf 1130514567211335702) (lf 1826967) (lf 1826967)) (node (lf 208915397443676) (lf 720657311219318804) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 3959676955) (lf 1117004865827602443) (lf 3959676955) (lf 3959676955)) (node (lf 105015911309471) (lf 7822320309438543102010) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008927827197329612) (lf 138001058709546) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3375389) (lf 891800692518862880) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3490133) (lf 872488965) (lf 872488965)) (node (lf 94569074278532) (lf 8412697165899917639704) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646665) (lf 8265123246295321624660) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 7305604282303086018568) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 385035) (lf 10201653272) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 136353669906516) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 1130534357481406472) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 8781343810401557757964) (lf 2023651) (lf 2023651))) (node (node (lf 83572884127876) (lf 1008900883859898412) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653869361651925158) (lf 1026915280154820652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2040009) (lf 1130514567479771162) (lf 2040009) (lf 2040009)) (node (lf 14093884496544902529118) (lf 891794097059708948) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812111373) (lf 1008926172627337306) (lf 1812111373) (lf 1812111373)) (node (lf 104466222612656) (lf 9150566947541339553850) (lf 104466222612656) (lf 104466222612656)) (node (lf 140202833862863) (lf 138001998348358) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195179) (lf 891802891542118436) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 125355869110316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 1144030862041235540) (lf 13490495625) (lf 13490495625)) (node (lf 7315742821) (lf 828759097586614280) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433735) (lf 1008889885857349643) (lf 1433735) (lf 1433735)) (node (lf 1369121227842879504) (lf 139653278580836) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396644407632368042000) (lf 134699570495500) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147447) (lf 828755799320117260) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615985488019) (lf 1008906381418037302) (lf 100615985488019) (lf 100615985488019)) (node (lf 105016045559979) (lf 8043681236124437119030) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357961242) (lf 134700912672800) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 82470352060438) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 1117019160754192486) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 9150503904843137646664) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212065) (lf 138001863278660) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391797) (lf 909820588586516522) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205143286557491204) (lf 3285391) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1417261) (lf 109963645616186) (lf 1417261) (lf 1417261)) (node (lf 981897982156300426) (lf 1117015860944126048) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13503516619794991923246) (lf 909801896888844296) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436219409) (lf 13422878792) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 8264979109117012951084) (lf 12282388643) (lf 12282388643)) (node (lf 1531274456545771588) (lf 1130525562193559572) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 206716307161192) (lf 7010456383720266088468) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 101715631349911) (lf 102263910383674) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823216705583) (lf 9371900852629469298742) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321755) (lf 1130525563267301412) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 7231889373497756303386) (lf 3244303) (lf 3244303))) (node (node (lf 53328528744465) (lf 10201415704) (lf 53328528744465) (lf 53328528744465)) (node (lf 112713432342723) (lf 1008916274808094792) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731139018789) (lf 16442523728) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244351) (lf 130854232637520) (lf 3244351) (lf 3244351)))))))
set_option maxRecDepth 524288 in
private def p37676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78c86e51bb8bd246e631e902ca1af07ac86b51b7813246d638a8717236146ce04c87150e2e010467b91b1823a06d28d7c2fb06fa0d6a8d6c2f706b522be45888af214d46ae17b835b0fe222c444786fea35334cc3278d3ea34f041c0be8082a34b40e464d51a3899a17428bfc4bd097245fa8d0c62d0a5d467e389871703e20cb41d550f7823a43da8cec21d047d433606880d7219946368c6919d198606e4664519d838206ec674519b85b64666390869aa32f01bc0f8832d02cd45f617b917ca2e345c468381cf1a15440606591010f7d1ef644e87bca32b040404151938e2a369c8368da48ea701a415c80cb0ef61d4c8c8c7d305c5447604d82d10e2e09e413f911ca31f22343da518d999633ac0df8d2ca317060c0415189837233ca8c3c88d0ed9461638a8cb520da32ca8b7c06922dd460e033814ea3031c5425d84bf22ff36448368d8ea25f019c897517d8612425c1ad517b91621fc28bcc71520da37aa8bbc0fb01ee327a8bac30922e7429437f517183a2075c69647d58f7e1f5416f516f808201e28b6c7170e261b2435e81e707660d0c1d5516b9b2218746f34777913e1dda8b4c31121b1459e38a8d311a7e18748368d3ca0631ac438f9031110d1d0e3b48742a2cb1da485351639bd614b46fe5161913e1efa899d1330f69457e034914ca2bb1dec44e8774a2b701640585125812e44928acc4bb097e379a3b0c81901961d843c2475f8f621ee43a9875f0ed6205c89551578efe032a3acc0cb0ef61dfc3a987590ed6204c895d12b00f9455606584290efe454e4468812a2a301a40358d8ea29f084413e514d842e093a8a5c61d22930f3c21751478c3a10a28a2c03504f9435e04c90d68017024c14180f10015450e8368deca28334f48368d3ea27f01e4002814ca27b1c8434b47d5913e1f5289dc04f010544e60dd8d4ea26b44d40655131a262032a89bc88d0f1544d63c59133911a1dfa898c78120ba0532897c0cb0efe1d643c5815285c30b843ecc75f0fb144b60eb81db1a4544ae004842880170ae438a82dd21aa1f4c005806700d61d4c6898d1d0f7a41b4136864f1a3d44a604880931a65449e44e8786a24b013405651238c9e156456450fd80ce43f2890c067008603d40b790d180f2032c868876aa23f0b54038832b04ad1e6e43f879a9aeb35d465184451aed44561889114a23b0ad403490d4a1d743ac3d8511b83ae053288cc2d50685445e3a98787029d445616e90690499444e44e87b0a22301b4041510f913e1e5a886c2af2217087c13e5109913a203a883c4b100d6076c882c0cb0efe1d644098426a207032c3cb9101913e1df2682cd050376025c67150ff8d921af403780710686431a87ec11521f7032c3bf90f98eb21e2c0a750f783da42da87ac057015943ce08d8166a1e31e3443f87b6a1df053403c90ed8f0e43ae44e876aa1d31c5c123c09b048d414604e9050a1cf1d7c3dc50e5a0da14ba871c04d010543864598873914a21ca867d0cf1c05437e3dc80cb0ebe1e0a86bc7170e2a435a123c2d104f109061208023048d437638b871521b702640d950d9842e093286bc11f036d435616e90d381961f4c868c89d0ef5433e38a80ff05ba1f4c3a9877b019612bc25890c89a0b06e40dd8d0519c6433602a80aca1971c5425e84b9219337cc8368dfaa18f1c5c38980dd01be0eaa862d0bf1b05430e38b87132183034406983aaa17f087412b408980da022285ed01f0df942ee01290b9807208fa3b4c8af0ed22286450871ea16f1c5c38a90b5813206da859c7210d25408636d9020a1631a0c3a547ef8df20d240ae82ff06811d9e3b387eea12f425c3f850af844e08a436847658eca2262849c58b212542b60ae8342a1571b7432086fca153069c0e250a78db64262852c891214722943ef50a185fe00ea84fd0530075427637187428fd322c43f4509b9072229442c50998e161d0a84bc8b10fb9415618587e18e3e41543f050958b2e1cca849c1fd0bb5222e44586b0a1231e8c41dc8951075423e38986e70e951e563b28794a11b20dc421c8b110851d8e3b187ed0645422e38b836b06da0c0c13b45f98bf21b42844c7a3210f22543f0508585e20ba407445f9806a00dc2fc5083845a0b4c13b508185a209d283fc2cf04ed41f62ce867308221282274c4e309d20fe400d8809113a1d4283dc5d920f3224c44a885aa0ef008401b841aa0eb0dac1b7809b043e0b4413b429f843e0a7c13a507387260daa838c52d0a4e04a2837c06d0212020a836c09d09860f84241506b85be41a63d8889d0fa50dbe38b836e8ffb22743fe50678e2641961bb8732a0c70354072820ea0c3053c82fc81520bb21fc3c6505b81b6038401d50598c0e415e38f886520ab225445350538442088c3685051898a120a827c6930d360b34826c4cd01d1412e2cd84a689b712bc26d5049820e07940be820ea08f041c036819301054116083806d032a117c04250438b3612aa820c7130e2e2f3a81fc06d0212021a81ec80f207722744165039996a156465c50378b061c3c2338661206b1574819c71f108640c645888a0a05f0b4c13c502d8dfe180c815c89110c7229443150298e3e1f3444288a8a04f166c39950258e1e160c2338562a04718b480b50218dfe1d0480fc88f203b22c4457501b824e06c280cc6df0e01405e11282cf04bd) (ReplayFast.packedGroup 6 0x3d406550bfa41e1c8434a862d1b4a36d46e682bd01ee0b8a6bac31101c603748629233217e039406b806500ea1c546bc906d090635dc1e483db1aea109a91cd20f246a35a2919d0c5241e0c4489581e303da073407280e301ba035c38a82570072120c6ac8dcf1b4e024c91950c5a41e0c44895819d0366078c0f681cd012a43143278da11a9e0b1491a9237a24235a291ac0e301ba42fa862c31101c603740329235246e18548a490c50c5a42fc6bb50c58622038c06e90c4a46f039407180dd0e26097c347821d1b0548d604a920f2256078c0f681cd01ca038c38992350d1e025490780650c2a45243168dcd1aae48cc6d252359bb2358c6d89233857a4482912c445085144ae86b81ef1a4648840f68d1919d634449078d13057a078c68580f5039a019404980cb0f06214c440877f111a204c3bd889d0ed606740d980e501c6037406b8715225634a43278d1f090600e48d8921f8c2a0962895c0e501c60194389868f0c5a185468e8d27089644aa8d9c5d509b946c639e8680a2ef120c01b81b499d733ac912514f81c6035c38b90d9049a453c6894ceb83c601d467591b101ea45dc6a851b1a43e078c86b81cd01ae1c5438b91b3058243bc8f7816f236148c607180d70e2e436412691e7a29e353a877c06521e2214c3dc824d002a001c8774ceba43e078c0f781cd01c6035c032871723660b0467591e71aba05bc87888530f724364126913fa29e36aa878c0650ee21e3c89f4ceba3660b0490f81e3039a038c03280f501da332c8db921719d6353c0b6811121b243c40a651e7a3660b0490f81cd01ca038c032871323ce21fc3c087b7049a094c008861501961a3c916c4c12195479e8d9921f21ae07b436486bd04920d1c38991e7245a48c453e5133a266094a918d21f21ae07b436486bd04920d1c0f181ef01ca038c39186c50e261cf42d28d630d1e358431b8d5b0bca114c21b8b60a3cf487c86b81ed0d921af412483470e2a29c28d9d21f03da078c0e680652366355407a816f23ce01e2917cd5920da355a916c78d039a48ae032816f02a148a606583890f02489e43f8800a3e7073406b80650e2a1c5c0b791f30299487e90f922583c607b439283c321ae07bc691922103da346416081e31a1603d40e6806501c64894065877b113a1dac8db8ce5008205c403c52258126023c6899223a42e3312910c715097212f468f906d1a39487e0f181ed00ca0c648d98d5501ea05bc03c876b113a1e1c8da51fba3f609f28dac1ed03c635540b781cd00ca46d467bccf70222053a8dac0d7236947066d983191a29442e3898717059647023e1c8530f8535ae38b8d6b1b3a026c885521d859a1a3a90dd21b1a8d482e10f920aa4370d546d8480d911a203290cc8051031485e04b8717053609e28aed15d0195485610f823ea077032c26e903b0ef5484e1668692a42303d48de8d4ca41f026c8f0520d8376478c669520b8e2e026c14c827aa3df05b48f7520985da0aaa88fc21d223d481e6a692058376333a901c1bb1989480608a814ca3ff0d5413551fd80e243e28fdc035036947e6049826aa3ef1a1485951d981321c5438b91d8a3eb0b1c13e51e18e2e47828d8d1b119d546868d0868ea3e7043c0da47f3914a1fca8f8d1370f5147be0b88d0aa3db46dc67551eb85da08fa8f4c8050ef1479e3b5889d0f0e05428f2c05b027d478e04b8105054643d28f0c225059e09f251dc131027228ea8efc2c904ad1bfe37f91dd8e3e224445288a2a3b7020c8ecc021036944ee06880dd2275475e392817902ea0f028eac12b06151d963b2883ea1f30b2485f48458db61bfa3f8d0f90f811fb645288448fbf19e434a41b38fda1f7c0d98d39076634da0d9c7ed0e2a247438b81b28fbf1fc40a587ed0e2e2a3438a871315d2247436486bd06f20df453c834106960ef457381b30fbd224e44a88928fbf1c5c54682f70e262ba436d87250e121c8469a8701112222943ef87f306120d74118828104c20a9c53150f78f06032a48dcd3921ae34623f8c7ed0e2e2a3417b87f121ee0c2c8ea817f1235475638b87ed123a1c5468381b383c606ca3f8d0f70e262ba438b8a8d0e121f7445887f1235e29e43f38807113647523f6c717151a1c4c57487250fda0de41be8a7907820d2c1a48ae70db60bdc48d91cf861646b63f3880711361c0248dc13113fd1fb638b891d0e2a246c3f691cf1a591fb63f6891b123a1c5438b90f7235a0cb468391cf83da06ca8d6c717151a1c4c574870914f20bec37183230fd622943f9835aa1ef345c67ad0d71a6d20e645288388fdb246c3f68cf513fe46b445988a50fe6473a67ac16b1a6e43dc67a51ad8e2a2b243898ae90a862b9c85385a50a7a2b4a3f6c717151a473c3f887ed11622b9c3ee834f13fe05ac8d5c2f70615246e38b8a8d0e4a1c2469c8d5521ae34648e883c112360d3c57391ad0fdb1c4c5748717151a1b1435e87090fe21fd43fd88b1112a201c44787ed116e475453c82fb0dc60c8412491ab0e82186433c863315c1246e48d89ff02de05ac6578cf7021244ea8eac34b15ce474e36d8700a3a31c941e151cf8e2e2a3438491aca39b120c6e751cb84fa36828e4c0690e2e4364126914f1a65471e1d88d36a38b0bdc18451c39b9e12ec6ec51bf81321c5c8df51c183da0eaa8dfc27b04f200d407190b6a37b)) (q (ReplayFast.packedGroup 6 0x32c1c283551a2609f401c84831a3e12bc690400b8d921af40a587870f52002c1bc834700ee0c64102811505820de40a58ceb039a019450881f70b561d4c109921099d31c5425d84bf245d16ae1bc8ceb03ee37141de8dba80ef1e1c3d4800b0632052c36486bd06f20d1c10282c100ca03dc6748077142216ac7034a118632284410245ab81220b0438b85ab1b560d5453445ab839a039407180d70e2a1c5c13e8279007209fc24190d5097637da03bc06505820c6407b8ce9040a024467581cd01c6035c2d580771ad61cf426092289ad71c5c867921b04fe09e2674c0e501c61c4c34786151aa2094a102c2c119d6038c06b820523921ee442987830ee233ac0e680651a82351407c84b308a6032c001807c8ea7038c03b83551ad60ef46cf920b1ae101de38a871700ee2d52005cceb0ea634e43c38d550f52052c36486bd068e038c91d8ce9222e36f46758d39012246840e680d101c6035c0328717077a470407b82b520d2376426090d504fe09e46d0800b0502335487a8d72a0d30ad407280e30e261a3c30a824f1aa341a4171475381c6052c3c3923b19d21ea48b68753056a0aec6a88d4f05da43a23a9cceb1a5a02440e680e501c6035c03287130e2e354c1d88d5101ee1d4c6b1868f0c2a0b8c3eb888d0f6a093c8a691e6a47f09f46a747539aa213043a9523b83d207d46aa5231887a10fc03e4889914a22243585117a34204540e68065222e48466b2824ca22f039407180d70e461c543908717056a0aec6d98da104fa485c01c8cd5090637442538dcf091229b26b2c7b910a61e3c0a94ce99ba645b46ae4a1186320b045084b5d842e0d545abc27f04d528460f485ab822a073403281530f1a21fc3db9230840b350c0f48d2c80ef045404881cd0e261c5c5ae85ab0b4a44bc5ab82050a72284403b8b4e8f531e1c6a681e91b2a4314071814b22da362c6758d310122073406b80650e2e1ea46c2827904fe0bb46c380f7056e43523d4c0e302961e1c6a6916d1b160af40f48d95218a1ea46c387f1877a36223d4cceb1a6202440e680d101ae019407b90d504fe0a0c1408ccf21ea35923c3c7f10f0e46641d88d888f0f05bc07a80650f0e1ea4446876d0f1601e40b781cd00ca00140a74787a22e07d40b780f5039a08046748787113a1f4c9068dbb0baa36e2906c2b505c533a60e6816f24221c940fc9117078e33ac032920d1a5e053c087811119d248d602d8191027d484638b911702de03d467580e301ae0194678876b0eda227444687870fae483469a82b505ba09fc14082791a6548360e691f3822a053a88bc16f01ea33ac0e68065076234dc08a91f31ae2445c67851f399d6483469b512ba38e34d2678c065008601e23f8c16f01ea33ac0e680650fe233c489591f31a7236cc9008787037622748bf8cd50ed601ec8f180431ae547ce0e687f119e205bc07a82c121dd47be17683c299e31fc4675816f01ea073407180651a62362c90091ef0f16333c0dc888d19e21ffc86691f31b0a0af48f6c35507091fc60fc8ceb02de03d40e680e300ca47b46988d8b012204548f78ccf037233c4866827f23e6361415e835523a2478c6b282150fe209aa8f9c27f00ca485c1508d871aca0adc02182dd00f2461c3eb51ef99d606ec69851ed99d60c6469c809101ea052c0e680d101ae01948bf8dd1239600f401f8043008a33546b98dcb015a02bc8f1827f093a47046e782b5095e43528e5cceb1a7204540b780f5039a019403d9117a22e1daa8d0c0e301ae1c5c1088217239545fe0fc814b19d607dc6e8844922ef146c6e6512b82de03d415a90eea1cb06ec6684d759b62482c6c14ceb81c6035c38a871703de33ac6ba917f1b2935d60f790d701ca038c389920f22ee43946ba84c1096612f4865868f0c5a37aa872c7150d7a1b1c049809521ca369a6bad20f03c607bc0f690d7039a01946ba8da11a9e03d48d0912b0195468690780e501c61af438986c7058a46846d8512ba256078c9078d4f02de47ca6bad12b03c6435c6ba91ef02de47b26bad2111aea44ac0f681cd01ca038c06e80d700ca1c5438b81b5006a00dc0878483029a1e3443f8781102a032c15e82bf04b2373c6ec86150c5a45246e651f39aea44ac0e6806523e61dfa908c1e3247147ce446878b02a145de9078d752256078c0f781ed039a01946e98d5d1b5603d404982bd22ee032c3bf888d0f1647ca8bbc1ef01ca035c38a8717236e45dc6fb4d75a25633ac0f181ef03da073407280e301ba035c0328715062235d46ca8dd31aba483c07a816f1b56024c15e92351afe010c89080790ed6227440791b71bee41b42418ded00720f241ed825f1bc21854222842aa36f03940718713096e12ec6f68e07236b18b43474d7599d6038c06b87150e2e35d48bfd17f23f636128bfcceb22fe431489581e31a9a05bc0f68d8b242207340328093057a032c3bd889d0ed6366403d84531b2545fe02091b719e1431638a917e9aeb039407180d70e2a1c4c38b8d750972130425e90cb0d1e18b48bb8de69aeb44ac6ba881510fe1e348da90c5008635d4407889d0ed6483c89581e300ca48ec6a780f502de01e291ec2c51b6148ee6ba8813111a1dfc0f181cd00ca024c15e80cb247303d4919c0f91ab543166ba8813111a1dfc18881e303da07340329235247235cc6a58093057a) (q (ReplayFast.packedGroup 6 0x41b46fb4d8782de48026b5d1591be612dc6fd45ab9ba607cc68c41898ef6032a03bc76d111a1f5c171400b831207940058d4d01ea33ac69880910b56073403280771b2a4314065877b113a20b46cc8d93037b175422984dc801716ac07280e30e2606f434786150312079403b8ceb00ca002c6a18d5d012203d46b580e50e26038c34787150d8a1af431b8dfd20da12bc6fb4d6b839a032c3bf888d0f6a038c06b871707f2453489f400b8b5603940718713037a1a3c30a818903ca33ac0e680d700ca1c5438b800b1a5a03d46b58d8304fa00e4108848307f2025469f4d83a25234cc6b8c21707f135ae38a84b9097a4502005c5ab01ca038c38981bd0d1e18540c481e5039a019438a8091001635ac91983f9097212f49174d6b81c6035c38b8211042e48fa005c091001616ac07280e30e2606f43478615039a035c03287150d8a1af438b80f50c6e10948368d6b04220054003821704fa464c25c855901961dec3be877f0f02227444f888d10fe1dac3cb87b510a201e40d4825306fa07f42d74d6b87f212cc68dc4b91be9284622484dc90130d545dc400b8b5603940718713037a1a3c30a818903ca07c403b800b039a019448d8d552342374c04880f507f21c5425c84bd1b9e41b46e645ab81c606240f281f1001616ac16082b50576246c6aa8da1142236ca2d5c0e3031207940f88ceb1a6235346c582bd056e36146c39217240906f60c481f1037a081610282c3058a362a102cd9b058237620dec5ab031207940f8807719d6073407180d700ca1c5c0de8d9b1a8e358c6ec8e0721960244065877b113a1dac3d682051b6209f413c8211043e09fc6c1804307f201f411c863f1c1508166758d470122073403290cb01961df444f87bf01a20d5410b826b04fe34120dec5ab031207c403b8ceb0e2a06f46ca8dd31a8608146d58355101212ec25f8d15a28637da404c2051b56085c6758d430122073407280d700ca1c54065877d0efe227c44687bf102609c43278df720da120c6f683c907b618749128de0840b33ac6a18091039a039407180dd01ae019438a871704fa00e4108821f090635fc6fb804309760fe406586150c3a1dec6f6889d040906f60c481e503e21c941e184c10b5633ac0e680e501ae019438a81bd036634c440491291a6646a4065864f20da120c3bf91671a7a0f241ed888d1a76204c912480999d6073407280e301ba035c032871704fa485c01c82111992023c01f80cb07f21dec30a861d113a34f4102c76b246106f626085ab031207940f881cd00ca0244065877f0f02223443f881310a206f410288091aaa1ea46ac4809898216ac0e680650122032c3bf888d102606f4102878110fe21440c481f101c6345439e88090ab2369c90b81bb19b134560718da11423485c0dd8cd4901307342d847a98e7a15642d8420581ca038c06b80650e2a1c5c231848300720f241ed827d1b4636141029192837b16ac0de42058c3a48920dec0d701ca1c540c481f103ca13040e680650122032c3be889f0f7e20743c0887f100206f424183c920da1dfc4468813040a35346ad8d570892451a102c18903ca035c38a80e503e213040e680650122032c3be889f0f7e20743c0887f100206f423f848520da1dec44e882d040a1cf41aa8386840b37446e685d50892135a0dec0910982073438a87090e261c5c10287a91b1646846e785590c9e2ef41368c7708e211cc1ab873703791ea638a87090e261c5c39e835517820e2c5e785590aae154c32686491b221e1e18d83132061081638a8717040a35523a9c64f177916ae0c481e5247108166ac83550c9e15645de418980ee002c67581cd01c601946838d111a4602442d592210312344c1028d2905861d4c1fc80f701da488c68a47538c32349a102c00b19d6341c03b8d2301ae039438a871701c60624689827d0072120c68f85591a2248842d58091039a019439187130d1e185410283f9058234648b68d0b1a4217942ea8ac287f3437c1274189801601dc69192211a2216ac6758d070122073407280e300ca1c4c15d81891a521a3c30a824f0f72214c3c180cb040b03e469041898016344415d80771a4648842d58ceb1a0e02440e680e300ca1c5438487130e2e062468f85590c9e31dc5de87370e7a0d5c68c916d1a1603d4065877d113e1efc40e826d08e211cc0dec66907aa0f5c0de9030831316ac6758d070122073407280d700ca1c54836847f090634742428037004a0f241ed861d1a3601142228429101e2044409889d113e223440487550efe0fe400d80cb09f6044c07a8ce51a16345c0c4814080ef002c0f98d110b5633ac683809103ea346416081e91a1603d40e680e501c6019438a871300ee093c30a87530d1e3454694861d1a3a41b468f84bb01961df444f87bf040a344c1aa864f04e11d4e39282db078516ae07180d70e2e084410b827d1a2501de032800b03e607d468c8ceb1a0e34440f48d0b01ea01dc16087b1113a1f4c2d582e3238116ae0f9800b03d2342c07a8ceb1a0e024468881f51a320b040e680650f72214c3c180cb0f6a22343ff87c101ca038c38a86c50d7a1c4c1028d13042e0d541c382710cfa34a434786371a4241b42578d1e840b33ac0f98d0703d2342c0719217240501de04882c1039a039407180d70e2a1c5c8a787b90f6a214c44687830ffe) (ReplayFast.packedGroup 6 0x19f48e351439be635ac865c4b522f11e1681d8d0501c60394005821b037a07d41c381f3062a4664675920f2252073406880650e2a032c3bd877d113a227c3b587970f7e20743c28b5720da410408a81a906aa35546e7917f02de11cc004807aa083346468f90cf08e52d5e6e6835516ad40ee68280e301ca002c10d81bd03ea0e1c0f9920f236e40ea682c0e301ca002c10d81bd03ea0e1c0f9920f21be36946e6835522cd06f60de90b28f0b358c6ec8d0506aa09fc0d4801504d51ce638a87131b42353c3268dab1b621cf42d781fd23ae290a0dec00b043646d4675920f2252073407280e300ca06f48e0883503e220141c3831d8f0a032a18ac21b19d6002c9079129039a039407180dd01ae019438a831d03ca079c0f491a9070e46248da80cb0efa1e0444f887f0f2e1efc40e88012286432c83691c923960d5438485850e7237dc2ab873d20820c541c547398b0a0d5438487130e2e193c2ad90cf04332f3c137827108de1ce410c51cb9a46156468f51c99c0e156486450cba41e46241aa87151be637b42ac873d1bce0e2c24183112195450e675800b241e44a407180e504360c740f38387039a01940f491b501961dec44e882d01ae1c5486f8df11bda37ac229855909b2450c6f34ce59a5212ec68f4387870e0af415f8dcd21be37621c3d20f1b42369486f8d26863b0e1c0f981a719ca03248b391c9063a358a8e4c00b241e086c8db80c9034a069c8cc8ceb225207340dc81bb238e12d425d91791a3e33ec66c91e3219a35e413f821504d61f04446878b2281471e86484af1c0546de8c984bb1b61459e10d919919d6002c907912901ca038c03290df1be2355c68e8da51bd6114c0b78b570f8222348db4ce5870e07cc0fa800b241e471c6728d0f9a4e459a672c38703ea07cc8e381a704364664675800b241e44a40e680d101ae019438a80cb0efa1dfc44f888d0f2e1efc40e878b20762d5c8368ce51ac648ec6ac90cf0c9e11bc1378485014609fc0598cca99cb06940d381f3233233ac005920f225207340dc81bb2282339466291e31a1d2d5e6ab81b9037633e466b91e3219a2d5c6bb503b99d6002c9079129039a46646a78d132076478c91b51c784364664675800b241e44a40e680e501c6437c6ab8d1d1b4a37340dd82bd19ae478c8908d76870f0e1c85991c1a332002c67581f70762086c07280e321be36fa8dbc76d01010e1e005821b070e46d607280e30e2a33fc9168ded236e36ca67fd0df1bda12cc6f543878016483c10d918903e246a415e835519d644a40e680650e2a032c3bd877d0f02227444f887f105a1efc40081bd070e37b47038d5d20da06e40dd8df719fe337432790cd04fe09ba1c3d1a9057a0d542ac90c90e7a0e1a864c715219106f610d800b01ca038c86f8ded1aae37c40de8deaa3531c546e68dd320da15646e75189a32615646d5516d8c9e373a10dc21b2165459e6d082bf1bb1456639e85b0a29f039406880d70e461c5439080ad0166009402c84830941451e39e838aa287121423f464da312353a18ac6490c9a0c520a7c16d029d343e6898cc51a1e43345abc21516ad4506032816f029d44fe12e831107094396005920f19d641860d991a91a8d11ce3278472a077002c9078d4f19d643946994d27857a48f23acc31104ad0dee25f84b11c05086e21291990016483c67580e501ae01d439186b50e2a1b143908717043612f425b84b11bfa36a46a08e011bea07d4225847f090637441ed835508c2182c6ef84ab174a17fc8f18d7c8437039438980e30d1e18540058ceb241e44a40e680d700ca1c5410d837b1b5e380415e84490196345c3bf84d9111a1214409847f08520f3c6fc437b8436039438980e30d1e1854675800b241e44a40e680d700ca112c68b8d270eb210b489481cd01ca035c38a87130e2e204c40a888d10fe1dfc3c680cb057a353c6998da903ca13646898485022a11fc0a98da707060dec2ac8bc08eb3019407281cd0016483c675912901c61c4c34786150436112c81d81e90eb236aa81dcd2700ca03940e6800b241e33ac89480e30e261a3c30a821b0896353c3acc2bd0eb1349e03280e5039a002c9078ceb2252038c389868f0c2a086c2258d272076204c40a888d10fe1dfc3c680cb057a34cc6d581f31a2605bc8f9503b80ca10b2693c06501ae03940e6800b241e33ac89480e30e261a3c30a821b0896345c8d98da9057a41a268bc715105e20d4446880510261e1421480cb07920f3c15e84831b4d16ae2ea903a84374664675821b238e34e210dc0e50e26038c3478615039a16ac6eb8e0103ce07c42248d610436349a2d5d1990b56345c6aa83bd1b79345e8cc83b103ce354a2d5c44b01ca1c4c071868f0c2a07340328d170b4207d42d5816f022a44fc8308428a27f00248e54d17a332345c6e991178762371268bc44b01ca1c4c071868f0c2a0734032911703e2345c10dc1150435445e07280d70e2a37442ea84dd105e2234409842907920f3c8e64d1783f2466467581f70762345a10dc06502de053c82f842c8433086c10c90f58cd240c286fc7132369433e15e8355002e00640d4846b04e1432e01c8256a18b109435e86c703ca07a4297506980ca1d62705c76108590c7625d831c99d30a0416e431d8e2a33a42608e0a862b0c7418a90309c1712fc0f48d149b67)))) (q (q (ReplayFast.packedGroup 6 0x1874216512d8e2a41b46f684491bf9445e07c8dfca20f0b1c90b50f58c3a10ba820c55308ca069281ecdd11bc30ec46e14dbb8c3a364a6b8c0f501ee03e46e88db9076a356a6a8c3b11b7d33668838482978b01946f98de5008a111403e47878902121426c4553807e02921eac3bd1b81086e6fa87230e261c5c2f28d590baa2f120d0d0b30e2a0f540d0809d20da131c23f84831bda12141e483db1bc20114222821b1bf90a168c387c08437024403280f90962086c15882d91ba607640de421b896203e4389868f0c2a136481e83d683430f546fb85550ab6069c04880650e1237f407c84af03420ac416682d705b20b4c6dd8d951ba636ac10b81d901961df43bf889f111a1efc3da90d504e2436414286510f0d06861ea8df71bfa12bc07c800b00ca1c4c38b821b034236ac2a980c503b244b40e78dd31aba0eac1da8311067236ec2ab8d948aa71c4c347861507aa37dc25780f90122002c03287170e6e374c1d5855304de37b486f8d95057635c2137c4af00ca0f3c13747378e261a3c30a84af01f2024403282bd01961df43bf889f111a1e5c3df88130f6a433c1eb8ded21be45346ca43d780ca09be224842883430f546fe80f90122002c03287170136478413c827d1b2a09fc01580e905de36ec15a81a121a9086e1ea8df71bfa036c06a84cb1bda0f3c224821b1ba60f5c6d5826f21ea44b22abcd5121b109be22483d51bee03e40d3809100ca09bc15991171b7509be257826e8aa70c446fb84af01f202440328813102a223443f877f0f1a032c15982bb1b7636541da83391aba361c8e543d78e2e37f407c809100ca09f4108821f1afe010c03e876b113a1d440d2c1a50035086e1ea84cb1bda112406a80db095e03e40d3809100ca076410d8dab057a09be065877b0efa227444f882d0f7e13642428467090e12241378de119ba09fc8ad421b80ca1c5c8f0827d1b2a087c160821b1afd0f561eb82d90562039c06c85590e2a0f548d48dcf1ba2120c1e4873687ab0f5c16b82cd0562039c06c85530aae15640ed81a70122019438a83d519b241b423f8483090a0f241ed90411b7237ac6ef80f7097a011422281bd837a032a820c1db0122019407c84b30e6e032c6ee877b089e36de44e882d09b1336603287091bea36dc6c880f90966085c06583f90ef61df43bf889d113e22343e987bf0f6a0b7c138824d0cc617b43c343d587ae0b4c06f855903b60f521ebc00b0e461c54390904107ae027466c43d7a082069c1eb855900161c8c38b8dcf1bea46641da90e50bca35642ea8976a1cb42141d890fea0830f5c2ac86bd0d8e132c26390e50a5d0f5e00587230e2a1c841eb809d098e336623f8483005a46d21ebc3d7057a450c2ac81db034e02440328713239637d407c84b301961dec3be877f113a227c446882d0f7e204c3da8cd90d1e18548bf8de721be364418c821704a933666fa84b301f2036c0708cd887af15640ed80910e2a41041eb809d098e00b4241514380de069c00587230e2a1c841eb82bd22860274263847f090646d607483db0956467e082869aa28715640ed809100ca1c4c6fa80f90966032c3bf888d10261ed48a1868f0c2a45fc6f390df229a36428bfc4b322db0194224842ca28702442ac8df501f2076c03284b301961dfc44688130efa227c3df877b113a20b403780db19b303542658de70892450c66c826aa2cf005c213514380ca084400c82170852487c6c84cd98e461c8413f8cd9015a02cc02c84a099b337d425987230e261c8438b84a719b2028c5d885a509ad0f5e2ac81db0122410486283d5a3260f5c1ea50418e2e37d46d384b30136478413e831504224102883c02d01d143d68cf8dc4a1cb373c16c919f1b81431638b809b05a609f401c8715098e120a820c0650e26379c6fa8d91099603e425982c120771a3c6ecc61507f10f5e25e85590122002c39187150e420c5404e84c708fe120c01c83c907b612ac1eb81030e6e03a46cec2d31b510c5603287171b4e37d404d91e105a603e418a4ceb8c6e1a3a1eac4bd0ab2024400587230e2a1c8438b83d5013a131c23f848300720f241ed84ab07ae1cdc6d482d304f91cde04880f90892441a1ebc71705620adc074827d020a36721eac0650e2e35646d38df501ea026c8f082d3062b09f42248d91043e0b046bc821b8196010c0dec77f230e01f2005cceb037a03e46a081bd01f2002c07280e30e2a1c5c10d81e703d20c548bc83d506ae0f5c39b8dd31bee381c1aa87528e6f0f5c1ea81bd01f20c548bc821b03ce1c5438987170e6e2ef45e08dd90e7a45b26ecc00b01c603940de80f9062a0d5c70147378436079c0de80f907ae0d546e843d7801606f407c920f1b510f5618a81bd01f245e46fa821b0ab206f407c81e91bf90d5e86f8dea862b431410dd239037b002c67580e501c61c5410d81bd1a7a41b486f90e4837b086c675800b241e44a40e680e501c6019418a81bd03ca079c0f48387236a032c3be8781113e21fc3cb87bf103a214481d90df0e2a40ec83687090e26450c6829041022a06a41aa83571ba6373c327847308e231dc00c83d507ae164439b90f504d934166948d051bb1450e6d091931b561ea46d8503b9a3a36946e68d05822a1e161aa81a8837b34140de81f5062a086c38a87130e2e40ec3c2914320da470c1aa8bc1177a) (ReplayFast.packedGroup 6 0x466281ed03d2331452e1e483cf22c637d289ec2d7229540f601f913d207945c60ce87130e2e073c8b88d55236b0ce41d5513da27a0b24005871503421c4c3b685d10ba6019422490b3229712c4389868f0c2a452a8bcc3b51ba136ee25f842500ca36ec1e483cf22c645ac6bb842ca2c71c548adc09d090536ee25f80651b7610ba8a5d12d085944f6212876d2273044c859512d901e227441684dca1eb112403283cf084d377e38b8da719d70bb413c476d83421d4626690b281bf13246f5403f834200fc07a80f900161c5438980df0ba217846ad44df80e20b2407440df8342131406f421999b6441c6d441138d8a1af43898cea81bf00fc07c80ed01ee06840d28df51b72336c8838da906aa193c38b8a8c807f086401f809d0e2a0684262848307b641b46ee8713001617442e9847f090a45e40228065089e01f43b6888d105e137a01fc0df0e2a0684389800b043213142e8803f0e4212c4089903b0d35044e04e8715098a120c1ed83c9006e00b415e8091001601946c98ddf042e0114222807d0ed622743a887b1003643640898115062233f4690816702f2370a06fc71503421c4c0058219098a17442e9809d09060f6c1e4847f090a41b401f82bd03b2024403280cb0ef61dfc44e888d105a204c06f8ddd22f2113c26b503b813a1c5424183db005a11fc39082c901d2041482140df80ca037c21384451bbd08660d08219236e40ec86550df85ae437a81dc1a1043246dc257851b1bd5284636286bd0e2644f210cc03f057a07640d0809100ca032c3be889f0f2e1efc40e8a1120760864865c51b1bcd40ee508803f057a02440ec806501961dec44e882d0fa60de40d08d29208242fc666903b1b6a379c2968d1ea17f1c54389800b0ba2174c16b868f1be242fa820c51b1be537c6164835721be13742298df0a0771c540d08713001634a42e885d3007e0af404881d900ca032c3be889f0f7e1dec44e882d06aa1684666821704e2119c6da84db206b458c6904db583b202448964d8d80ca1c4c81d4d29899213346f94a11807e0af404881d900ca032c3bf888d10261df444f881d0f7e1e5c1aa81a10b421c2450882191aee34a42134d77889237d2694c7bf012200641e882710b0a192481a421986aa0af40ec80910e121c4c38b855b0aaa433c327821894231c8434d803f057a02440ec806501961dec44e882d0342002c38a87131a520b246bb8dfb099a17446fa85d3142135de01f82bd0122076403280cb0efe2234409877d113e1efc3cb81a1219e037c1bd4d29884a068436286bd0e2634a46fd84cd19d70b346754d29807e0af404881d900ca032c3bf888d10261df444f87bf0f2e068486780df06f60b34701437b80ca1c4c0d2842f0c2a1a3c70141a5899a380a06fc06501bd00fe0ec81a1012200fc23181a51a5243141bd90cb219134a62319193096236a25e2d13919a1069638a84c5013a120c1ed83c9005a00e4836837900ca1c5c0d291e1218a09f410282c701961dec3bf889d111a1dac4098bc51a5235dc6c74d2980ca109c21784450c3a36320d2c7150e26002c26285d10ba6027424183db079211fc24284632326368c0d28445101e227441684d71b5100fe694803f096a12ec6fa403f9a520b140ec81a101220194065877f111a204c01f920f1b4e35e46cec51b1b4935e690783cf034b01946d480df8892109a01fcd29058a07640d08d6b007e06940d081d90122037c666c51b1b1d037e16280650196333406f851b1aef026c3bf888d0f6a1dec44e87d30ed60b1400580650e2e36d46bc827f04f600d4108821f049a35dc188831919e234740b481669af30b1416f4ccd81361c5c13c827f0a361dec44e87d3058a0b7c6da41a5858a02440ec806501961dfc44687b5102610940d28d9122d6093c00c842e834b024403280cb0efe223440983cf034a109c2248d92834b0f3c03280cb0efe223440990f4807f026c04880650196068438b82c72416441c13c827d04fe084401f851b1bce1df444f87550ef622743ba809100ca35dc66b8043208100fe048806501961df444f8755007e010c6668d91079e0692666c0650c3a0fe201fc77d113e1d5404880651af233341e7803f034935ae162809103b20194065877f111a204c6d38d851ad63694296915a9ad701948a54d29834236741bc86c90d7a1c5c6d88dfb013647846cd91b51ad611a429683471a520c640d38b5aa36b36c404d91e11b360de410281d901220194065877f111a204c8da8df30a5a44b469451b5879e46d42248e02a36b01942134d758efe22343da877b113a1dac6d8809b23c2366c1bc82050016019438b8d75058e084c678827d049a05a4015803506220c640b38d289b3b0764048800b0e2a1c4c26685d10ba646d490782d721be36948e18d9d1b5e203c225889d105a13746d450ef863243ba8e1d1b71bce47062578deaa36f12dc2588df4a36b450c8cc515ba25a344a6cec713099a019418a83cf085e109c30a84491b3a1a3a8a1c713099a1b1435e913d859a1a3c28d8636a25b045488bc319225d1e1e88b809103b20d5489e871520da44b47038ded097e0afc03280cb0ef622743bf888d1026450c038878110fe20043be889f0f7e20b41648dfd0f0e0f5c30a825904ba084418882710cf60e2a3c3c09d0e2a0f243c351439c0e37b425f80651b2a)) (q (ReplayFast.packedGroup 6 0x9e46d7467d876200fc0488811113e207423684891b3e441c66943158892002c38982cb0e2e0eac188806501961dec3bf889d111a20b440987b5062a0f5c00c8254862b0ed430d91b31ac1081618a8dd1062a00fc00587150d921af43898205095a1d4450888191bd641b4296834719ca380c8c08319171219f45c24819897e380a3a8c4ad0e2a135c9168e07097e12ec6d989ca89af12b438a811320da346c6fe420583b20c54048806509ae1d44508820501961dfc44688131c0636ec66684d7062a1d440ec809100ca284410280cb0efe22344098e031b7616846da90348ea300fc38a86c50d7a1c5c06d80e70992133426281a501be364c6fa863b0c3a31cc3278ceb1ad5135e0ec809100ca0c5426b8751040a032c3c0887f10a2380c6fe81d9007e45623a8c00b02260b3403991c91b2636a416082171b19135e0ec8315007e024403287150e261c5c06d80e709ae0814065877b113a1dac6fe8e030e7a2f041aa8da9241609f46be8023006a33c40b48131027e33f208ccbc1035211b432586510e76045e2c88119022e40c226bc1d9062a024403284c7099637d46c98deb079e0b04065877f111a204c21784718c36380218ac315103211c418a800b0e2a1c4c3a885d11422174c8bb8449225a135a667c89f103911c618a8471103312b425884b5095e28448644471862a11c450882050a3620625aec09b058e03a240cca110122076403280cb0efe223440984d71b1e36d428f8d1c8eeb027423f44d780ca112426b45af86aa25ca238c1d9062a024403284c9099a131410280cb0efe223440984711b1e43d46c844718122076403280cb0efa227c40e87bf0ef622743ba84c50992039c06d803f0e2e16bc2248d291bce2d74238846d0c9e002466745af8122076403280cb0efa227c40e87bf0ef622743b584cd0992131401f85af1bce2d7440c846c8b5f02440ec806501961dfc44688130efa227c3cb803f0b5e0d548b381a88b5f02440ec8065019635d430e9068862b024418a8cd7101216bc6e98d8b1b9a076c03990b300161c4c166868f239218546eb8da108a60aec8b548098e2a12cc2578d148b5f076466b8315007e024400580650e2a1c4c38b8ce1040a032c3c0887f10a2272c03988091b2a366c39e8bc1139a16bc1aa85d51b0a35341638bf9821603a2404c71520da02440ec806501961df444f881d007e1c4c38b880917f2338c1aa8bc119ba0764048803f0efa227c3cb85231a09338e3c0887f10a21df444f881d03b200fc0488ce31ae92fe621f80730122076403283c90032376421e48098e2a41b43be889f103a00fc04887130e2e37945fc83551782202466ec4731bb9202640483bd1b912fe638a906d00e61df444f881d007e024400587131aea337439e8bf91b32464c2368459090e368a6f2c77b113a1dac40c49cb8e2a1c4c38b8ded1be61cf45e089cb06aa36946ccc2c72391338601f800b0e2a1c4c38b8113059a1a3c039906d0c2a47246f28ce11b3236142298355086e2e82670c1d9007e024400580650e2a1c5c16080cb0efa227c40e916b08a637e46d7846d09120d546708973020a03a28b5c06501961dec44e876b00fa001c1fc4de583b2024403280091bca36546cc84531b0a45ac15e80caa3931c5c04d8279238f0bbc074516b801601943bd889d0ed620b403d84dd236605a42e98d4d207b042c1074de580320764048806505820fe266bc31519ae373426590b29bbb1cf46fb4ce38e461c54389872119ba1cf42d784d308da30948c99107094d33766fb8dab08da441c2448cdc99af0c54032803f19ae12b404881d9040a032c6718ddd0f0221fc4288de503b212b46da91590a46348a671c77d113e1efc3cb81d9012243246ba90cf19c537960ec84ad1b2a45646cd4ce38efa227c40e84ad01aa036c01f8091219211b42428487091237946718059015d377601f87150e2637b46f9873d1599335e0ec84ad01ce036c0488717098e132c6f38d8f0582032c3bd877d113a227c3ba87970f7e20745ae846d0012433c667cda5220e09e466b827f01492d7616080d501b6024424284870912377466b910700b236945ae80b090330194004807c862b024403284250962112418a8113040a333c6e981db1031333e21283150226081422484b1012201940ec881981961dfc446881309ad202639185e5007e1c5438b8e071ac635d42ea880889af1094213842d07920f3c8b1916b1bf50c5618a8dd31b16076c85984b1007e024403284c71b9e0f3c26b826f0c36375a26bc8111026227c446881d0efe11b406584890576133e66a91071b410c562588425012201940ec8315040a133c065877f111a204c3be889f0f2e1dec44e882d0ed6076406a80db089212c401f80910016019438a8427085a0f240048017090201ec0d4848502d20d5426b8d750ba607f430e820f1a990c5626381d901ce036c22484b10122019438b876d01960af416083151b0a0f3c8838279084e333c13f8819091247a42a94d71891230723b6c0650efa1dfc44f888d0f2e204c0d084268c9b076407380db01221c5c01a810f023609f40d483550c9906860ec803f0122005c1e781a906aa0c5201fc03f1ae200fc3b6903d03423546859872121be37346a8869a8343068485951b78e261b2435e871705960eac1d8851f068506860d0876d1422) (q (ReplayFast.packedGroup 6 0x155c26584c7095a038406d8219057a024c00580650e2a1c5c065877f111a1e2c235875508e2350486b81b71a42043c08e814f19f91d5601f800b00ca1c5438b8d3d21ae06dc68e8035021e047467c816d029a0c448ef4471807e002c03287150e2e1cdc69f90d7036e347c087811d029e33ea235c21901260af401f84cd0aae12b403280cb0efa227c3aa84cb098e036c23587871b2611c46fa446b812600fc0d9800b00ca1c5438b8d3d1b1e379c0db821708d6043c08e801b008233e23c3c03f099a155c26384ad01b6002c38a87170e6e34fc6c88785a1ae06dc68f810f222d086601f800b0432483c86e8d328ec344243b5421984320b3401f800b0e261d84089868f00e6109430a91c9232636a46c28daf012a12bc16084530a36155c8b5476184320b3401f80db098e133426587610ea21d4c2ab82c108e1086607680f9043111c604a84ad00ca032c3bf888d10261cdc23891488ea300fc00587150e2e34f43a88da48ec300fc00587150e2e34c43a88d848ea700fc00587150e2e34fc6d38751a28a06da39bc03f0366119c1ab455783ba078469190d71a850d5e04a844900ca08160658db70ef501d603280950ec209ba01fc07501ee03e46dc803f00ea03d43a8403f80ea03e407680f7007e1c5438b8db91ba208640d2c3551509068616c83ab0622067e032855681bf0d5418c8b5480eb46640058205059201d425680df034a037c25684b7097a1c543898dfd1bea40ec2e840df895a1c5438984b1096a12bc40490c90ba2437c81d8de680eb0814164800b00ea037c0ec917922e1037e03a82050592483c00587130e2e067c06f83b507560c4419c81a1034b0d5c85941a1812201946d481a5057e032c3bf888d0f1601946ad8d871a41037e0cf8075040a0b24907803f01be0d5c6e88bf91b520dec70140df81be06846d481a51ba21d4c1bdc7150e261c5c1aa873d1781069670181a1899637aa0cfc0751bc201d410282c9241e00fc048800b00ca1c54389819f034a343c065877d0efe227c446881d102637440d087850e6e174481d8c731aee0f3c66b837a834302440328205241e0b2403a819f034a343c0d080ca834b0194389868f1b5218546e8914b1c020af42259154833f01d4102920f012201940cf84d71a1e032c6e8877d113e207403a84d7040a483c01f8091199a1cdc26281a519ae37d226bc4cd1bf9067e03a8205241e00fc032819f1a1e37440488065019601d40d0c03f0e2a1c4c38b89cb06aa2f0439e8e02833f024438a87090e261c5c2638df51ba236a41e782bd06aa032c5de8bc10efa192c328873b113e1e5c40e8819035101d610282c900e200fc00587150e2e135c03a81d922e2042c074819f12e501d626b820500ea0de40d08d50870f17544df41a180ea081426b81a121660ec42418dc4834301d4212820500161c4c164871707560ce435e86c70b4214ba03ac4d7040a0b24048806500ea0e1c065877b113a1f4c41681a10f0e42ca5fcd20f007e002c38a87130e2e1d4c2e89041207636741aa8bbd0c9e432a3a9c7150e2e37b46d58e0720da0d543a98df68f0f437c85f8dec8343024403284d7040a0b2403a838701961dec44e882d2166135c10282c9241e01c401f800b0e2a1c5c86f8df11b9a36942ea83551aae25cc5fc407589ae068403a90b28f0b1dfc44688130efa227c40e8797040a483c01f80910016019438a87130e6e174481d842718e6005c3c24737807e02447038dab0f0e335c6fb40758892109410282c9241e120c03a8dd28907112400580650e2a1c4c2e885d3227901d601f80750e2a1c5c6d5873706aa120c6fb41a1834242ca1bfc3550baa353a0d0c44909ae0814164920f00e200fc048800b00ca1c8c38a872103420dfc6aa810b01d2025c04e8cd5094e373c669c48913290dfe2d082670b55068610282c909ae1c4c3478615241e01c401f80910016019438a871719a6042c074809d12e627340d0837f0195334e2d08449084a00fc048806500ea1c8c38a87170bca334c18a8d4f01960d540d0848392e62e8423f848307fe1182669c7150baa46cc4df8d1689af135c1d88cd32166132c6df4cd399a642ca66bc3cf08e5334e36384d7040a002c38982c90e2e0eac19c86bd084a133429744d789ae42ca666d20f1b561314639c77f111a204c9078d791b4d272e3c0887f10a200fc8ac8d7489af0814907803f0122019438a87090e261c5c26684c709961db426b8dcd1b4a37b46f38355057a2ef45e080cb0c96194439d877d113e1e5c3df881d0352433c40cc11708d91db60ec81db1ba5135e04880650eda032c26b8819057a36f240cc205241e135c6cf42678e4607e42ea85e504cd1db626b84c708921db46de44d78996133410282c900e21af4363868504ba0cbc29743159aaa0af46a742678e2a1c4c38b8bb918d6319c133837f1b4106863bf888d10261df444f879704de0f5c0d08dce840b002c36486bd0e261c5c10282cb07560ec41a18315095a206485981130a5a135a40cc4b1236e202218ac315040a002c01f8715121643923a8c3b1076a354a18ad0b3040a0ec418a8dc28cfb44cc0654315840a0ed4266867d09960ec418a8dbe8cfb076c0e78d5c862b08141d88d89099a08141d88dc5040a131c06d82cb0762024418a82bb0ea237041e7867d04dd1d4638b861b05da) (ReplayFast.packedGroup 6 0x1bc0be864c8233002c38a8717234a16bc657411780ea01bc00586c90d7a045c64d817d077a0cfc0ff8166822f133403a83d5022e0ef46e24117899645442568075029e06848948559022e227c3be8811109e032c08c85ad0ba641220ffc021234d04662ac84cb22a212b40058cb719660f3c1c085ac822f156426584ad00de207408c817d022e37446e683cf08da12242388cd4822f12b42668116823320743df87970ab2002c38a87090e261c5c6528caf042e0d54867811904e101d6166806f0342002c391872103fe06cc69f8c9b1a8234b408480fd00ea044c074852d012e0d5c2f28d43094e119c2ea899683ff07fc291811283ff053c0d09129095a1334265807504d611ac0ff8d5d01fa135a235cdf501fa35620ffc355070e454439185e50e2a1c5c2ac81171772227c4088185144207fc6ab8d5b079e0e0626a842684d7374407e8d54822f20743df87970ab21c5438487130e2e0d548678bc1070209ac13881a908da1cec3318651022d0e1e0058c9f01fa32da0a7c06f034244a40058ca71b4e361403483871b6212ec39c817d029e136c065414f9b4e36c425d8d8500d21dfc3c0888d10fe204c428846b029e36aa235cda71b6212ec2358d3289b7136c6d447399b4e0e1c6d884bb1b0a01a469981a12252353c39c87508ea705dc04147399b6212ec6c280690efe22344098739029f14b46d283cf029e10ba39cc78110fe21446d884bb1b56156439c4751819603f46d4446b8f5236821c3c00b194e04240378713059a0e1c0be846b02261a3c074801f0c9b10dc042446b9b4e36a42578d8500d2002c65381a122521334265846b0196136e0798cd108e301348ca446b9b4e36941e78d331b561564257800b194e44a43be889f103a11b424384891b4633440299194870f36a4166800b194e04246998da700de068439187151a9e03f403a914301d217946d58559070d06860d082bd0576362a0d0c4db1b4101d62659151099a12b489480cb0ef61df43bf8781113a227c446887f105a1e5c3da8801034201d21c0c015042e06a46c885591b29068626680d500de002c39283c103420c441c0846b19350e0606a806f00160e04657846b8306020c01081668703061c06a806f0016059c010864d010646920d0c7250782132c8a884cd095a0354037800b070247b464d8d311a82350c0d08d3c8703132c8a884cd095a0354037800b195e362c6e88dd31b9a06860c1800b042e095430d8d61236632f421f808a80eb1e0443f8851095a369c6998da91b56353c2ac803f8baa16b2005c47100ea1e14238846b08e21d443a980b9018a01d401f800b00ca1c4c38b8d311a6a068404d90e905a209f413f83ab042244520d0c03f0ea602e4062807500161c4c38b8381034234ca3acc4cd02251d4e00590dd001601d43ac84710ea611ae3a8803f1a6234d415a846b21651d4e00590dd00ea1d4c3c2c00b0eb31c4c38b82d507560cac01f8d368ea71e1c3a94755a2160ec41a1475380161d4c86e8075007e34c415a912a8ea711c43a8803f1a6a34fc6988753095e35023a9c03f1a7e025403a800b00ca1c4c38b80cb223a1dfc1c08d33111a0b643da916907551d4603a803f00161b2435e87130e2e0b2c1d583b119ea0d0a241c0650906032a39bc4ad096e437c6e6448380ca1dfc446878b0eb20532235c71520da00fc0058065098e43148b1803707b642dc69d8d351a7a34c46998045088a03dc03e876b113a1ec4235914c80eb01d48cc447f879e4412238c00b21b90e0601f90608433024c897407580ea42ca0a7cdb10c3a361203ac03f00160e0401f800b08e201d410c803f06ae053c03a800b022601cc84243578e461c543908099012e027466484a719a634fa0a7c0710016421203ac03f0d7a1b1c26684cb06ae01d40a78d4086af00fc2668557099612b407080db0f0e0b3400580650e2a1c5c3a88d3d01260af486b81b701963474087811d0efe33e4446816d0f1605343aa83191b1d01d601f84cd0996131c35e86c700ea34fc0a7d0d70a5d01d623f920f007e13342ab84ad01c2036c3c382cd0016019438a871706ae435c0db8035021e047412c861504de01d440a82bd10fe344c679878d029d0d5e23f920f007e13342ab84ad01aa036c3c38d33057a0d5c2428487091234ec664805905da02c223fc03f099a155c26384ad01b61e1c166800b0e2a1c5c23f8d910ea634fc16080930f0911fe01f84cd0aae12b406d82cd00161c5438b847f036e00d413e8483057a136e1608d8489070f3c04a84490f0e0194882447f807e13342ab84ad0f0e34c4160807508d7186c6a24219807e002c10c8381a1ba34e210cc03f001611c43c3846b007e002c23f821921be437469e42198e260b343c3846b0d1e185410c82bd04c200fc0d980650e461c543908717022641b42418099012e34c469f84a7095e119c4b589a10702360a241c7150f0e11ac089906d00e611fc38982cd0d1e185410c82bd012600fc0058065142203a42ab88090216032c3bd889d105a120c6c88df908a645aa241c787007e06cc23384db09b2114c70285d51ac111fe38982cd0f0e11ac347861504320af4049803f00ca1c5421284b10892044c241855701961cdc3bd877f113a2234416881322fe13646a18df7090a026423f4787807e002c07c8471a1ba3502235c03f099a))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc66d435782124492133c4b72381086e38b88fa83ff0af408481d900e2032c3be877f0f02227c446887f0f2e1efc4098801219e47b418891df004600c404384df087e10a45ab41a582120dfc90780711a9e36a48e18daf1b4a03f4223806b079e10a4407889d105a136424484d719a104660058ca7070e32dc6598cbd057a12bc03583cf088e455208bc075241e44a43b681171b9e374c2ac90b31ba612e46aa920f06fe37441358dcd04ce175403580cb0f0221fc42885ac822f01d490781171bee369c1aa81a5023237ea0d2c00b196a042403886bd0d8e0dfc29781850436020a08bc075034a0d5c3b6920f22521c941e08469022e07fc6ae80fd095e109208bcdfd022e36a2212c7230bca349c38b847103fe381c6d583550c9e08544bd8315a20209c20ffc7230bca1c543898559022e36c40ff8d4e834b01d49078425241e0c542aa837f099e1c941e084db03490c5615e83151b5636a42ac82668aab0b2425684b719fd136e084807109b6356c07784d719b5136e084807101fa03cc66584d78332438a267c7230bca1c5c0358da51bda37ac6ab83550baa25d21bfc4cb21bd06963b6920f22521c5438b837f1bfa36a42ac81a486ff032c3c0887f10021dfc44688130efa227c3df87970e46179490787150e2e133c2ac8a8506fe2b0a267c2c9241e01c46d58e0506aa433c89f86150c5a37b4223842888e31c5438b8d691afe352c1aa855909ad11a6038805120de0d2487c44258016329c1aa84da87ab026c817438180da0144043437b8ab61554818417781361c943908717221a09e20a7c781019501d603a919881bf014482340758e2e01d406b80e3039a053c69c8d3f1a62025403482c101be41846a3920b220e09e425d8d2f199209fc0238177014a03cc6a041778912350206fcd31058201a469f8095039a039407180d70e261c5c3478d410c2a12bc06f910704fa3324108837a81bf34fc6a084af01c60394389868f0c2a044c698800b193607340bb80f301be33220bbc2c100d2360a0a7d0b302ee373c0058caf029e01d406880e301ba035c39186b50d8a1c8438b8dd11bae0e04130920b220e09f42678d730c1a129c0118489010e2aac22d85ff1b950e060d0817700ea038c07287130d1e18546e88d8b1b9e002c657814f0702335406fc04d01a2037406b87230e42037a1c0c4af234201a404881cd06f703cc1fc4357801632fc8d28cb9193e0dec6539107037632420bbc1772165045e2ac837b022d07fe39e85d518d505de0a78075039a039407180d70e261a3c30a81771b22148c68f8ddf063204541608069042e07fa0bbc07501c6035c38b8ceb0d921af40bb834700ea053c04880d101ba035c00587230e4206841ab81e9070210941aa83d5194a013406fc0df015d0f560f480e301ca1c4c34780d101ba002c1ea83191932013421b808687ab085c03480e301ca1c4c3478615039a1c8c38a87210e2e0f545ad8b5504aa128423487b900b2214c3c180cb070e116c81f442583d236a46a78d851a2612bc07e8db487031c8c39084a7178a0d541ea83810632481a1c0d2031a150d5e36486bd02ee0d1c0a7842500ea07dc1ab82ed229d0d5e391872108e2129c1ab835507aa0c643f843578e2a36a46c28cd12312122418c8b6882ef01d407180d101ba035c38b81e506ae441c13e80230702020c0bb918c8703002c64881bb193d0d5e03a81f303ca053c212838106ae155c1aa84db01a203740ad90e28aaf1c8c2f287150e261c5c6d48d4f231236ac2ea8b8118d60df45dc435783e61c8c0f280e50e26038c347842501a2037439084a706ae0d5426d815b086e022a26dc7230bca002c38a8717234a32e465b8c9f09af17545dc43d58e2a1c5c5ad8b5508ce2d421c0c16500e90d5e39185e50e2a36a46a78cd1231236ac2ea8d70829f01d4072913880eb42cc38b807501360b1c13e800b0d7a1b1c1ab80d5099a132c0a783811935053e03a83570996133406a871701360b1c13e800b0d7a1b1c0a78caf07030f5429743578e2e026c163827d005647220a7c09106ae01d404d82c70e2e09e413f827d220e482c8a88113238603541c083d5029d11c63908723094e1c543898717239634846628489175630941be8b688703002c1c08cb487ab00d401586c90d7a0f5419f818502cd0f56015802323150e060058ca5196e328c64882c1008e122407980a5a2ba029203ac07521660d5e1c08d3903ba155c1ab8d06870307640eb876d1a320d5e29687588437013c026918c83ff359412a407580ea42ca06fc4a108b6021a03ac6c90d7a01d41a3800b0e461c8416680df036634e469f8c9b1a62341c6a0806d02120c640a784cb01d2025c0ff835681bf01d410d814f00e61094265851b059a1b2435e83470e461c5439080df021203a404b84a70702373c8d48dd119a633521c0c7150e2e0d544a8897312fe25ac8e584670632364206fc6c90d7a0d1c00587150e2e329464c8caf234a037a10dc2cd0d921af41a3800b0e461c543908ca71b42369c6c28d1300da042418c814f099603a404b896312b607fe253846712a5053e35e86c70eb214ba08bce070e46179408b8e0280eb01d485941198e7a086a08bc7150e2e0d541bd8bb90baa358a03ac14f00de002c38982cd00ea042c08b81130d1e03a4296801f03fe046464d41ff8216) (ReplayFast.packedGroup 6 0xd6a3a0c70b0e8104660378118822f05fc08b4809912a222a3c9c8950f25201e44a88648efb22943be4805914a208a3e4c8a50f911e8645287a08eaf22343ab4189913a06223fdc8070ff51f9e40387e68fa3201c3e847a7900e1e9a401c85f10b9200642f884a8fe3217c41f47d590be20a23d2c85f0f491f3644288768f7f221443647b9910a209a3dac88510351ec644288668d6322c435847af916221c2335c8050cd51eae40288828f53201442a4797900a20d23c6c85311011e2e429886e8f0f214c3d7478590fe21423c1c87f0f551e0644f880a8e3f22b438f477f91561c7a3bec8a30e3d1dee454871e8ebb229c38f46b1910e1ac2335c87d0cd5006e3ae801a8eb71d6c00d47578eae006a3b6c35503b20af41c24759822a019c88d475582020134888475380e2477a3a8c71321611d3e04d90828e9b026c83f474b8136420214fc09b053d11ee04e847a816b025c05a40b1812e02c2306c6d50c191d26038902284af01c412b447d813a11f2240c09d0901097e038825e84b701c412d425980e2096212ec07104b909f604d827c84eb026c13a4277813609da13cc09b04f109ee04d827a8e771c4c3a747398e261d2a1b5c71706d51cde38987488e131c4c3a645758e2a15d22bbc7150aed15e638a85788ae71c542b9443d80e610f20b3c06f02cd02160368084811701b404540af812e02ba056c097015902ce04b80b28c171b5430546138daa184a307c6d50c1d184636a86108a271b5c289408780da021a383c6d30e0d0dc638b837086db1c5c1b643698e2e0da235ac099203506c604c81b0835f02640d741b5813206d22bdc7150af501d6231807481df026c077465180164612326c051207d16be02990448ab701c480b4557801632e22aac00b196d136e0058cb489af002c65944cf801632c2238c00b195111ae0058ca688d3002c652443180163252212c00b19350ffe0058cae87d7002c65e438780de07940bf816682eb0794037817521e50dfe44287cc86af0adc17142dd81ee45ba135c377054d05f603781e502fa059a133c267037606e474e42679d9a06fc78c422f81f60b7210dc1e90bc2083a0dbc7d504d90686878815590a6200a041c2c100d207648f6808321b1044e39883be81bf0b040ec835521b20e2c041c7b5111a1ffa03ac0470d921af403a90d70ea901d6023807507620294041804d218e430c04390b3009a011c16587130e2e0eac07280d721861c8c390811308b60bb406f408380ea011c1da83b105961c4c38b83ab014a46340c7913a80eb011c36486bd00ea43fc1a180f10212055404d80ef00460574041415581e2011c35e86c900ea0d0c0aa83b5021206820aac109008e1af4364834321fe449402381f10596042404b80e9009a1b2436286c705464654043822f02aa00ec057843107fe0faa0d0d0ff034106964028820834304648c6419380a241ba08cc04f0ea503c605280758762011e03a91bd0e4a011c1e140cb822205ac0a6404780ea46f40238075019636f40058caf23b2064a065c7250782011c0388075033a032c0d991df004600d485b80d10232011c9078075001632d465380f10c9e32fa065c0cb00ea4764023819380e2042408cc199010503ce01b84208197011c03a800b196a03c465f800b241e329c25d82bd21ae32640338c9f03a602541c380cb0f0221fc40082bd0016327c0e9831107121cf465c81ef21b903c60058c9f03a60254164920f00e2026438a87130e2e0dfc08c86150d1e09640728035036d03be38b91f4808f01d48de8046814b002c656404780ea011c6e780990e2a1c5c077800b195e47640368109010602546aa819d1236074486b80a50342374413584af01961dfc446878b1b7a05a40e8800b195e063467b40ef858e47ea06fc4a10161011e03a90d70d921af41a387250782011c0cc810900da026438a871723b5029603380691a21011e0ce81b321ae026400587150e261c5c6528cb5193e326403482c1012a074c18c80df197e12ec3278ca7237e482c88382c704fa09fc6518c91006a03bc02380a5216e119c0f78b890e7a32e206fc09500d2002c38b82cd196e0e1c25780cb0efe22343da80df04aa084410b827d194d037e166800b0e26185434784cb197a186c659407580ea483c0798d3f20c20dfc69e806b096e06948e88d351a7234dc0058c9b020e483c69982bd225201c40c980df010634bc010803d009a014c1408117199234ec68380f10916077405241a581e634fc03a920f20c20dfc69e83cf096e0b5c69c8d33057a002c64d91291a823514223821b034a34b210dc06b0e26074c07e80cb0ef61dfc44e888d105a204c21486150d1e13348d98d42822f01c40f2832f02cd03ce8cc807501e6045c0d2c3bd02160b2403886c90d7a0694011801f23be09641a091f703ff079407441a5821601c40ca8082822f002c1de8cac81e71c941e190b3022e01d4164807100161c4c266837f0d1e18540798caf1b9e1cdc6e8826b1b9a375c084806b079e111c214880f113a20b426c8487034a372a079c07505921c4c08b84cd0d1e18541bf920f225207640798da71bea11ac6f38df9057a01ac25884471c150696029845f010d03ce03a837f04ce483c89487130592045c266868f0c2a076408c872507820bb40d28355043607fc1ab84251ab603cc665442581fa)) (q (ReplayFast.packedGroup 6 0x370c78981bf1d8d37166e28f669bbb069c3fac09701323d9475981c11df91d9e19187010ece226a3b1c1a706b61d8c3fa4dd9805e007c0a34dd78cc6258a6e9c2f720a93746017801f0dae051a6e7c5a50abd25de04e809912e713c42bc47658eca14024a8c951005e035c0b3809d0132150c4c186df0a32147c29e85370af625dc4b789730b16138c3808891107204e42804dcd838206e475e4dcb89c6347e68f875c9b93351c27f4dc59dfe070475a4dc3837206ec74b4dc19f0e3ba40df8f289b7f3ba40dd8f969b7b0b3c11282589b7743b40a64db9859236ba6dbcab9154a0fcc54a428fa1461df4147830e9b6b198c13288a122f60d626d9c22b045a1b426d8c093056643da6d7c21d04b136ae30e842c9b5311f48ad8da78b2e34526d2c095097206226d1c2c103c2455a6d0c1ed06ca06ba6cfc6e10e8136760f380e89b37042c6ccc1e901d109d61638299043e09d244ac107112936560288084915f22bc4474d93a0561bf26c8c5eb0c09363e24484871d3136368ee9018996b32d42134d8b89961cda6c4c1031d3d361e25884490ec31d8421643e58a360f9439b8623087906de32781b69b0b200c3bf4d8381360b440744d7f822204547444d7d80ce43ea142c28523f135e610b91f89aef017c01d4d758bea1bdc36842eb85d60ddc33b80ab055535ce25f8617085135c607380d504b2008c0434d55898635526b5cef70a363bd26b4c1d1226a05426b2c3650e95358e32a837904c20da26b0c5310a72106a6aec1050161356e1c682fd06d135661be9019203e42626abc5e90c05052608e81ae8287052401081429aab0f8421e4d538f4e072243ac80710e93546336869a884719b43994419883200942114d4f87b6106a6a6c2f50fce0c226a5c70b1a8f1fc43bf4d458b4a15fc2ed4d438cbe33ca6a0c4ed0a2534fe20885128caf198c45087af0cad34f60ae8d3b8df214ba69cc6f9068134de3bd87cd0cb10f76365860d0c16017c1ee841a9a6b1ebc3e34d3388221842698c6f902ba0d02697c37906d534b63d2877e9a5317cc01d4d278e5e1a4a691c5a50ac13486048809519b6211e27188471a3f20ec2804d1d90b2216c41c8d1b9126140435087009a3317cc2f8803a9a2f13b42b94d1589e215d2173c2e7238d344e1ba873299b7160466d4d118d1603a2687c1390391342e3e882949a0f1f343bd4d058e3e1a743804cff91420bdc8bd835c99fb1bc41c98cfb8b8a1c2267cc2ed0d2d33de17b835c99eb0b4c10f827699e702540498cdc99d7224c43a4ce5a3ba1c02671c84719c3224c3804cdd8bd6196266dc4e30ac5335e034881722a6439c8ab8011049d335604a84bb0311334e04b810301d13346010823e999b1cbc39884a09997165c2bc4cc980b202ba1c5c355071533163ba915b07b6410a65fc3cf089632f621487618ec201f2413c067104e417c0a94cb98daa090a65bc04501ee114403e4cb58ec201ea0bec11f02f932ce01481b09963170c657c4f10ae532b60f5811f035d15b62b686b49953185c33f4ca78de21ce2652c1dd06320532651c4f10b2616cc2b94c9f83c606ba64dc1af21b6049c2b94c998d221cca314c6230c521b423b6c3190ed932561f283e30da11e1e90c8426862b024c15e83550629006e3c3801a992343ac1274c7387761cca5fcc6890e6d2f163f0830c97830edc3994b898de216ec384485d80b621725b4c1c11d750636084804f03192d5e2bf875c83ff01bc0ff4b558aa206a25a8c39101d125ee0fa897a9443017c20d4a11849e006421449cb856a186433f497b85b241324bac2f706b121c6438807892d7117c044475ba0ba1d6a48dd17b114121c6438876a91f70f6420d48b1848a00e420e48ad8e5e1a6a455d1f1230522a615a861920d6093a0c6c18d2221229e3ec82e2914b167439948a3a30e01f244fc4cb113b0f6421e489580a24442446c61b11170f2c21448878de21cda442c2d90553132c07442a585521cbc1524883a31e20ba440d05d230521fe82b860490fb00d41224877a24e1d62438d12710390b861708770836f024c1408215036d0f7e1ef83dd0da121be03c90ed0eb121b637885bb0e6d219e893918290cb1f543bf485f8f6e41740a9485d823605e409f485582de1d62429c6f9068d0d1689b8152867b0cf4361834490a304540a9448380e2120a427c4c1236106de15981b687f301a41fc467d80d219f23a1c70b0e8513a627384e8833f0ad40cf475f80d61d7a425c1d12241037e03480de907f024c8ff4835896646ca239c09508e520b6260915890530b046da482789724522411c70b22c9208638b907481970744065481d83a245021ebc4b107ad154e047855290371c448be48198e2246ba409c70b2041203e385909c90171c5c839400b801640e203ec06500f901e6032807880ff019403f407b80ca01ea040c0650101196e386865a8caf1c3432b46598e1a196232ac70d0ca9194e38686528ac31c3c2b0455d8e1e1572126c069049909b6049826c835302440d4442b80d610aa214c06b085111be04a846e884f01ac213442f80d610ba216c06b08590946034825084ab01a412a424f80d2093a129c06904a5054e033815282a3019c0a8414d80ce0532236c09508d909c604982708e7f1c2c39f43598e220d622b1c70f0ac5157e387855e86bb1c441ae435b8e22) (q (ReplayFast.packedGroup 6 0x7c49e85350a86083c0a08dfc825f00c412b41138646036406b80cd12ee379c2a187310756083c1e040cb9b0a176a046c32302ea0274479828f0226257c24489df12ae163c6eb88bb0e22025c046809b0132069c38f88a10f4e210c66d88c912a6028c2328eaf1d4e07240e38263026e04bc3ad80ca9193166c700448982f6256c0d3809b0132258c7bd411382ea0c8c479828f0dbe044c0bd8489137e166446486691c023772464c17b0b321d8c7008eb48ec71c44672448981b2025c04d8031013216140d382fb0e223dec7598f4b05161c7c3fd835b0632095c7bb411391e60a3c191811309121d8c4d388c90b2238044c948c984ca198c17d8db512360df40d389bb1ba2268a3b1c2650cc60bec04b802f003e026c2c7891b0ec63b7c0dd81bf1f263c9c10581408ec70bec33182650b1e246c0d38db506fa274c6f389be89130a3c4e789b311e60c8c089809d012e02642c78e01133a19a40518eb31bd637442bb89e51be6275a089c32311e60a3c3b185930b36122417d82650cc615f43888db50e3e246c1bc87d102263ac2244c8f3051e0c8c3b1859b0b2626746f584888ec715f43b18597137e069c4e782fb0cc6380a3b1c323132e028c04b809b01323b7c3b18eb2852719a46ee428f86460a3c149895702f6256c0d385371191258e13289629193174c06b80cd01323b1c4644293851e0a4c47949d78b42208a149c58b0e22275c3338d8c8227044c05182db0525275e36f858b0e22339404e80970cba19a43318ddd13ae26cc2ce841109510a3e47983230b163ba43f884fb0e22025c017801f0272051c28086a10e023a5414788909dd31c4444c877f2032375a770cf111dfa06ec74a4edb8b263742244c09d012e02647598f8909123e2a763c20f03fa3d92455c8ab04010c8e1918ec69d9b04d48e74ec793d223ca700c66f1c013b0e44887009d7b19844a34ebba10e0c2a75ac5910b0a2652156c097003e026c018824305593aa63018e058f621f8a4f4c377012e026c17689e89bb30bd4098830a9b870bd41854323864623f2673c70d12fd0c8e0ba8097013602641918dc319ce34ac6ec817b0b3a242c48281a701463aba673c3b319ce069c485819701ae03342ca85931bb2083c6954dfb86fa204a6dfc9130c7a24626a9cd530e3d1d8e132857d0e22258c6f586df0b2e26743348ce4864705d46fd87630645339e06c803104ae026c04c8f491eea3df418c88f88ec70ee41d980d90062095c47c8dc30ec5331e3f091c48ec709fc00f8031047e025c04d8dbf1c0a1b543998673120a028c76d8ea906323b82191c17504fe37ec00f8031047e0c8c3b18dc3198e19b47028ce69d63069c4ca4eab9122428c8e247638ec6370e132891c8ec70c8c06c803104ae09fc04e8097013602647578f491eea3e0c0bc8f71051a3de41d88cc71efa19bc7c283190912254a191c097013602641db83231b861d8c04b8099050e0a047584dc3875a069c7558dc31a550c8e1d683b704fe007c018823f0646069c6738eab1b870d546e14eab9bb2381e0bd890a9c0b08d44894e0384ca246a700c09d012e129a6fec9c51bef09946954dd1813a02642da85769a57026c6fb8d2b037606fc7874d2b9bee025c04d8e9103723b0a673c09701363b440dd8f90998f027404c87330d7237442bc890b012e02640d38cc719ce07046954dfb81b2035c04e87130756011a6f8c097013602640d380a306463ac41408eae9a37161c3bf875d0fe2346a6eec6631339370623386529b7f3eb47a983191f4d05ee04e80990b2a05ea4efcca312b52356098813911a9272627185008cb3119c32c49678a02254618588418fce21023b1ceaf051a3de2191c097013602647558f7105063dca0bdc4ed0af105e600f8031047d05d606c80d712a205ec1918175075600bc6f386f102ce150c4b389c905f616140d3835b0ff220040bc86a10dca157c4ef85a10d061cda0bcc951064605ec06b802f02ce150c4b382fb01b205d41d58de70ec627220bac02f01ae059c0bc8097013237047c381751b7d05e60bf81791b850c8e1bc817b12a200bc06b81670a3e150c29287090645246e388891b06b937161bb8097003e026c0189067197332e415649e98ce20aaa495c66304ca0d7432a87cd0fed0c8e4b3837d13d105ee6e2895101ae00bc0bd832306f215f40b38ddd05ee37ec6f8892b06fa25346fe809b01323dec0bf8df69be3027404c81a71be124ae388892b1bae1c7c3fd835d1bfb09946f94dfb8de20de46fcc51f0e1137de04b809b01323abc7b181c11df537d63e686549b8b37140bd4df392c60df44f24df19be213c428f857a9be327341be895a997f12dc65f4ded8bde1b426efc01f0062090a683cd070ca93716398872d012e026c904432381ae03644a8817b1b8a0eac6ef83229bd7069c4e2432385ee379c2be814b0e221df438f87eb0ff60d6c0d3832312b5379e04e80991bcb13c42e2857a9bc31c443be4ddf82f625446ef814b05f61d9a6efc7310e5a025c04d8dd7241224aa6e2c02f01ae059c6e28ddd8e6205e40ba83c09b8b00bc6e183871b83025c04c8dc086471b7c1914db58e2236d26e1c0970132370c6e2476382961d8a0bdc951005e035c0b3817b030e377c0c08ddc9bbf149428f897712a2052c4ad82fb0ece0de41be870913991d9e36f87669b87) (ReplayFast.packedGroup 6 0x18e435f86349d9707447434e819e56112c7964e419c8211442228ff89c833fc42258ff49c6f11147f94d6b805200740a3402b80e601b471b802b1cca114c7fc47778eee3dac0df8eca8eef07040dc8eb88aaf449c0a6402b9c82113c71b843f116a01cc037802b02d2155c4738f4d1eae05bc7cd44238daa108a2abc02b02d2390471b80dd019e01bc3bb820f0aad1dde0b8816f1ad5155e039806f1e9e05b478b402b9c8238dc26984d50aae22fc229807300e201bc00e802b1f963d7479f819702223e8440e878920ba1ddc3b78cf105ba3f047f6823f04fe0a8c2a98eee9a7f13ac2ce8d3e9cdb1bd47bc45d78db61cfa2abce41089e114c71b84d109a613542ab88b5032223ac4668e6d0e06224444c88391006175c2c585da8baf22e4095807300e201bc03185d70a0a234436b859d0a223d5c7e38e57200239de1d687329caf0c641608d689c8338dc03680731cf6395c26884d51c8205a40c881971c4e3914036807300de38cc0e8811100e239446be82c1056a39ac1d88e609cdf06e471f4e5780da01cc04a80911cee38fc2b78cb29c8301cc71b806d01ba033c720820f1c89390621f88b500e638dc036854f00de38cc2698e7d089a39c47a68e2702d623ac46686430822238271bc4410892111c26884d309aa10fc45a80e101ba01c40368e371cd23c4472b8e751ec23cbc2a781691d0217443498cb30e8e39044148e6e9e5f22d471b806d088e112429b84411cea10fc7b08f111e9a38bc08880711cae038406e869311ce3bcc0e8816b1e5e3a0416085d10e8e39ba7b0c02d003a19bc336841c9d03111c224806d116a10fc2208e751e9a38bc7888e3701ba033c7408ef3032e083a7a6c1910a22153a740c1d10aa204440dc91831c821e242b78ccf1e9a3a027adc0e1005a3cc27aac029003a04fa7a6c3cf08d93d1e0eb90fc996703746594f3d80c60c6416088bd1ad1155e07080dd00da1c4c38a85d10aad38ee4488e1fa1460c22708ce0f1c4238340dd8e1e9c1f383c70881bf1c75383e0e081b91c1d181e11a86670c0d3cc6337847c9e5f35f429b88b89e4b39547324f1d80e601b473284471cd132f600c800719793c46039806f00da38e42238e329de701cc0368e4b088e391245ac113069e22d445f4e858cda182a736c8dd09a619bc4664e2580e63894224844f1e653896039806d1c4e110471247438afe1d0a72ac449089e3fc245ac53f1169392633a906691eb1bb41a58706916b05a445a806d0052007447f811311ea11242238535028a3cc448348f591ea01b403981690052007429a8145120e04d471348f582d201cc038806f08a63f2c47a8f5c9c6f01cc0368e37202a114c73d4e378892111c7424e319c0a0c224b0c16b1c612316462816f02e23bca462cf1102da3d3245ac8b50a7e2584462485f90be0952716c029003a05124b0c5350a3a05a47cb8fa711fd231629a88c491cf0374067820e918b1bac383853f116a1bac039806f0a5e1b2c0388637118a05a4014801d028a239c72a816d02de3c72473c06f00da38dc7168e48918b23140b4807300da00a400e83b3069605147368e7b1d0a239c4b04e6d80e639540b68f2f1e8e3cf418c89618c36258272ac07300de3d847ad844b11fd38b60b58e2c91cf01bc0368e37063239b2462c16900e201bc0368029003a39547aa816d028a3c9245ac54302263eb447788dd0e0a0d2c46286e311ce22d439f48e780e601c433c863911ca19ec47348b5916a200c2c585d89f5b150c373853f11fe3e5c29a8fa69ebf112c7af4fa7917e01cc014801d120e051409a8f3b1e8b112c7a24f9791fe01cc038806d005a007473c8e831ca6110c30d8e730a6a24547bc841e9e6304d471748f5869623d445f8029003a05bc0b683190a6a051478f83b31e613e4e7bc88e09f230e4c7c5c373078537ce0988df29f1321048d54f8785fa0d1a7c1c6e70e0d3df61fc8f7b803210ba7bcc07300e23dde2f7863699731cac65c4f758ede20542248427001201ea7b9c2b507f11d7e3af824e9ee309f413b82fd1ecf0dd41b54f6384263d4e161824e9147228c4174f4b809a0404042496b80a625aa7a4d05b08793ca6265843c853b089414e874c9e4f0b548da4f1981aa034c3a3868e9e270f6c23d4f0f8de61ce277fd0af04ad3bf62ac81a89df70784162914690a3075c4284ef780ce077c87b4ef5820602b2279c4f307d21b42774c1dd02a532c62cb847719613b7e08080869d8f105c02d86109d6308342f24ea7898e0fa423e4e038ef61f3432948498f9a21226adc3731ab537f62318652946f04c409c8a369be704e44684deb9122218c3004ddd8e2e0dcc39946ef8d061bbc39b4dd78dba1bf26e8c4eb1a9f1be4368499d8cca2672648c04f011127962f5860093bf1a84351896693af1bcc1cc8708934713c42b98d550a5d26761f986430c01258e0f38d8292bf17bc30548698faa21a24adc60d0c16017c6a7455d8afe16942ae44018802103c01d40f3804203ca4a9c059016924f62f7891b886e18da45dc9e901191fd637487068eb71d743a8d08706111226648807c811b023447e44658d061a4a089c6eb0e0d0236089853b01190a3e1bc82638dde1d420bac3790e71044e089808d811a248a09bc28d1dbd044e29a832301ae0334017801f0226150c10781410fea069c06b80cd005e)))) (q (q (ReplayFast.packedGroup 6 0x10fc0b581d10f7a174c45c854f11d63dac44b91830f6a41743b783171a7e23843218457008203d403c43178f7a0f4c0b5819711723dac44c8803112e1ed447585d3087e153c28481d100560fb4031807300e201bc46685890bb2168425e8f2b0a5e38b437c86f111ca23bc320870b08ae0c5c7e648b9832e14d4455cdf307a51ef61e9816b032e237429d83d302d6065c46e843f03a20fb40888063005a00744758531083e23448c187910f5222e44558701097a16b4448858109c61ef245cc6d90dba3de447248ab887e065c1e9816b11d614c4468802d003a107c79c88b903a200ac1f6811100c601cc03887011122225c44788390f6a407445588ef21321cfc33c84bf058a18d46be88e501ea185c22b48ab80e601bc37885bb1ef214bc4d184e111ae160427f429b8e7e407c380402b832e0f4c016801d053605ac01588dd1ac2065c1e988ab082237ca455c3d3053605ac0cb843f00562374016801d0a62107a438c2131ee50a6e0318449032e21c4031843f04363ce44558fc71ec237a414d48ab88923bca438c8e71de5065e03183d3043621c445e8e19032e05a40888ef303a203f401588aa9b0b36142ee4e19832e05a4088807100da39fc7298e47096e0f3c0e891830f224864217861b1d0522f645e843f005a007470c85370835386645e88710436065c1e9806d093a386470d81c11c8d386e1e988710436065c0e08ef29c3321c4031806d1c36111c70e4ddb8d721acc297429f86be0a7a6bcc23f0c2132ce2cb81b0917b3904438c06307a6086c0cb8169117a03d4020811110e122f6224844b1f491ef641c84fe85bb162c2ee421b80da086c78e8e668437018c22584491ff9018e10d807300c63fe42298ff680c70f4c10d8063077a0b740b683b305ba01cc03887bd1f96404c7f69007056a03e480b47bd80e601c42298fc91fd6401415a80f7202d0b76039806f1eb2114c7ae429b87721cca142c285089e11448094285a012114c80640638436018c0398fa108a63e7a015c5d30055018e10d83d302e203d406e80cf00e601c40378029003a07040dc80631f923d647768f8d03a202b40d7827f06a60b748f1829b1f7e3f6c678821305760a1216ec02901ba06bc1a9806f00e63d640388fc91fd632cc16e90ef0ed640143de8da11af23f6a031c21b00e601bc2298f5d0436114c03980711f960f4c10d8453117a070403980631ddd08be2cb84a680c7037401481b1045e086c1e980cf003a02bc056806323c60a6c229844f00e6386471f849d1bb63f047ee80951c6538fe229844f00e6403270cc073096612bc6ed849d0ade402a6edc0732021018e0e8802901ba06bc229817101ea01cc6598ddb1c32018c25790109bb7033c00e80af015a19dc06e80290362165c039806d09ae12746ed87329c33024c04a8fd906ca43bc8014cb380e600a415a82c105763fa46d08fd080c707440b880f50082018c86848bd837201cc7c7422f84360f4c03987311c32179445e81b9045e114c6598f8e9c670aec425422f80e63bb41178f8c996716cc6594e199c660f4c70c807303723e32719c073045e22f47768e198056243245ec1c107a508be06e80cf0052007480080ac843701b403983d31cca086c72281c1045e3862015c5d5005508be036807300de38cc0e8811102d6460c3c787d9019e0074056827f117a08bc72d48bd80da01cc0378e3303a204440b591830f1245840388e5101ba00a415d821723f20d4c0d78e6e845f033c00e80ad04fe01c4039806d1ca20a6c73082b5045d086e039806d00de38cc088819700e201cc0368e5100de38cc06e80cf0052086c73d83bd0766077c7308e6b1cf20ad407f8319096620a48978e3f117a3cec0d74f39805a00742cc90149ce71b2c2894e258cc633926b5c54f0b3a13ac28943d39ad60f4c039806d1c4a3e1c7324e2587a635ac7a78e249c8301cc0368e411ce239e42268e7c9c8338ac73a84411d0538b603980710dea18da715c4471ce538960368e251c5535ae71684511ad60f4c0398e4100e63d3c79f4f338dea14ba716c07307a635ac7f88f4f1e6535ae1e980731c820f4c222844b1ad6064479c4d6b87a611142258f551e710c5e03180f502de22e44758f3d062e23ba1e9cd6b005200747d38e2d07a63d140368e2a9c5b0f4c0368449088e38ba1e9c07307a638b46b54f2b80e601bc36586bf0a5d3a063f3830e9ad701cc0368d6b0a223a047114d6b80da3cac6b58e6708963ff26b5cf2b00da11246b58e229e5701cc6b58f2aa06b1b0c29750318dfa40be852830aa05703dc15a9023831235f43b5800500f10c5e18b88129bd3038401691630766011a6edcde9089e376a810c21707f1406e15d915ea02f077487748af915e211280ac59b083540061ba81ae9fe745cc6e14fc7805a007436b86d5083d136e03a84da939316044e44fada35a46aa716c511032238b27d3c511032205027c3ce690886398a79dc6f91f0d3c0e351830a9c4f22448518dc287a701b47138f3b08a63cfa18fcf031e2e06ec74d43178c3a0b0c8ab9153085e005c1e983d1225e0c7c18b8f9b8dfa1ac44474f97902a454c82e9157001e460a739c4431ce53e4e2f5865f0c053dae475870121561c0c36c88e50c863e4a7abc5ef0c193d3e0c88f548c0317a43004f4d858243ba797c445201d18e6851830e8c6b) (q (ReplayFast.packedGroup 6 0x415c3014e3b85ea38ea800c70d0bd6197c7014ff18bde3fb637a86d09a271c5c6894fdd8e263f727f5d1ab06160bd45ac4ad98c822b627f4cf6b0e013f8685287029fbf07f46c248f1813a00ec09f88f09fbb1bc43684fdb86ee3c727ecc3790641038617a830c805b00b40704cdd8cbe33727ebc19d19b50386070915a9fa30fa48ad4f9b8e1a17b436e8f9a9ba71c446e94fc1898e0b4c7e04fcd87d20f6c3054fcb845a087c3064fc9a2b63f1e26386929f8309f401c915a99c71b6c671855c9f7f102c4af4fb186823e9e0f5811f03613e963808fa19122428c41c8e6c9f2b323c63a870b1f093c0e3be875d1122421c78186fc9f1f131c279915a9f1b17bc7bf4847908e15727c3cd470a053e16819855c9f03095c31a4f7f8dd218c27bcc3e7006e1b4c38b86eb0a5e13cc17e81669eeb17b469b4f6b8c7222422aec4e30ab93d863788bf89ebf13d43684f5d8dce2fe27acc6350c620ce4365852e9eab13d40b18d3a9ea71b2c0b181289e9f13d40944f458b4a22ba79fc6790d25215e42188569e7b00941214f3b8e123ce635987329e570bb434d4f27898e1a5a78ec6d30e653c4683c870299ef33dc84b91c49dfb087c3084e279c4e4062779c2f5027240bc80c4eef882a08f43084eed8e3e34dc3f386ad06153b7e0f180e89ad3019c6b44d378e1a34da76ac70b0efa22444224ceb99d6375a768c45f03353afe09c8ebd8a0a21041874eb9844a0b3c13e4ead81a6034413e8035035d39fe37387089cf70b1c34d4e6b8e1a197c7354e6f84fa0b4c34b4e6d8a021abc1854cff8e2233fa735c5eb1a6d354e09c8d529cc31c2c72ec6db19c9396e8ee87029ca70b4c34c43e58a420f926acc6e31ab10c560ec83149b53131c6d4421b8c7a086a65cc7271971391607c8f749c5703fc1714da380d2368a6c3c0f91b0d209e0ef882687170af41c54ca9897e32a20cfc0f7033d32f63668cbc9ac3197c6b04dd1889638aa6d5c1db1df9364636b8dd09a4712fc6d54d218afe348a685c66f0d3520fe15e883e906b03f441a435781f60d5a416c1e1105933ce32f8d9099cf07c479345538b023482076c0ed0aa5202e1b9880a931f1c5438b81b5006e436c072915b03da011a14fc2d1053d254e3348ebc92831c44673404d809a3b7a2b6c1ef0ad924d6338866f126a035405949358ce219bc23e8025016904063e388a3016102de05b8101011e0254338866d1cb6090476a48f187b6144a080c101016e023c04986710cda09044788ed09147008c01287cf84ee039c23e41018ce21d343e78935090a228c07382d308fa0f8408048a38e9a24d42428277007211f426384c302031c3432e8095012618d46798916818318743af40b78182263c4a081030202034c3388935090a02dc00180950126254c05a802304ee3f847eb8e5d1fbe3e5422788a31069263e49a84851282035423e80250ce202d24a0c935090a19c405949318aea1b3c1b747cf926a197404a808f0126394c33689d5046a0a543e787d509320fdc1f989b10a66263a3e5c091012633da3e3c0d301aa09dc01c847c818324d4396865d0122025404780930b420304729866d13aa08d414a87cb0f8e1f3c84388430faa158424c89c307da0fdc4d884ed1c89030632e808f01261c3406089411cc208c438f8d0b1261398604980951f62396e336867111e1250606086711282034c13b8023043e19b404a808f1cb623c476a4e5b926a121405a49418ce2030433689410482023c04a8ed50cda23c271ec4cd05a603a24a0c935090a02ca478c911046a23c2060c9350ce21c34242872f0cba02dc00980030182024404a808f0126131423e8775007200941ed83e907c215bc4a08eaf1efe3e0405881011f0a38f4220807d0ed644242148cf38bda34da4a0c091011e1d3413d827701a60b4416980b106d63afc75c8ead0d86187431d8916927342241854931926a197404a808f0ce219b44a08cf310f21f5424c83f707e624e429989309ca719c44a24e518d860da2723c23505293916289812b061d390610e825693371dec3dc8496926b19b449a866f133124d633786710cba023c0498935046a266c14a8d3519e538fe17e833e9c6b0e647874e3385920972716c0350042090a65ec36b06e20dd43a74251997a094270ec6cd0c6d386e07b875e9c3343b403d475f997a1d7a6f5c4cd03ea1d1c2e84de98b8a34526b0c3f71b2126b62c28a3491df112414248eb86de0a6441048e787ee0fd454948e584260b0412648e189da15d246ec1ef0291235e2c290a891a317dc01d48cd8db642f439f48bd87560dcc1b7474d844a1d3245cc04b089a17fc1fd48b5823e465a455c025027d1ef637a863087a70b2412c431780b202b210dc6dd0bd237ac37e40638cca40b2020c61d1ea5007600e804100de01b47888e348083018c00e806f08923d7a00ec06300821114224844b003a403a0cbc59d0a25010600e8e408057160427184fe803b00ac21f819700c60f4c0368041043605b400e853111ce391a00ec02d003a107c736807100da0c5c3de861b1ca51ef609a89ac862f01b4741421b862e14d410d83170e0a010401583ed032e01cc03788d10a76237445a85870b4214bc27084ff107221642ee445787621a6a18bc1971156065c020802b0a6223747b5889910060b72020c02b07da065c1e981110256) (ReplayFast.packedGroup 6 0x2c4c59585910efa39ac80089a50fd6098433c8f7f0c6a24dc366824915de0da417a86e31fb126d63868c551826314c2c8875d1142421c3d79029189e1ba438389b5069e2ddc51b8dc2964f140c080870d0cde19b432e8463164e2cfc11a8eed202b1644051877b20020dfc8594eed964e306c36d8a2d846a17ac816864317a640e4823854d0e0228b444881310c712cfe3388a58964f315460986db0b2240e2281c1010cde19b4338872d0e4e19742318b3f06c62c9c82d8c39190e140c5a44ebd8cde3d6c338872f013a1cec72884c70d161f1c07443638e2e1b9c73f8f5d0e6e11f475383e70aea0d8c3684b6f85ea2dba59fc10108c62c9c337866d0ce21cb432e8b3e8a07163c2814b3f8b1e2cfc09c8b1b046a30bc7408c3a985f04e42c790809637163c58d4b3f8b1e30bc6448b3f01461c2c80a4d7592a21412694c78b102d2c9e080865d0272163c386907e936b0bf46ad838d0dda0d2c3a6833e935f16343868d608ae31bdc38b809d20f2356c2b888a31b6635d401d49a988fa0f9c36849378cde402c33886350e9a356a1a6c23107da3af2080ceed0202165c826834c90571ab432948258c26183420a8d28869b0d34080859708ee3cac41585e5013a24dc4d48235104a26bc862482588c6198c2f5882510c21ebc79f8652935317944d490c4926f179449b90c4905704042cb8657105526965929017164d20ae79581010b2e0d345608477013a20ac2c589a5218d20ae52c8abd0b2e11dc04e84631056314c4da8e6b20020dcc1308679218520ae385882a9bdb484c34d4d6fa43a1a6a1a6c1010b2e41341a647938f2605ca69ac6f91bd933be11a8bc59c7640625cdc7011122218c8518cf309fa0c3a415c6db1c4920962f5865f19e60fb425586930d36027c33c82db0ca634d414b434d82023cac41581390b1e165c82d834d19de209411a86670cae323c5e28b9a869b04e42c7859719de209411a8667069a3a0464748258e2e20945a44cef8e2e2094643434d84820c3c3f3871f1ade33bc1a681428fc3199c3f050cb8e9a38fa864c14319d943161b98ddd1d621aec103908501d21a5c1c790c490573cac080858f08c6416c7ba870d0272163c2cb882b0cc641fa863cddd0d7215d40d590851a1543161698368a18724c40d590850d2d42fe373873682033bb40804b7d8b221c34800875d0cf2421c39b86e716fa429459550bd846a1b948dc50b796321c346098c4f16ee16443728ce4a13b1b9431e86fe90d312644348604a103028c84e450387ee028c281505b82723cee2c78fa49ddb0dcc79d41018202115e2c7859115490406795905b1e5642040808b29182e028c62f8c51046a19a4385871f0fa23bb414b41019e56416c84081011e56115a05ac0570169115e23190bd16321c3485b877b0f9a40a47ba83730e2e314c6278f1d0dd215a4383845706d942f658c903b216f1c3458c871f0fa2306c5968c55014608d480090b3852e42c633c90a985b61a62852c23521330bd41844d6187ee19843bf875d1cd61f544038499050e3582840cf2b20b63cac080908108c6426284ec23507ee1f9424c830d0f721aa43bd5099a0e604e458d909701464264385871f0efe354c3f387d5033a370c24c83f717260bf41b787311a29426609c8c89046a0fdc3f2830ea12f41cc6178c3b046a3a063858d4b9d021c7a58dd07302722c6c59f8b4b07ee352a840cf2b20b642025a2cb4d20522d1261ac70d163a30f461a866321071dec3e69028a1033cac840482b8e2e2d04412c3731e39140e09c8499104a20ac41d87a70a06343c270819d0ae9420609c870d163241fe3bf87f10e3e1f9c7365015a02a354a83ac235061d2c6632f8b18a0b735e47e3847c9af300e40128d78a09b1b546ee50298bda19ec3294f759e7e40023e7c0a309310406795846304c21f3c82681011eea1c742c890411626304c66e823510f61f4477682909eeb163c08046578da63772080c1011e561f3c82682611eea1d34130900b08c6195a7bacb2918be305c6289073046a40a232bc70d1cd6304c5928f750cae313c33c86349a9b353438f4eed85b61a6a080cf2b0f9e4134451810104c2051c8068eed20e604e41b9871708c6416c83a8f1d0ad241e483f83f70fca352c070cb4b01c22e7283fcb1b18762db411a8bc58e160bd45e24eed84c2118c77640e1846a0382776c70d027239ac58c8eec9a97352c282507986e60bf41c6836aa0eb41cc59f8c89185e1c2c051871f0efe3a8466087a70faa37740e584970b26175463d5073a0e6199c3328b1aa0e72cfc3348c2ea0d71aac2804b198cc6198458c50619cf609da82dcb49191e30e464382350cd240a638580a320520a523e7c035006e1f3a826c8a3209a00e46bcc3e907b635e2826c47d1f96416a824c58f208f162c2c88c10a08b015c05750418b22305a6ebc63d1bad40fe28083ed0d5e0c341188612a0771b6c81cc70d19c940d6330865f186140be19c8634a02f19ec8004f218272277c7f44f0b9e163c840dd8ea4a02b067468a501189f206b42ba4f3b8e2e0e4c79d87090ad2202e361880a8fcb1f943f387f10e3e1a9c281500f87421bcc384500d82723e927bac6611ee9351e6a385049f4b277c7d24d758e2e0bf46ba500b87c2130c23e5009898e1a3a728ce510e11401e81a836ea00b1c342f5865f2007))) (q (ReplayFast.packedGroup 6 0x19c45328101162e165480886d71bba197433889350cda19bc27685750356315c5a1887919e63d6c2318235052e17ac2ca84ed0e1a1b5c231875d186a21ec2b88b6e90f7421c403830d184e181243cccf309da16542ba86d71bba19bc3368f5b0ce219740ce90110e1a118c5a08c31014621e48148c850ae22e5449c8a470a9230c42318c050a8e21ea49cc2f5026224e40e4487b98fa134c4cd487990f621e43d387d5188533ce36b85951bba19bc2988b1a968716542768463169a30f464582350b22028c2f5886907da0fcc2898c0d0a8a15246418a4f027e07f4012829508fa418c7604b17962e04045a185950e1a1b5c6ee865d1cb92d0e27685950aea06ac36b8ddd18ae19bc33686710cba067438684631686118c5598a67052f1c343bd85eb014608d414b4b43986630ac5a14b17820213b42ca857503561b5c6ee8c570cde19b433885310b16164458b8c2c98af0e4c75e4b17934a162c2c88b17046a1b6c62b8ec299d733943ae86a31d75338e38082311ed53186336895e98b31b6c36e8c3698af16542768863214633cc613830e98571dfc05187a50faa30aa621c0a3185712640e48c2787da04ac2894b1b8b22162c61549a58b16164461342958b2a13b402f805b0a2504060808c6105291bb6853819d1a5d0a56080848116360a541b1c66d1af10a5614a8363182e2c6c5948669020231142c1848107d20f9c3878c51046a269462e86ed1a9a2dea4d2c363052a2c6c5948c170cd2040462285830e1e269258dc1010eea131c62649a58eba224c6eb8c570dde398462f436396360d8c3378101005a41b404e89a518861a4c6f684c722b600e41f48c58988719bc34984c70d1e456c01b8ce2963724dc1b1c363052a04048368775090200dc26383e91efe039c626837318262c6c7ae80e5013a118c5608c43182a33ac1bc81b12115310e55d870d210530566218583182933ae33d902921c2367a609c66d0d252c6e330865f18251bb6369871705fa1bb4368436382022c6c3368b37126e0d8a5becb7d04ed28b63318a2c966f19b459b4b1b96360404630c937134a00b4836809d16e6131c8ad8039006e0fa46308ce386e6038c1c782d303620db2630c66f0d1e316613b8d5b0d360bc43a98c590d8618da62cc37301d22de613b839106d12dce33786929637269414a810120da118c3ba848101ce131c01c803707d2313413b8d5b1636311c6308c531832160c800867b1f02316258dc4c7189a2c6423180e71ab603941b9870d03620dbc3618c4f16e61b7c58d858519c92dce5bb8b6716e62bbc5bc85830c7a1faa654c235157131262478ed6963731046248b1b188528b62d28a2c989b19c467c4b3f8b0a162c61f4b379f9a120259ad07b10892c9e32f8d9313c92c6e32f90290c7a33aa516d02921c21b8214ac9a5052926be333877c934b04041c986e50e7624dc26387748dcb0dcc1c9873b1ca2131c34586e522b524de3378f2a8abb415c4f24295820241b414a872f0ce219bc3ba848101ce00e413b872d0aba17941f3803701ca356c10581b102ce401a498c2351f7a3ee47dd8faf20b2111c15f8d7319521e3440b455d82020a542ae866f09021dd483680e51899157608082950cde1f8433686710cba118c2ae8b3f0e162c9c2718b3718522c6c63d455d88c6040414a865d0ce219b433789a50e1a1f844988ce3135e28b449b855d1ac230aa4d7cc23135e2cd2671c7e12075313e12b863a926324c43f08e60934b118c4d24c4d8a863de2617c1350a012df62f98efc964f1c2c5938b3318da31d43338e5c908f1f9c4234b3fa0e62c9c63b8c8918761c3c2718b1a966f338c7ca4b278b02161c6334b1b87ee3722552c6630efd1b8633d86e10e7d28b632f870d206524c663785811261211e35183088fc316042c6858718391b6609a8fa4852b040479583631e560a5408086d88dcb00e413b40e198ee32245a580e10e1e1f8236cc1390b1e118c516870b0dca1b643ba848120e62c6c07380390eba09dc84390971ab6370c6178b928dcb211c3724a2d8272163c63b8c8916961c3c27186671a3d211e3858a2d1666211c59d4a2d846a199c6a546e598da211c63d429582020a5479586d906c61b9236cc373013a166c36c8ddd0bca039c0728f270d760ed48458369036226d601a82768dcb04e4386858f08c6269437286630eba228441d87af0d2619e483586528dcb04e42c78f750dc9269609c870d0b1e2694331875d1142421c4218dc320ea2e5c6388fd720f126963868b43166e197c6e54937966a157459e49318e1a31f45a08c6f0cc63e123f5c23520091b96598884716710a5608082948db3456c012859b198a3ac405645039bda40221b1cd791f910a567e38774838f1b0c36686308203118c080865d0e4e1cb4338866d0cde140c0e386ef201e0d8c14a8b2918a2315c5bd8c5d046a1b948dd4295852a30645be8c52852b1bbc85b82950b22400433c87370db240e214acb13182a2d9c3728a2c838f140c080866f0cda24d4338872f0e5a197423187eb18be305c820870b1652028c62882350ef61dfc1bf87b90f4a0a5424b8261126206740e381f90bca31342ea82411dad0a5e1bf87cd052e42c432947eb964e1c3408086710cde140c336865d08c626d43f58235202a19bc55247eb8e1a19bc805866d0ce21cbc32e8463165a) (q (ReplayFast.packedGroup 6 0x3342867c3db0075432e24085f107b61842863c2ed055d431683d8696a1870bb415383c3217f0b4413e50bda2c6011a85cc669155142de0ae90571a7242ce16a8258a15b0b6434750a19d7615e284bc6f711fe1b427fdcac100562b327f7cfef1ff5399622384531cc93d7e37c8f5e91ff0bfc47f50819eaa42846c8432986521b4283dc0d301aa1a3a47fc3010075007600e88fea0e70b5c12c4f5d8db63d7214dc6db053540ae034902aa0d716247ffc4d30bb931ae616846718d53fbe7ff873d1fdd12563308494a0b31be427a83010da1415e37c90aca08f057419e4d3d9a7a153a81dc05d028940e60b28d3aa06b3aac4224b51871e2d4223ad04b198a11d482850338bd62672080c235020140a62f5865299b3131c66c4c5f8e161c3462f501587ee405280fc5bb0ddd405e11a8a589ddb3bb4450501587ea2f7a808c3a30d161ce2807c5bf0e7531ee1d18c7b06d1402684283c69093194c424856098931c342c18c48816302c430148d18dea1b442fa88d0881319bc20484a0973708d45cd50078806144a458c05f11614016357855e9013199c4044d578c7a355a376c891111e1fb480e86ed0abd3ee632f8e60901308d4403875c8e6f168439b4807900e421c187830902561ab47dc85128dc70bd43718808999713c466550018cde12aa7ecc6670cbe2d227ebc63d15a13f0e3878d8c9f7f199c32f8b28984f0bf46138e3e99b3027466c4fbd846a299a7ddc587026a352a7dcc3ed0c093ebe2f586548abb1c342ae4f958e1e1c346364df58ef617ac6fa42a980e60aa23adc2350eb53e16083808a96332c648394f818d36064c2304f7f85ae3bfa7bcc2f512a13dd609a8d749ed7182c7b0c05f047d319e38b8c66954b1c345524f5d8e02407c3a04f5b898a1dd277ec46307da1282776c8430abd254609a895113913b5e02f8ec3a172106a760c74d1d7b0cac1b44c7f872631fa647c70b0e1a323a75dc4c508f91cde33c87369cd71a24349491b8dea246a10ac2150eae1f048fc4e31843e32126e7c5ef0c1d372e3368f56982319b430647e18fc230426c9c6f118ad1256271846707e2134c27f84950f7220f260bd07b0e012c4e58986690cc22ca2589cc170cc62c4a6bcc15d10a530a66ad874d071a30a261fc0230072106a608cc110b1215fc6074c119822160c61f4d358daa34d25c6cbd30b122f9244dc70d17191a8e44d87e706121aa43518ce49ac7138c6e74d619576190454a4d4d85ea1b7c1904d2f8b0e1412682c30306d12e6636d86df0dba2e6267cc4c5098e42fa42bc57f0bb2215c2b04cf386d60db404d830299d7026404d836c86070c0c182803a98ff0db41b5809b0d8631fa405c80b18ad322e387870d18e9226e44d8d04990b0b1c13b4c7f8726422c1b68c7b85a61ce2633c3690e9e1b4262bc3930e11312645088432049310e20883db08f92d2e36d91ce963f2d2c3308663163d2d2e5a58669187530e62f6867b1ac6367a61acc350cc2198c58e4c35969219a461c4c298df238fa270c4e10d5e30a2615c6731f7d30a68ea8512971b1c2c3878c7696370bf41d08368926330d40e548699ab60e3486546e58a6a323a31dc3db09010f2636d86df17390a5e675869d0d52473a080c84501c340b444886ad1c3d02c63518e30805b0404434802d0c7621a46218775098e31344348c4309020f6c1e4802500721dd426380d501ce41b414b810106c602c4122827701c21b9458d853512612c6e29a8c7e92632c6c8398c751692321c61c8c8f0e1e08d449885a518923f0a070cc43052e21a4240836320e600e43ba80e704ee0f6c1f384c702021b946ad8b8d163603840958b810a250386070870b19d52e368398c67167631ec6148b8d0e1e08d42c18d4c963716242bf8c2090d304042988868926b2bd46ec8a0c90f307f40e24869926a040414b8c430b2a13b42ba81ab0dae377462b86710cba0674231887910d230e46478b4916361c2c61548698b2a13b42ba81ab0dae377462b819d0b161b5c2ca8ddd0cda19c432e84ed08c632147308b4b1912028c11a8c8b0256144c1f6849910d21ee4352877a991707243d187a7210e1c7c354830c990b398461d4c4f8ce2344a61ac7a30f4e421c38f86a9061521e66408c2916761c2c43c4b458cda184a516c66718f921ee38b887a926b14d40804297820214d414b48f1846a29722b8c2c90d290a5e0808571005a0a5c31dc5990a8e2d0c2408039006e00941f388f0852f15c462187751ec215c46218775098e31342b88c43126a120401b877501ca06c46278363206a00e4073827707d2131c836846306e6356c31d8a2d0e1a1dec61a87cd052e2d1263ec2351a9928b66378c8b18fa2d045168c8498d31bdc2fb86d098cb08d45324c4f8b1616146344c4396860402613c74d06d118ee5ca86c30c76313c3a682d506d92e561b7836b05a209da49ac571005a04045a18481007200dc01283e7126a16642f2820b11e12dbe5c5857f170524d65a18b370eea131c62684810072039c13b83db07d20f9c01b80e506e641b40d8907906de0bcc3618c4f126a131c6268b6f17031cb43494b6f96862c6438685130256415249acb19134a17ac49a4b438dae19bc2ce8ddc962f134c2ec4a478cc62cc249ac5850b162cbc5c090bd18c921ee17e8d9090f316446154571962e04042ca86d71bba) (ReplayFast.packedGroup 6 0x265c2bf89948b07160c2c489be8843177c01384211202190c48944218bbe007c4a880cd222210dc21049519b7e009a2efc0db003e00c433689e912a202342ef823f1eae35ba4a8ce4d076a1a6a2efc66d0daa1c4c4eb85df18e63542149c29312a6295a3fac6611b910c8e2ce8e00804f009c4914285813a025c20584a2804f009c019802f003e00c4142853f1e910a16013809d0136026447a85430fea0a14191836f0a2e146c29a82f30af6230c48489511215385e04c8e229be30dcc7e7492987322e2224dc0a309350a161bb8373011904be2258284804f248c47a88bb004e035c06d80cd01b223d40978097005e007c04d80991c9a0e4c45e86c31be21c1c1a783b30d1e04fc48e89291232230c33d81311e15385617e8fce8eef08fc366860c863f1ddc18f4e139c2a387470982811c2d387614182871c9d37c63618e1c939b3a342ff8e98930b26144e689a11be225327d5c2651f55486e0df830ca42f036406d868ea427144420f5211a2a610a272cc8bb1c9b026c04c837306d9385670a8e4d051a3962210c033003e23242108460a41f13c42bd48258ce62092905c039006e0c1a904c6730c1539ce2ce84111ce634ca903c70d0cc216443be52058e261cca5dcc5850b162ee2679c03b035a33ca17cc5c5110d04b617c812d061548062c5877c9bff32ec9008dfe942704e4509520387260e6445d5201889237ba65cc6bb0e5600c404d801f012e3f3c65c808ca3ff1b7c8b9909891e323c456743098d5a0c22654cca90dae2962654c6d50dae32a28fdd1e1164547de09c8a3ca3bb47746eb51e18cce47822aec65f0ab947d62e68bf8960f457c58351f381ca1c9c82751f19b361a4a343c6870d29434e07f90d2a3df1bdc1a348498cc2119c2c18848a3db0bdc132835ca3d346c47198694a3cf07a40f1880a86cf0d9c2b68c668ad7163c82a43e787ce15ac8ad4fe182563f848d548dd91ba15ca0bac67902e9478611a80b0a3bf0e6413151db8cea18326cdc4cd1b35476637885cf0e1143a60f790e8a3af165c2b944218842151420e51d581ee0b8a8e8c5191dfd0b861708cf082031b6c3338100a34b46941cc8f0f078a082468851cf8dae1c542ca8732a39b16942eb51c98b2606c27b2d0bd07b6011a1acc37d05f60d62759d1c91eca3aca8e5c6730c2547260e08eb2818312fc06051c783a603f418e4f6985a609f2764c39b0e113b162c7877c9d6f3adc0df81b91d913ade75b81c11ed13ace76281b91d653d960df8f649e133c7c75181bb1e11276e4ed8235129504be09780e8a387097412c8331215d47062a881b0a37f263c21251bb804246ea8dec2fb06b5434e15c90d31c5546ee01b841ca37305ac74a42e385660b8a8dbc225059e095a8dac04f028946ce66b84290033004c00c83f88bb3130425a85d8864b019c034832484d719c413551b185ae0972070c5951bd102c6070869f0161038607086fca35f10e447f9056a35b12bc26c519d886e1bd42f78c611b96103c8ce8636a353162c06544398bea10e431b51a78dba19ec39f51a584060e5c1e251a18b223b528afc5eb0f621f348af8602a3370ddc8f7519580be433a70dc2b51c35464e107859b18e506f603281bca31b026c04b82a511e5462e24388b8a31312dc1e7842682ff07940bf820ea30b077c0a948e18b2a23828c0c67120cd45fe07b807ca2fb1dbc03d51798b0e3e928bbc1391b8545c617a9128a2df0bdc1ad516989e2171429751678b1e1412725c16d02d6392a8b2c6cd0d7e0d0a358c71105ee1ac28b1d0a30e220bdc358877d0afa13823b2c7650df9457e7d7823104c20a9a8aec67918994566039807100de455637b8fd522a31b341a3514f9ce618428a6c7750cde33128a5c1f51bba0eaa7b8c2d31b663dc2898c62d20e538ae15c8e2a871707641c550298cbe40a27d7c65f1f5d10262ce8408967f163c59f4eef8cee3bba4f2c65f13c934ce3398d329c47164c71150ef8e1643ba1bdc70f06f5213e162884e9caf01a472b4f9780ce44c2252c0671f2d128e252872d094539163db876f00f2001c1274cb582de3914224905d103a005c0028cb4a29302447a3514780a2427a8a2c5bb0bc9450e2c1875ca23b164c88e4141a0ee05028a0c66d08c944fe09c91aaa0134214804913d8e5e1a5a89cc5c10bc944d646b9089235531ee39c82d318f60db409281b0a26708341cd512b85ee44a609891ce9a231a24688512588ee15ca848c58509c604cc280909111ad366e1668d9a87370e741cd80e8a24308341e1511d8b6a17926b7cd6f0d25446e2d2880ea22f356c1c682990785445602980888953025c04e84a8a21b058c1a1510b8d9e34e2883c43b0d0a1ef2880c2d70d2943fe36086c3025143f62f884070c1543ee309860d0be2106a87cc3b5008d43d636686bf068143ce31586d0971b2e342c3858d17ad3f5637b86369f9712040234fb79f9609f2721c5f31821388e2d98d1492c33edc77582871fa923164628e4312c2388a877c7110e1a2f3a5d6c6690cc62eb27e7c09901360dba09bcfcf026e3eaa875d07b0d31433e04e90cea1d307d41b550e38e2a438a238d19b08e143963208ae4a1c723fc6a7c4f11a9d43861b1847ca1bf09941ac50dd80be182a13dc21f04f53dae36682211ed5436683c8350a1af07ac08f816699ef099467b4cd1806a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3abe74f84b10966265c74d493f821238340858e8b1d3e03ac069893f1d1e3acc75782589d6b43b49154eb381d60424706810b1d1624fc74780d31d6a3a6c75982589d6b042c74581091c1a3a7c0758cb49d6703ac0848e0d02163a2c49f85211d1d3abe6618cc1096212cc74d852b1d4124fe0b781d11e9a24fc74a4e7582d205bc0b38e8693a70acc14082e082fb077c0ed81d51d0e3a24745817d13a63832727c2d51986330401a81251c9e1b447af86f504bd393e01a82d50c4a116c12f455ba212116c3a4855b1d36185470ec42d1c2f112c75145ab896616aa703cdb304f9380674a911f1d1937de30c8ea29bcf01b408480e89b7f024c15e91569aef3a541978e8e87bf0f7c6bb4d739d2a0cbc7434d65885235cc30a861b1d4a3a3c8398023222126ce0e889b29a5b0a1474a4d2b88823a64029843f1a5326540444c7d8852282e30d8ea293a72da474980ff008601f43b5910913a63a3c4c98c7c93a72da474980ff008601f43b887d90ed644244e98615141631f675284c723123a72505ce9301fe0ae46de82df05023a424e9c26f1d3a131c4e98ea49173041c6c48e0d16d2010c665478b87623a52290ccc1198608a411385208c8b0f2c5b484b1084e17fc1e588110f02462c45c8e9d090a205c3c58b6918fa313c2638e9314161912665c0f900f9282e30b8ea50c363a3c16b807124321dcc8a98027096201ac07f8cb71416383408380e9039a079c8ab82b71d2d272e4e5842898fb3a944bb8e93189f0ef474a4c2f81fe13725b4c449088238342d7c5af1d3115a616984c708fa1dd401c856904fa313c13b4a0b81223a2404a8e9d01263a4466089770c363a9474784c71d721dd43a68569189d27761978e9493a7112425f842c939f185c74c89cd088635cc4e5cd290c8926fe26283e688b70cac74a43cd879e0f3474d8e9908b6090a4ddc093204126ce28f8e86934f25dc751496f92de20ba4cac1991d29264e07f82c30892030246ac1e91d4122a607d81d504f11d2e0138ea28cff1d2c748901b0f761eac33f864f1d3a15bc836474b899207d40368d83020e3a2c0e88992817302e430c901b0f761eac3a5864f132a3a723a5c9cb07f312d474f42798c320a7c049809100223a4474488a906ca0b4413f8278853f0ad403483f910e2435410882171d1a09fc748829f1aca1d2c1b08b948913186424488d4932b3a7c4bb8e9b20da269c4ca8e96934f07840ec8ea10ade3a224cace9f12ee3a6c15a89951d12075c0ed89a19d0e265e2968ea0932b1864063856f1d42077c743811f1b423a4480d87bb0f2e1eac26e85a90d0112260018011091112be04a84af22d5264e2968e8692ff0e1c74a49779c56185c22384b10fae25be8a9842c92af061c74a49538e8e42b24a0c4b11d3d0e1e4a08e8b070e047c74481d912a30ecc74b4941839e3a240c390d6927f0ec474b493b811624760c18e94923318741e584bf085d123e386848e92173acc77045218a42145c368452b8a4e14ac8574909a0322e5a482c1b503ed23e647f8d3891e704c409c8a0a891f1c3c3888bbc8917363c79b4487890e3d042458e9e890f123c2438e9c91d3476434748e3804a10f20a3c05d028d236e24391ac91ab0b0c8b548cf827227d2465cf6b04811dde09281ae884311242208e74850b04240cc808a84cf0424121c053010d03b6084808a804f27a40768027003e00c411f8dcb1231009e076866d003e00c44f480270eee37c2013c0ed004e27a4479891d04ce19044808285120a119c33085ed0486108447e464b89d63fb2076c9e911e603b41338913048627a4325870f003e026c0188235048a247446788cb1ab63eac47e48cf8692232e63e88f884871544121464b8cbe199c4a34267805e007c1338e07028d099e13381f9121605ec4678e1713d20a2c04e809909e215ec2d08de70526192c149817b139e269c4cb893f0e1a236a325c17b0bb6235442c870b0c961e844d088cb1299192e0bd870b1282192c4dd48db9a5a232a46ac0cb0b12161c4c948cf8132027466548cb814604e40e542679216099c465464b87261de2133c9e90cda05ec14580271a56099c467870d0c9636343bf875d0fe2421c46a8139207e351a46ac09b1276255c1328d5b12dd233e0bd8027201a26ca465c17b119604e448448cb923a099c695817b0516009c325864f12121c3404e80991d8a1dfc45987f112ee379c2788e230b2e15ec2d085d7134227744e983f71a5d1de604e809b01320db41b887310d9e15e22b5c1390ad519ae4798df7123912a633984a8891b138c617442184ca34da204c265013a025c04d809901463b8c7578467034e25fa145c58f0b22162c4c988c9134d03b607680990afa02744b982438b16161475a88c9137d03b62108027013a00bc00f88d502f604fc13380ed119e19bc254840911c6190c46540ed91aa14c40988027003e00bc09f842104ce34ac066809711b6273c0fe82971d160a2c24682430cd61de407691111c41090e00f80310bf617f41218f0c91b704c44a98026919f236c467846711d1099e04e80970132099c4a88b691ed92356013842111aa26547d289b2932b007c017814511aa254e4a88d2b0c960a5a4a8c09d012e02641338f04869b31841a68dca905704c414b44a98b3a104425445df8f9a20aa210c0d7019a108410745838b06) (ReplayFast.packedGroup 6 0x7c4745816f1d0d0686161848882bf09f48ad835316a903de07d80f7022b3a2c2d78e0c81bb07340f881ed09063a1a05dc1e703e207b474581a11d0d01fe03f80bb1c1a277421540bb80fe038c6618cc1017608a47528e95065e097431591d0817702ec03f81e51d1603d403281f31d4207c474b81cd00f2461c06e91b71d2236fc2598e9e81bb277403f40bb80fe038c06e80d71986330402180451d1a3a6410e825904ae1bdc19b815f07bd01fe05d807f1d4a034475182271d36185c2958114844f10ac03f80e30a42096401f86f70c4e3a4c74a8ea5057216bc7458311039a330c660832b064e3a5c36883570fa61ff41c4873d0a4e3a8208acea308560c442d78e8b00fe3a947438115007e3a4c07d82e10333116c74b411580fe3a940688023043a44440cc88951d3d02ee03f8ea51d0e383411480bb022901fe74380d101c60f9c12c825700fe44c430a83111d3614ac706816f1d163a540f181e903ce3a246bf8ea11d2e089c8c2452b9d4605a4888808b00a2014c21f8e99139a0f2c74f84b113950f9e068802307ce265488843e79c1a14ac74583e711a914ae05d8e8687cf08747468043044a3a4404981cd1d16079c74b82bd1d463a7c22980f9096606f2113c7890f22458490c8227042208741128e8d1d2220fc1408644844f096489886151d363a8c25e844b0859045674581e71d2e07a475081e31d12038c08a825904ae01fc30a83111d4a1d643c7878d109d045674581e71d2e078c7448227044a3a441b88355040627ba05dce0d01ea05bc1f38ea500fe0874746804300f21dac8938115039a02ea241cd7f23050f9e706816f01ea07341fc83e70906000c00280431f2e3a3415c82bf022a3a4c4428e90890705bc1f380f5039a120c03c800f1b75120e1148065039a03d41f3886f21a23a2416281ed1d2d10ae071825701a2008c8888541010d054648e91108177460c0f68d7e80ff038c12c8ea322623a6c12b83110c2a0734068807f02a2383422580bb1d4212f44ee8e870f0210b205dc1f303ea07a474380bb1d150546751911112d601446e789cd13f501fe071825702b23a1c751831104b218540e681510f22417490c876f132a3834225807f001210aa114cea31d2a0fe433c80e30a563a3c2418e87065e095c12e82290a461ef2295c619058607342958e8703ca3a2c07a84890896212e2918e9a8a570b0c0b78e8b03d2079c7508e970632094c3dd87ab109d120e0b78e8b00ce120c252c0f91d3d120e0f38e97058a07a4750873d0982078c7448091039a038c0a7831d244e1eac340861504ba36f4188838b1d210f9e18880e304ae08a412e86790a421ef2170c1cd058a12fc2528d69012607de0098e91085e18546de41159d4602ee08a80bb1d4a383407a8e97039a03940718065198633040fb831123fa3a3402191b104ae46dc03c86150c5618b47489187215e3a6c6df8cbf097a3a741f38ea083ef383407a81cd03ee3a340218eb500f107de05d8ea51c1a03d42418e9b089607dc0408ea10ed607bc89381a190aa3a2208ace0d01ea3a5c0e680e31d260adc08a8311114e43c208ace0d1d2e0adc07a8e411d1a0b8413f82811d22089413b40bb9c1a03d474b81cd01c602ec08a8e8903de3a8439e852b1d2606841ab83110fae39048c38cf11d1914ae70680f5022a3a240f780bb1d421304295831123fa3a344258927a36e024c748452b9d2e3a8439e84c10cf203d40e690f10f1a213c30a873b1b72249c4258e8c834303d40d083888907038c3168dae83ef03d425e8cb51d3d045605d81cd1c1a024408a8e9b0c2e12fc2259068822b07e40a5819d03ee330c660852b017638341fc81150122073407184828177039406880e301ba383405d82bf058a0ae47488e971d2608944b181f103da3a2c7438e8902de2214746804310de35961888256910b47f41cf8274817301cc01380e91b060b541658e911d1e3a4c0498217110a03dc7b980b908a63a7a4e7c2c3095a132426186811d423a7c74e845301f212bc2d484dc927f0afc75282b31d2626cc49f42518896186c12843fba36e3a4201fce870b5e3a2c6c3810905920c4412c8615007e44440438169087e0fec768845d1d323a7c74d83cb096210a43c0c81520ba05421fdc1090332444201fc5af1d16361c7518025007a014402989cd1d2a0d2474c8ea31d3e11342d78e8b0212022c22e8e9b09620f2c6b28811102a1e043c283fb090a121c75d84811d42154401f41ff821607fa44ac5af12ee3a4c084889500a6090c7689110912b3a641e589ce8c8b0ef474945af9d46041c0ca808b112a3a7c22e8e8d1d3619142d74ee1887e114421e83d91d312216013861b0c323a6c4428ea490bf0d540d440ff9d4a12d407f86150562148c743806703ba095474782cf1d2236c43c686810e7a3aca12ac1dd00ce0c640089157225e463c00a82548023003c008885e9c17185421f84371d3601ac7054eb38a363a826c3c1d103a633a674383391d2d26ce049862d1d3601ac07580d501a2034c0668ce91c1a041c6f38e9f1d163a4c25882b3050243540ea89b31d4133a63168e9b1d4603ac021844b00fa1dac3b88d870fb23a4c1598ce89b0f3a7c6c384b1096a3a6c3168ea49b0f3a7c02186151d66361c74d4eb382163a2c0758065012618b475282bf1096062474381d5132d)) (q (ReplayFast.packedGroup 6 0xc4c74e85ab20a23a442a8885e862700dc0ab878d0c8a047c7448091017e07640a58e8f00d20484091868d21ee1f0c3a592270f360de40878035198633042d5868f1d221cd43a2821706aa0e2c41f86d1062a06a418d83130bce198c1bd478d823e3a2401b812102461d2c3cd8379021e00d475087810f133a746d583550c5d1e068ad847d0b2e15d2346c68d1d4212e46d48e9c8eb3250474d474b8c8a047c74481d902963a3c0348091017e3abc0a7468d9d3e12c42968e9a82af055c322c0f91d3d18be2d58e9082af3a9408f8e8903b2052c7478069012202fc313915722a6055c2918e9b1232348c74c843f222a385c70646278242047c26084bf1d4241c474d45ab84fa3d9c13b414b93ba052a244c6270c5e1b4219dc35304f90ce66608cc306be3a9425f861501223a8c225897f20d10ac601a8258829700d412b40bf817e0ac401a8257017e052c75282c503310af619c8152829702fc158810f006a122426584cd098e3a7c74d8ea11d3a0af412f83110a56052c74391850673417c8c4414b806a02fc15882bd04be330c660811f02460cec19c8e971ee2052a295c4491a56383215ec48909963a6c2638e9d079e13347508e9f017e03240878037004200a40178cc31982185475184470852204488782bd06a60c0c6d5835f024e3a2215ec4890d1a18542638e9d099a3a842658e9b017e0ac4087803500fe09f474882bd1d2e0eac67383110a4f209c7434489817e0ac4014802f006a01fc074848904fa3a4415e8e9704b226cc7004489805e0ac401480bf006e008401a8cc319820c0c27a825906bf189487940c39ece1d341b840bf856200a4017803500fe3a3c15a82bb1d263a4405f82e704ed02fe74782bb1d220ac401a827d05863a942638e9d09963a6c1e784cd1d4200a474f82bb1d220ad474982c11d2e032406180bf021e00dc010802f06a60c0c1b2835f1d1236ac3cc915311d63a341098757008638346958c7c88570ac425985a100fe22d419691971d12043c2918e9b089210ac74e85592312204440a910f0f0a36ac2d883530e6a0eaa215d197006e22d4215848387623a4a215c2b91b523a921f1c3b31d150f2e0f08387065a3a5a1c4c6190586093c3dd87970f56273a0a5c2bd1d21005e0ee918700ce03e46df8e910ed644240a5800f002e062416082b71d1e3a4c1c48e0d1b7a185431683d71d350e26112803f236d0b860ee816f04963ad407c807b822a01ea125c1dd00ce03e40018009000a010c0a68e8d0f2244dc6dc92190c2a0f5c74d862d1d4a12d4162915684533a6c11486171d4508a674d83cb096210fc113c42922a620bc41a42059d323a6c1e584b100d6027421f80f900fe13141028ea5189e3a2c230806d0212379c26f8b5d05963a3c7488e970c3a074c9088dbe840b131403f82cd1bce118207ec4cb00fe0b343a58de681f70ad407d81d10426093c3db90e70f0a146c75084b31dee175404a8e9d20da15442d640bb80fe0ac415c8de71d2501fe07e82271c1a02ec21f8e9f01a201fc0b4808500a63a642268ea280ff089c70680bb087e034403f893b1d0d01fe74f84b3044e38342d78e8b017610fc07c82e11d3601fc747822903da3a5c1608319040a18546aa8e9d012a35a2114c2271c1a02ec21f807f1d1e08a415a8d2d1d2508a67448e9f096603e48a4422781763a7c08ac4531d4502ee74f80bb096603f675082e101bb146c74d40bb9d3e03e40e680bb01fa3a2c06e8e0d044e3a5c0f881ed03ea3a1c6bf8ea1022a460c3c887971069045608a8e9f01f20b8474d807f1d1e07340688169237211746ca82851d1a21c474942279d3e03e405d811501fa3a2c03f8e8f00d2073416082051d0e07cc2d58ea0840b01fc7478e9f01f20b0412a41159d3e03e403f8e8f012202fc74481eb03da3a1c12a8e9681bb03f47458e9f01f201fc74780dd0122000c0078e8903d607b47438e9702de386465240dd9d3e03e405d807f1d1e073406e916a81fb3a7c07c80bb00fe3a3c0e685af03c6079c7068e891d2e0244160916a81f303e407e8114817718541708e9b0176383422e85af1d160b8474d8e9f00fe3a3c07280d1087a355401283d907c63a742518085012a363c0b4815b1d0e395c74b81ed03ea3a242bd8ea10ab22f5205dc61505c23a6c74f807f1d1e01a40e680e501760e2421e8d5507b23a7404a8d8f040902ee03f8e8f0582092c74b8227045202ea1c4c61505c23a6c03f8e8f039a039407184591d463a640d080451d4a06f40488e8903da23a2170c07f1d1e0b8474381f11d2e0b040e681eb1d12024474f81e51d1603f40f98ea100d20e2470684490b550e261708e87085606141c4442b9d3e0b8474381eb1d1202440e6807f1d1e01a40f28e8b01fa07c474b82c103e63a8421f85aa87cf10fc22f8ea3111a3a621c4c0d101150b8674f83891d1603f4258807f1d1e01a40e680d1196a38341f38e9703da3a24048842b090645248ab9153085a10fc170448388563a7c1c48e8b07ce3a5c0fa8ea10baa12c407e807f1d1e0ad47498483087e44b421644839d3e0e2474584b101fa32d46968e0c885701fc5058e8e87cf3a7c1c48e8b096203f403f8e8f0582282c12a43899d3e12c403f8e8f0b5e078c0f38e0d1d123a5c07c882885c305a404540dd85823a5c11380dd045343b4040422783ce) (q (ReplayFast.packedGroup 6 0xd425f8ea505ae052c12f41a188b6095a0abc0411d0e02440eb8129821e02fc897407b80223a6c4a080410022067403d82d70c8a3a1c0eb809100ce02fc0a7905d0342214203dd0ff038e18c43658128802300440208e8703523a3c18c8e971d2a01ec0e883e280f706a474780411d0e004418c8e971d2a120c0208e8700223a5418c8e9702ae383403d8615017e043c07b83b31d1605bc4408e4483530534008831100823a1c03380350ea646dc12b8e931d220b5407b8e9703ba36c43ec82e282af01ec21b80211a51053628d80bd9d3e12cc750407b9d3e3acc07c803700f610f40208e8703be12cc05e845d1c1902f601b807b087a10fc0208e87017e043c05e91831afa4174001917c817b004418880411d0e05bc74a8e8b017a3a3c18c8950817b00d412d407b80220c440208e87017e043c010803501ce035425684c90986132c12f8ea11d3a3a7c7528e8f03be025407c83191d2e3a546be816900f602141d98e0d02de3a2a03dc43f08ba055c706401180823a1c05f810f002212b426484c31d423a7474f81df012a03e489740119d3e3acc07c803700f610f430a84f500823a1c05f810f198633040ef84b3225e02440088e891d1e0494244407b829a41743b7845d1c1a02f4747807b1d261164091c1231d3101ee01a807b059206a205ec45d1c1a053482e876f0f1e439c21f80bf02a607fc74980bd00f507fe21f80bf000f001c03e4153a2fe001e003824c829b0104743814d03be3aca0a6c0411d0e043c0a9407b80823a1c03380bf021e01ec16582c71d2e3a440ee8093068a19148ab407b80823a1c05f810f005200bc03f80e91bce03ac0858e9f1c1a3a2c0b781d1029a3e5c82e80030ede01ea0d4c3f91d4a18b412c41a1806a35920aac0bf021e00d489781518622096a0a5c3011e9d048e65b8ea281831e740aa876c808302fc0878037023e3a2404880c10296010475282cd05b20b4c16b8e931d2e3a4474780f706aa01a40918e9b0a5a3a846d48e9d1b5612e488141238182010475282d71d1e048c1698e91042e02fc505824e824703040208ea505ae3a3c034811f1d120b6474b82d31d220d541668e9301ee052c0738091017e043c01b87b3231e443c1bd9156808303040918e93058e0b247488e8f02a21ecc0208615203501060a887b30182048c74982c91d1e0b1c74882170342010474d41a18182048c74982c91d1e047c74482cb1d2e0b1c748835502420dc433c90710e763a84751873d0c322f2a0a8c11f1d1203040918e9305963a5c1638e9106aa0b2474782170296039c05f810f006e458488782710352193c18d41238246048401a8cc31982068474781511d3612240b1825a82a3068474780f702a2383474a811f1d12048409180bf006a0cbc19c825a82a30304069802102a1068607b851f1d4213040d041d9934e3a7a0d0c14b00d2047c7448091017e455c8a990f721ce148c74d861d02bf3dec020415783423a8a0a5c11f1d12076c18940c1823e3a240608e9b0296076c4cb414b805e00a403f832d01d2057c7458d8904a63a940ff8e93096a03ac0ab8e9702963a3c08f8e8901220cec14f415f84a63a94313811f1d12073c19d81d91d3a00bc014807f065a03a4075814b1d1e01a404880bf021e00dc01a814f0f3626ec0af8e908677094c752814b1bee3a3a060c2531d4a00bc014807f065a03a4075814b1d1e047c7448091017e187425f80c11d16073c66b8f7c83b3094c752802f005201fc19680e901d6052c7478069023e3a2404880bf021e00d425d833b1d3618740608e8b039e053c28f89bb0f363a840ec8e90818303ac2d78d8916d20304706433b870e1cd41298ea5097600bc014807f065a03a4075814b1d1e01a408f8e890122048405f90711d42076c19d438784a63a9425d802f005201fc19680e901d6055c74b814b1d1e01a408f8e890122048405f810f070e3a6c0b1907107563a841a981db220636aa1c3c2531d4a052c747861d0715094e1c3802f005201fc19680e901d6055c74b814b1d1e048c090811f017e00dc6618cc1215a18543148e9b1d460e2c74e878122b611f47988565090a452c74f83110962111c26c888304a50e2e017802900fe0cb407480eb02ae3a5c0a58e8f023e3a2405f810f096e0c4c034809103b619f40a783110f360eac1a98daa870f00bc014807f065a03a407581571d2e052c7478069023e3a240488123017e00dc39a87471d42076c3c08e9d09720cee2ac814f0f0a16c2196c645065a3a4408f8e8902460cec74d84c90986132c750857b1d3a448c752433b9d3e052c7478645065a3a442568069023e3a2404880bf06763a9426684c71d423a740ed852b08fd0cee10b84ad023e3a2405f8021008218743dd89bb2432076c1c58ea1079e131474e432d82ae3a5c19d8e95065a0e1a19dc33b098a00d4016827c871712b406a842907ae10fc706818501090cee08f8e89012202fc256814b1d1e01a40a7879b021e00d474e827d06a636ac189c51f1d41076619d8daa82af047c7448121021e00d41bc81570e961e6c0ec84cd098e1e2475041d98e961e6c0ab8645023e3a241bc814b1d1e048c09080351986330418986150c523a6c31781d9017e043c01b835513760dee0d484b70637154418ad15b1d390c4e3a5879b023e3a240ec83790242043c01b80350f1a) (ReplayFast.packedGroup 6 0xd5a00ccea30032185c74d86191d1e185403480d3025101a675180190c2a185c74d86191d1e11740438d7111c5006674f80191d363a8c4bb8e931a5a006474d8ea312ee3a4c22380f90b5e3a2c22f8e9902be08a48a98ea1105e081446d8e9c803319e400c90b11d2616bc74584c91d423a7c2ea806915a22e042f2406989863a7474f80d51d4610d43268243139a128c6c78dcf15550066751802700fe006474790b11d26042426f40199d46009c05d85af1d16006475081d501063a5c0638e9301ee01a41ab40c780323a840418e970e7a13047518027017601b403f810916ba3a4480d87bb0f561a02041c4c11d46009c2d78e8b00fe22a474982cb1bcd00667518027017616bc7458019018e074c0e78e970cfe3a2200ccea3004e02ec2d78e8b00323a4c07b806906ae3a5c1fc827880d301a4751802700da00443eb87d3231e33541278f631d3a084474683e100a200ea00ccea3004e02ec036807f02122d746f38e910596406c74b87b7244e1e1404183191d2a3a1c0c180188107406c3db92270f66333c084801100fe020c1c28e8906a642d42a8856f1d3a12ec1e68472834316bc745801106ae3a5c74a8183232d066615a84b1088e186c617882f22a6463c5084187898e0b346f3417d8b5e3a2c2ea831282bf12c4220888a817f16bc74584b1099a3a8469585d5185d001e74d8e8f056a01ac07c84ad134e3a9426384cd1d3a3a8404a83cf0a564414008807f03aa077c7458e870b5e38348c488172432439c3b98081000e05a405f415783aa3a2a0aac2db1d4a131c74e84cd1d4214ac1e7809500d603e4256821d044a3a3474882b3220a052c0be41519d2603dc26584c31d4a3a7412c821d044a3a340db8e908297077c0f08ce88253330c660851723863a52087c07f09be037e719810b1d163a7c060ce9506220cbc1958e8705c23a5a05fc31102cd01ee0c381670a3214941944067989e3a2a020c4a51c190066008807f02ce14b41888ea10e7a3bec41680df06a6154400c403f85920682014d1092311006685a8e88802300dc0088e9b00f63a2400c84ad097a12dc7508e9d0ade456a00cce9f00320104745401980223a6c01f8e8f16d200bc01480191d4a04a47508d9b1d2616bc7068a0b1c3501060a880191d4a0304322803f1d1e004474d80411d0e019c05f810f0042074465a8d7d22ae38340b49153029500660948ea102a219140088e9b00823a1c05f810f004200bc03f80191d263a7c0aa8e8b03a232d47068de7021213148888e9d02d202546be415580323a4c0208e87007e3a3c32280bf00223a6c30e825502ad00660088e9b007e3a3c30e864500823a1c05f801903a23a2c2d78e0d13263a7a0a8c03f1d1e004474d80411d0e02fc32281551d4a187412a8e97059605420aac03f1d1e010474380bf021e0b641698e971d22077418c8218807f057c74585af1c1a055430a80411d0e019c01f82c91d2603dc05f82cf1d22024c16a8e9703ba455c8a980111c3a3a6a0afc03f02aa0b3c7488093017e0b2474980f700823a1c03382d51d2e07748ab9137021e00846be881d02d23834705808882ab00fc1648e9301ee010474382d51d2e07741678e910126055201fc07b1d12049c09280411d0e02fc087803519863304322803f1d4a0d7c060825f062244bc0ee8e4f1d2d00fe74f80111d360104743810f006a00fc706844905621854216881520ba095c1888ee9033100fe0088e9b008200d412b8ea3007e25dc7494129806a04a4747815f05aa35940948e8f02be010474381df00f63a2405f810f0c8a44bc0498e9106ca3ae20afce9700223a6c08780411d0e057c8c28791243244dc0948e8f03be019c05f8645225e36fc0fb415f82523a3c18880410022168403d8e89024e00d4799825a825319140944157876a3a5a060c07b1d1200dc01a8093012a3a440608e9c82970f9c044412980823a1c0ef80111d3602fc073ca0b00310306263827d035a456a00cccd7003210ba03dc0111d3601047438067017e02440eb807b1d1e057c749815701ee18540608ea1097a0c7490c8f7c8183004474d894102963a940738e970e8e00bc0af8e93018200a403f8041033a00dc010812906220eac1818f4e825302440208e8703ae057c74980f70251039e0af80e71d25057e0a58ea500823a1c04880111d3602fc014802f00fe0b34322815f01d2379c0858e0d1d163a7c0b784b11e8d057e0a58ea500823a1c0eb809100223a6c03380bf095a131c18e8e9d1d3e48640d4415782963a940208e8703ae02440088e9b00ce02fc74980f702be0c7490c8157098e3a7474f81a9879e14ac213415780823a1c03f814b1d4a3a4c060815700f63a3c18c8e9712a63a84017802901d203dc0eb80bf0122019c0af831d0f5200dc83d87350b6215442ac831482bf0104743807b1d1e055c18c8e971d2603040a58ea500223a6c014802f00fe12b425e80e91e323a820abc0111d36250474980f702ad039e07b807b1d1e0104743882900221d62060c0f702963a9403d8e8f00823a1c0eb80111d36043c01b80e705b20b4c74b8e9106320d54060837b02ad05460ec8e92829719140088e9b097e01ec747861d00823a1c0eb809100ce02fc87b831d21ce48640af407b806a01ec0a580f707a63a4a0a5c19d00f6052c01a815102ad052e0088e9b0082)))) (q (q (ReplayFast.packedGroup 6 0x330c66080131d1e037c37a8519215e1d4c6bb80138ed60064004810b1d163a7c07580071c1a148c28f8e9b1d42112425881d50102019c0b482c11d2a10ac74b4009909600243b58e93008a3a3c15a8a0b0a3e004c7504009802201fc004895702cd002674980451d1e0c4418982b5000e383400c84bd00ce07547458d8916d200a40a980090f0e1eea033c01901d6039a022c019000e004474a81170219004e25e9109003203ac0038e0d00ca10b42178449002636240ab8188803301bc74d8019008a13240338ea0808b011474b801900e201bc74d8073000e383403f80691d0e075c0ef8e891d4202644bd80831d4901a6037884a808b006403780b91d35006674f807100de3a6c039801900d23a3c15a80071c1a03dc03f80c11d22026c05e8e99008a113c05d81bd0ee202543ec8e9d098603a41698e2b1d4902f60608e9101363a7c038806f1d3601cc00c80691d1e0ad40038e0d01ee019403f83d9017a455c04a8e9d0986360c0748e9705a63a9407f80691d1e37dc48b40bd81823a4404d8e9f00de3a6c039801900fe02f4063843d1b0603a474b82d301fd031e0038e0d00ca006407b80691d1e0ad40378e9b09863a742648ea11b4a4642060ce9f00e201bc74d801900d23a3c15a80071c1a03dc03280931376455c30a918701763a641ec80bd1e52434c75240bd800e383474f918701763a6403784591d3502ee022844f199502e60ee81e11341020e05c8ea280e302f406e806f9d3e00640348e8f056a001c70680f7089212c4505875e80d301a416b90a9003101a60348e9e80cf019c74a406980e2006416d80071c1a01fc751802708a603a403481511d3625dc7528155099a131c12f8ea11d3a0c440a58d73057a462400292190ee600a2034cea300320b6c0348e9b0c5a1a62034c615000e383400c80f712ee3a942638e9d04de205c3ec91d505ca3a4413f874c80333a4c00c8ea280cf0f2c0ef8e868083030474540298892332a00cc0071c1a009c00c861500823a3c0878db90c8a3a3402180671d36185c2258ea500fa131c3b580291d39019e164812880830064013807f0c32186c7528e9b059a0aa200cc019122a3a5400c83b1000e38340388e8f00de1294743801100fe3a5c8ac81dd1e9a39d4033401980323a94013800700fe01a405d8e8f0c6a020c5ae80e91d220104165809320363a5c8c7851b07f2368c75040bb80d20064013807f09be10ec74d81c71d3e001c706844b004e00446618cc101f202ec74691fd043a1bdc1ef8e9902be011490c8773199501a601380071c1a01a4747810f059236e47468645017604a474d40bfa15e096205dc0071c1a112c02184ad0ec101a600c8ea5000e383403f82c301062d7474880412036444c3b580bb1d3612fc03440bb800e383477080071c1a01f40228e9907b2116421e40838586001c70684ad0c8a01a474d84c909863a7c7508e9d08a612bc1c481db03c2085c7448e971d220d9413a82131d1901a6225875e8033009c0038e0d00fe0b3474f80e901f2114c25684cb098e133474d8e9d1d4209bc04a881722a64864873877300d232fc0218e8d1b7200647474069804e3a7c0038e0d098e3a742658e9b04de48643b9881721ce454c04a84cd1d4212b422980f900323a3c3158ccb000e38340088cc31982001402280431d323a348fe821d07be0c4419b85268033001c706801100fe368c12880811d2e0c4473a83b51d15001e03f806d1d46009c00c8ea500d202ec0038e93059a1a1407440079d3e02ec034861501063a6c00c8ea51d46009c036807f0962111c00382d701d2131c05f8e9d105e0f3c90840bb80d23a8c0848e931d3e020c74d84470962185405d8e8702fa031a05dcea302123a4c74f80831d36111c25880690c2a02ec063c96f185d02ee03480191d4a02ec74786251d3e042474980eb0c2a020c74d8ea30b5e3a2c6618cc10ba6175475080c705660adc7488e97236e37ac1998d4e818f074422384b100d646448848189002610a205dc0831d363a8c74f84470962042474980eb00d218542d78e8b056a031c0cc406981063a6c75185af1d1602ec747861b00d203ac0848e931d3e066415a84b1088e031e0be8ecb236501a60418e9b1d4602ec747861b00323a9401385af1d1601b403f80071d260b340c38e9f01d23a742588447099a0f3c1138ea0800f3a3c0418ea3004e01b403f806901d2001c74f40699d46020c74d861b00323a942d78e8b05a60b647488e9700d2406a05dc0191d4a3a8c01385af1d1601b403f82d7236236f48398daf1b0e3a440118e8d017603a4888808702d210fc2d78e8b00323a9474f84cd1d42175407c84ad09ba20c43c182008177024c0418e9b00d603ac0848e931d3e0acc14084b121a9020e00c8ea5010602ec747852120e502ee00c8ea501fa3a4c05d88330fb203dc90640bb81063a8c00c8ea501fa3a4c74f80f7099602ec22e843c81073a8c00c8ea501fa3a4c74f80f7004e01b400886150c5a3a3c15a80830fae1f6c8c78797049e08441098e8d00a200ec05dc3d907c23a6474e844d11b5020e0418e9100323a9407e8e930c5a3a3c15a86151d3e03dc2d78e8b03420b7c743827f017603ec74640bb80a24852041c0191d4a03f4749862d1d1e0ad430a80f70b5e3a2c80d918f0fae068474381d1029a26ea034d18f0fae) (ReplayFast.packedGroup 6 0x3ec384417d871a0bf469841738dbe1bfa0afc39301f6315a0abc37d16050556333823510c6428c184860282a71b6c7f441518cf2349a0a6ceab23a5052e2c48b1682530d2482b41238d9a0c0417f84011d09045e0859192822b13442d38b34821f0e6c8ec8d1081ff102c8e540fd8c7a1b748ba40fb87820efc6cd873881f3429c45987f30fda40141ad406f898a01ba07bc1af036a07bc2b940eb81d62aac6db80eb07e22a6a075c8e71b6d039e09c81311471037e08180b281bb163c75f40cf8956165c8ad84a2818f0ddc33891ce818b23744b940b983c606c2050c5950b3a028405c80c5018e119c29a8c78818f167405080c50a1a143c2ca85990a6a320c29b8533149e303426980c720c61dd40988f40818f320c52781fd181a033c0638774819f320c52781fd1f45031e07280d520da120401b80251e363e747cf81b1015e02142228e0e818b14d461e40b98dca02862ca85070b3a16642be87230142320461d8c770a6e29340fe80b910b2216c29988630f42224c605901921562e7464680c5179e04c446b40c585fa21ec69a85e7133a322205ccfff0a66302a050c5950a1a16742cc872d014231ac05c8c250a6e28cc0fe853317c20314381889111321e8440190930ab215f409881c4818b190c0628c328173165423380cf018d028605080b90a6614dc51540b98b3a02e4067c57d0cc220aa05cc53317c102862ca889b0a1a143c2ce85990afa1c8c39680a1185a033c32f8c3318c2031462c86fd11321e544018537146607f48949171026217741798b7102e6364422780b91e69033e2ce850d0afa033c61986431cb5033e2ce8595184a15f439680c50efe1bfc40086a10dbe31642b18b710bde069c43d8bb0818b190430585ef186d02862ca889b0afa198406284d3014236140fe80c78a6e290a062c59915ad02862ca889b0a1a15f439684d3018a028432185e70c162b7a050c4d3018a1904330899b0cc2023c0508d850ef634dc0fd81bb0f9a215c32985a3057e1a043d589250639031633080c5092e031c35086fe818f19846c281bb189103163308864818319a43328b3080a3014404440bd83ea098a05dd1c9240902e61f48480810719bc81340818cbe37d203fd0791ab60e3408f8dbd068d01f63388f2a80f31a9481640778d421a742c78d1e80e719dc15282af0e620dd47e084a680e312ac253806f87b6456a022c58f008901a63a691ee80cf19c434d40458266347a021c0371155010604e84c51b31001e0038ee71db20a04772403f8e5e0efa01ec2ed077d00a617b865f046a47b4132921b1c8d00662c781391f12141200bc6750c210056132835880270de47ae40118d9a1afc19f400f85b23672004c11d0361001e0038fd3050e3ed2003c28d05063eca002c21d1b7209047b08c608007003c18880151d1e00247438003003200148fe8e8d127e0fea002c00700260012007c0091d0e001c70680131d1605bc001801901d6004400b8e9305660adc0078e911d2e3a6c751844b010236843b588771d11005e00a8e8f000600247438019002e3a5c0148e91127e3a3410e803e8053005c74b80151d1e002474380071c1a004c745816f003203ac00882251b423a24437803d00863a3414c823e802f006474f80151d1e002474380071c1a004c745816f0006032406280eb058a092c75280790ed6005c2ab40159d2a000c1608e97056a120a009c0030032042c74982b71d2e0acc74882b91d4a0ad474780c9000e3834009855b0ed5004e00c810b1d26003c74d8003056e3a5c15a8e8f11723802007c003056e3a5c1598e9105723a9415a8e8f08b61d22002c10d0031000e0018e9f12823a6c2598eb28007003c0048e87000e38340148019000a002474381d71d12003c0018e8f002a004c74980eb000e38340088da11d22274c7004005801e000c747801500123a1c00c80eb000e383403290d1000a010c7cb8e8d0622011200ac0110126024400a4003801e001c70680091d0e000c014ce9502de0f8a00ace891b423a42001c01901d600547498077003203ac0038e0d00f201040018028808300640048e8703a23a2c6c481df1d4203ac0038e0d01022da406e4029802a3a4c0048e87000e40ac70640158f16003a009c0091d0e00640858e8b03a203ac0038e0d00ca408a007c01901d6001c706806500123a1c74b81dd0026455c8c79137001e3a3c18c8029002a3ba2007c00f000e383402080431d1a011610e801901a6095a020c00f00123a1c74b81dd000e3834032801901d6004c0c4876b002201fc8688e751d1601046c4402986320932009c00f00123a1c74b80131d1e0c6447b4013924e003e74b80131d1e00a474f800f00060c440048e8700821dac8938ee88083001c706801901d6045403e402980123a1c0ee801901d6001c706806503121dac74f80290082048c749404180123a1c0ee80071c1a006407580cf019a00446618cc11d2a0c9c19880411d1a010c08a81bc808308741ef40298032001c706810b0081004e00c80091d0e092474b80eb002201fc37c8829068e3a2417e81ae801300240098e8e801327740048019000e38340098e8f01be1bd401440139096004c8848e9f000e383422484b1141610b2014c013221200640048e9f01a6001c7068cc31982037c30a8eff0a523a6c757916c8027006400480071c1a)) (q (ReplayFast.packedGroup 6 0x1082314c2f10c5118ae178810f854a043a314c2cb0b4e403a2b6c56d03620c1463340bb8b6a02ea215c1050165007600e842a88bb007422e444f803a113a0afc01d02bd093600e824c85ab007416a43e3803a0f8a06cc01d01b1003e00e800e83af00740eb40fb803a03ea0dbc01d036d048e00e8122808300740204627803a2342312c01d235d043e00e810e8c3b00748ca4619803a23e230bc01d212d17e600e8cf28bbb007468c45d5803a47ca2d8c01d234916be00e8d04873700741cd45ab803a40222d3c01d1a21168e00e90ce8b0300748714569803a2d422adc01d210113e600e88fe8803007441243e7803a10021a2c01d16b90cd600e8d8285cf0074173431d803a334a170c01d12f50b2e00e908483a3007482740e9803a03a201dc01d007502061a280810dce0844369871305c2165c27885c505f239fc377831d0af60b2c805847d03a214bc01b8543066a0f9a170c2e106890c760f681af09f20c72040c345010213762cb82e18b8a156a040c01d14fe0d1426182e113122f9c5e98bed0cca16443bd8beb0de2171415282f91d921bbc33c82f117d2155c040863d0e5a1cc41328b0685c30d142c782e10b8a1bbc26185590eba224c2b484dd181212542ae45699bae2a722adc6ef0aad1566332865f17b9155e37883068a5b326c2bb452b8cee419a294c5c513ad149e33b8fda868b2a5453f8345152d076600e88c90cde1704173869703b23442168cbfd23be2d8213ec27d1ed20b4439c450f8a1e02b2290c46517e5143e01290508a0f199c32f8b108993130c3ae91a9112616846eb84c889ef18f454e448388ce120a261c70b09861c3460544df882e3b1c28944dd97da405460244c38e1e130c3868bf4898717146c984c28177315c35986c107261cec1b98e51101606b40d585930ae602ec337856889b3435c4d144c98dde2e9a261c7110e1a2ea200ec4c30a7e0072261c4d90a62241c261891f09f6132226cc01d0a66241c4868587098622fc36c891e89a31a743538764899337cc79d89068987150400e44bf8cde109a25ec6df22e112e609a8fac896f19846e044b582de05ac64944b38b2a3502258c3dd1a7512be387914286f70bd41bd44ad85ea1c3c82a44a58b0a378224ec86110d645ec3e887e70051057e1b9839319d6057a24bc209078d12565508add0c7e2b8a161c2c31d063cbc809448d8dba1b7c53b41c78d9a1b0c36486cf0c6e3dfc0e342df85a20b7a161c8ef058639f2244c7e506161aa43578f86843b17cc10e860c87530ea48ec410f821e0e6c653448393ca11fe43a9028807f00fc34a4473872e0f020dfc473037e06ec78d4473800606e4767429d853a356a22fc7270d25117604c8ede83833bac0e08f98861b107c20d86731ead07560ea81390619116e1ba8368889f1c5436884f909ee00ea21cc63b008d0aee77581c11e5909b6385871117a106260c88188842f085c15d826c885f163c09c8d4a885b131c23e442b813638f2214ceab0df9109e36b88a488430e4c20ec37306d10fee01682a887f308d466343e98b222f620f2c1f103ca0f021f3c1f102cd03f611a80fc87c700fc89983c687bf166c1ecc69b094e041418bc4a7062e12821ebc3d7186219a45a043d78cce199458e43cf9fb22d043318c86879b199c1e5c66514ad0ebe11891c48747049419c438b908227221c4c1fd2121049e0da90db1f4e049c01b80e5087a14ba038c7310e5e01c21c3c1ef21b50dee36f903086e345cc8d5431b8a66050a092c1b5024e00dc37c812521b63e9c07281ef207207b418d843c81f3169407c43398d9a3d4a07cc1a70b0a03e206cc0d911fe0ce21abc13916a50d1609c8330867741dc0a343398df2446447c43319f122722196c13123ed0116098858f008a1abc82a432b9e3e392c7a843298d9a060a18ec7770bf206ba18dc72b0e4a12241a34319a0b62ae218ad17717690c4e8dd8512861b2104186430989e217146f486f10e123f740f68776860f0b944d143039c4616cc64f85e485cb147c6568d1485c7416c62a42e1a0b6301216fc6c30d761b243678e0685b317346c540f781ee15e2092c12503690b5609d813d00750b3e675908a859b1604246407f860201fa165c3e91b510b0e2238420857b1b5c32542b98e161b8a15bc58f1a1d061e04e8186856b1674803426b85da09aa159c6f5087109be338826e8563166c75842a98b2a345a152c6f123e90a7e1d18c7a80db01b48a3428d8ce2430a141c58f1e410a062c78d5284f30ddc88b42758cce391a138c7151a9d09be1bb90c684bf0dcc63f425b8b02125212ac5811ac5094e17f8c6884a3190c56c424f82063322126c05b213d016602c83db093a1072125c3af0e6509262b7905084533c947fb42279e22424a112c2591b7217cc306421b85e2354210cc2f10d3508462e48bf8840b1ba47c68f771eae0b5c72042018fde0d241e9904683ff16140d38eec83ef17bc69941f582661d920f1c6771a25003e5c4800f10d90776263886c83b7166c2f241d9815611d20ebc5c10b7e42143a38d11041a0f1201ec3770079075609c916683a7086c1f68dd71122458c44741d18da61bac4d441cf82420c1a0e2c669240106f62058e84836f47c434d41a980ba484a0d0d20b1929050602e85110281066617b830c831314440a1418386820d0c16a80be81f7) (q (ReplayFast.packedGroup 6 0xfb403e8b191136065c35086db1b922b02159c1970db62b0456b8a03159a0e2454841979cc2130208bc059083201f437b8459022e0bf41c690791ab606ac3a684350bd21d3c7ea411780b213c420c845901e6009c0cb851f0b86171c165869b0e5a0f6419982b3022d0cce19985ca87b322b48aa83bf064e172a0cbc05909e2106422c80f30dee40e429782e5035e1cb4907869307b61a1423e40598dee016425983d90cde065c5b986c70d961b3c32943d980fa01642598b1923be14cc29086db0e160a74129c2fd071a01a202cc07d00b2124403782530cde16741ec42538a6614c4129449180b201f4299850d092219bc201869b0d260bc4342915b062d124603e91df0a421b6c38591bb1632094c2f28207036241e414ecce50d1a190c4fd912b1511094e03e8b1923be14842ac8e6080b314cc8ef85210dee1c54276859500b2168428d829b0cf2349c34c86350c621a4c25f85f5053a46ec08bcebb01ed01662ca87150dae23841fd80590bca081c64f81172375016615483db00b213b488a86f704a61244805847d0a5e1a14817425385520f6c38a86d709da094c37b80270cde104c34984f9089e00ec3118f5489230aa4276807d0482477c29086f708fa2c6480586850a5e18d419786db0e163fbc7328ce51526162424888f11da501a683c8d5b1f4e01a2300c2cb0d35130656b8a0309822b7a2ffc6d70e2a13b436845fd89b611c22e5c5cb0d3117de2b987290da117a601386331a4e1a642fb836905ce321219bc6cf066e14ba2e5d19906be16b6393869a8ab32694321867c8a432a8c3218ade822f19bc685811703b513a636d857f0b4a305a21ac685086a18d2260c58b098113264eb84cd1c691306098882b0bfa3fa224ec2fd071a3ec483c435d8e2226ba190c70b0e1a3222189c70d178d077e2c7859117a5066676a875d1a8e421c2ff8198834729ac1ae81df03450b461bb84be842f169417a86df22360b4445788b30bfa387a0efd1d31122223c3f981df06fa46f414781a706261b620efc1df174907fe88d8d4506f207e48cd41df83be031c32241df8cfe3ee45d441a386ba29ac36f91d31122223c3f987e9093a0df417d8d591eba1d9c190881906b2068c0ff84c103be163c2c58be483bf077c36f84c30ec626bc32f82170f8244dc8c181690a9d13063f9835909862f9c7628649180507fe8e988910fe60d6440c81a7033a0bec44787e90dbe0df41908d591eba13043b381df0b42174c26481ff0b2634520ffc6df098607fc3b189af0cbe085c2d687a90f891326851917717cd1276535835d23a622448519177173d0fe612a8d45037227221aec00915450c4e1be91d311221fcc0a68cef12ea08c41898b0886b7197c8af431384c209aa147c37d203a45ec40785a1051e46f2168c5a50e850a3e0ce88e08423069c2c2821084d304e48184211914245ec40c41ff8b1e16145f141d385fa07cc0f780c381860d1a040cfa7068d002604085350011012e1c983730de6275c0258e348013002455040e185e21a5a014c5950af1002604086d700520dcc1c9807d00121bcc4eb8e3520f2012e1b38d5a801300a40408b4306e61ba41c9826300fa002454d867d09861d744498dd7051e012a004cb430dae166405d825f01c21ad40d88009062503861c983730e2617048f3873b19320f0a025c4c323ba2d92014c35b0052141c1ad80290e2602041bb84bf0ab100a61ad84c30c5e012c070831113ae172c0e9858b11421dec3ae917b06fe421c0ff82110b8a00a45fa421193ae171458441ff8622074c2c58969174208440ff41d397462c2c1688bff0bd218f411a849d0c050386025862f06b602040e9826901c2162c07e84c316be2bb42768595101103865f780e116c109a62618b4f0d0236320ffcba3143e07f426441d38102031c3388ba103a6148207ec4c31b19038607080fc80970d6c2618a7f07f20e644eb8e3504c6168433c85cb034e1614450877b03fe210c8bd87b10d561abc2b0835d012a012c4958c07046a355a025c6ab125e2c445878269109218f430084e90096180a2e5c39913ae19c44f481b723350fe653f835b0986172c0d3858507f222848bd91bd06f2098c84e828f898628b458740fd85f62c2c11a80fd051e206a1fcc4c307f22bb207ecb0b01fa2ff22e5ca7f01021b5c389867106ee4604213857d034e0bb41bb86710986228467f917b04c21cf48b7435b86b6172c372cb0d0cc6300a2e5c71301020d6c32e83770dc90d6e5d2898d098618bc5fd835b161a162c450917b0e921d2c5f882111b1a2d8a108c6f313ae0d2410885cb059616c23a5c1a723da300a3a4cbfb0b1620ac513435b85ee020436b87130986031c338837705da46045f884270afa069c4508cff22f609841ad873d84d60aac1bc904502060f0a374c65d01021c4c21385590102197438986e5884e2f643308c028dc7162c37f41d38bd21b740e941d98b7e076236cc1a717e11b063788cfa8d4b09947d7468d8b0a16445ea40e1833a0382340c58b174519fe2c28ba08cfb16442c58bd68aaf17142ab46538b3a1b5c3688f8f0a121282327c5cd01d1192e1cc808d073519165a78cef15f518be29880808c53170431491210b4d02060408421872639341b986f1054a364c65391d9059617141e183931c9a0dcc0db807d0e4e097c1b381b1060a) (ReplayFast.packedGroup 6 0x17cc2ee824d007e0a542898379071a15f407c819889230acc7b5849088e70014014866d00fa11ca202c6cd080906663858a93153a2a7c0cc8a9681f319041998a8b01f22b1a249c0270c26183420b85dc89231b54309860d0a121b1436686bf030511ce1a48397079b1b341e6443780a24454309433f93e219044fe403f867e096483982e9007d10d6336821d20e6313411f44158be60d1c8398db90d29101635f82b28807101474243fb876235421edc0cf1f8e128a1e6cf6b0c19088e11186fb005219b4013854f082234fc8e5860b00b61b142ee866d084e0ddc66843418c9a3542159c34305660d0216ac02721fa104469f860b0be60b52111c029000a088a1cbd0b7043a415a19bc2c923850cce3208ad086274394551422384461054202834902ba19b401384f90c32415c159c21d2165088e1a4866d2396182c11181eb8d9a42da002c6fb005231846e5805f0bde1bdc33686d5004e0524002854f21fa13ac30b8f65072e1802002cdcb06921bdc0138c6100be18946a8807d000905465b9866f02a20f7a0ccc66108ce420a0c3cb730cde140c1ef41819aaa34f20a8c6791bf9051e8d18692822f164c39940cb8cc23392062c2e70d3501c66de8daf054d00a601480cb022e01c40628d5b20f200a403e874f05fa1c5c0a384cd098e132c7aa86f9036213c42fb414780fa356c1699079004e0b2c2d6804b0d1d01c60148059189a1a6434982f10cde02cc2998070822f00a4062838d1ab636f417e907903d6214a038c0291c6a03cc3858c4d018a356c6de81170286080c5678aab146e01c48e980030cd222442498b25107234ba08bc2fd071a35e2079c11715bd031601480c5019714e402c40c5818a00a403e839906f2051c0a88679019603cc0c340df8e220c4a062c0c5019700a42998058818b00a40a38151004e01f406286890752275c16585a10b8a342c45683c3091e2cfc3ba80df1632050c10181f9146e2aac24380cb11e2037462540f3822e1c2c0c040c5805201f40a381510cf2009c10180c5146e2b7c68591d305d20bc4448888f2146407407991cd0b1606640748cb11f4a31020ccc66f01ca35ba0c0c63d1fae045c0c08abb151627f42c3813503310a762748ac6840718f482d8aba818b03141e68aab0cd2416c59241879eba2b7a0c0c63d0cce29820acc4eb0a5d05460148e350d2619bc02c90ef0cba14cc03841478052150402c41178c7a2b92079c8f11fae47145e140c5a09201c4730869d0d5244a45014071a09239840c3405984a213dc1288a9a805300a429e8029069201641ca839701e610ec02c80c500520d241ca839701e61a14349866f209219741bc91df053a148441185a10dee3d6202cc07d23be00a41a486f7004e016417882b321de03140a3820b07821cbc398854d1a4e179429084cd0b4207442db8151022e01c20a8c07d1632115c0a841478dee00a41a4807d056603148ef90ef00b20bc417486fb004e0a740c0852101d2080c0ac83c106660d04885833d0e5e1cc433c862d06020cdc86681470956156458c8d3d0b42054219bc1590db61bec0cd8d3d009a090c2d085c709561cfc3f08b190ed10ace1b98c26853b1504014418180520d243428d2707821bdc0c090f5029103ce01382cb01d222b424b40c58a6e00a202cc8ad077d00a6014814300b100a62988059028600a46ad838d05fa1bdc03e82530e9a0fec034c51f068d00a60148059028619bc34986850d360bc4034839700fa009c2ce80c5219a12aa062c59d0dae1bdc02e850b08063d9427c8bc106be0cfa014c05923be43bc095807d163203cc29086db00521c04448889310720f6c32180eb159e34bc55c402981e600a48ef85210db601f407290ef00b22c64021829d08fa13b42ca80c481e70164014913b086e14cc23080f3056500a602c802902850526342843b0c6100a6275807d00b20cdc8ef85210db62c648778149008610d475d847300521742239c5c3053910d602c814900fa0cdc8ef85210db62c6487788e105390f6e5c6875c866f0c6c02c42b3a07646d42304069804e0b2c34380e880b301a4337802700fa37b434d869305e21a1407480590b36081c2f285b708ea045e337850f07bd0166034866f1bda1a6c17880270d261a14074807d00b241e40d5825280b3016437d854f00d219bc6f6869b05e2009c349868501d20e5c37b843702ca455408b81e9077a0cdc1a0411780d219bc34d82f100b21a4c3428ded004e03a41cb8437022e477c33c8b3f0566168414d8ac115ae280c09c8d1d21250f6632f8a628567045c0b28f551209045e27885c7207101a603e811705660bf41c683d90b6601a21ecc02d1946094a159c2b323be43bc08b807d163214e429086db053905463be882311660de42eb815107810e2610383c10e621792181c0270d322e0416582070bc90ace08b8593194616cc8058f550605045e02c91df022e01f412987e116320aca199c0271a4e11cc2d54197995a483a08bc07d163201648ef86fb004e153c21b84f1022e168428f85c30b8e0b2c34c83d90cf20e34877829b030f2b0456b81391a35045e37d805909e2153c21b871500fa1bdc08b82fd1ab600b42fb874d0e9e18d208bc6fb00b213c437b854f086e14bc81c8f55022e118417281af0e5a483c34d81870d25045e02c84190a7201648ef81170fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x52407e82032092048e0028b9902462ba2101c0cb0cde342c6b7869301e6131c1f440fd800a05245cc80fd209239840918aaf0cd2298a07ec00502922e64065866f1a1635bc34982f1098e0c5c1f4857d0a8203f48b8820313f50a7602b829c884f3f5c56743e981fe102c8f184a285672c6415943978b1e164460d43918b1e162c5ba4341876a1a6219fc5910b162aa208dc20702350b1e1638af30cbe2bd2163c6630cce2e4a07ec19101fa389416343339f7e2c943318c508293032c8ce814885f7163c2c88b6683bf198c55741498196077c0a4858f0b1629642a28a5c8293032c0a48cef0b1e162c55c8545159d0b562c7858b156d052606580050b1e162c0a4854514e5077e0ef82d507b2297a16ac6630cce2b6a163c00514a10ace0028e6119ca1b7c53e41df83463634388870d03222a341c982628347032c00281a3105627b20d1d05b0a9205220c8c70b058d05260028a6e81fb001453c40cb81960d040a481a30322077c5498a9f0cc2164407e82b283bf19c416a833f097a0aca0d1c1a303be16440658a9283bf068c0ef80cb03da03f20efc0cb0565068e0d181df0dba0e420d1c1df0c7a032c2618341000a1bec0d182fb16c62d0c1f48d8c83bf032c0a4833317b616440028b6503be03f2199c0050292032c1998b650dbe0e42199cb0f16ca33bc60040cb8c820d040a48005019606441cb8ae114ee2ab438686df0cc2164467240cb829201642138641000a0ccc5708a77155a162c38686df0195109e32080051a7e04ac7138a76872f19b42088d0b2086478c5a241238e02048c44843918682104469f812b072d0d060a4905b1ac1096e2c781391ae9064602c814980fa05240c841ed83da2c143308b1083db198c3348bdc8323096c0c881ed000a1bec0d18b4306821644549434189862a6c5168a5485f7141c37242db8cee109a0f7c1ef0ad904be0978dd11ce2113473c42b19cca399c2258ff684b701f412d42918a6e0d4212dc25b029307b463084171b96009c33685ef0dae001437a84eb1aa205248fe864d18863dac66884350c4d09ee27585950ae615e42ff85c70eed096e32181ed04b61b7c52f8adb0e1a198c6c691710b1627ec2a38ace84b7190c2394223971216ec158839a83db01f412d822303da096c6e59141000a09ec1188ac1068229bc55e8a5915061b6c1be80150cc6099417d87f70ff611ac6da837f116e15f4148874108460b6c33c913c8447372c630805f0bde19b436a8ddd06e6334490a8f6b2176208420e8223072232ca0f6c07d04b6372c630866d0926017c1b987170daa009c66892151ed6189c1b7841d09e207b435a449384b631841f69141000a124c12d8dcb04622f12249d0ef14f22944331858f0272351a03dc07b054d0ace0028a6a84b70acc0048643000a1194341901f0cba19bc17c87e11f2a36345bb8b9317162dac12d8b82881f1b7c207449185ea15aa159c07d056511ce0028a74882b389c5cb42b38a421b6c38582b30c86064455c8adb14be0bd4331856a881f0bd476642b383222a6c54a8a55153e2e6c5164191800a29ac3218a748317062c0c883c083331b543048198805336f41594005800a00a4013840587520a941d3821b01d10e9e1d3868b1e1d0fee208920887bf1714657439799c6472a189c3f10b1a1fd2163c70d15d10ace12c82c9054d01b636e8b46800b001429c806c852b16e46b741938cda1a6c010840f07f611842a68192849b164c08d406d800a14c4036411d98e6179208dc5b70bc9030e08d811d0185077e6038663161d048e386877d240e198c52b406d80fa00a4002866d0566061c0368039052901b6014866d000a09340ae82b3030e1a4c189812307da088c7538ca303be474c448870b00da3982091c005005219b4349824d056637b4189815d168a2df46b781870462131c6ad8ca303be048a14ac025047e43ea0efc1df0b1e190460a424d8052001433682b306261a4c126889f0cda35bc0c385b90961093637c866d0c162d14202824d05290ace6e590bb1b9619b434d91e318c2017c37c85ef02921b5401382230b0233141ef406d80da23cc3318a3a843b09dc1638e528247054c7308b13029a04d45d68a0680db20e43be8505162500161cb821d00520014159841508661be4336807d1aa21a4c66890bb1b72064c2638123086a14640364415805219b41fd80e501aa009c21981d11ea90f9e12c90730ae101b636a802720a601b41f3846087f719b401386131c860f9a159c029043a10e2091c027024619b420a83fb056510e63368d6e872f00a410e8005069219b40138123072d0876014800500fa19b44af840f1b961bdc11f821d127910d626d8d50853b02b48f190ea844719b47428a210c19066628486d081f33aec016407ba08a0aaa01fc4f91b210016014866d08e610dc002831304461bec36a854f21fa13ac37c803f01f2093420a885d02ca058c0cc850d0c123774172843900f5066625985130afa0a740cc86410666134c556429d8332190414e8332882b009c14a8e8500be13e421a8346852b19b43668414849b0de41d887df1eb903e633686d50c26183428686c517821a6a01fc6f909d600a433690fd0daa009c03e849102c6147c2918493007e143402f86091bba0b9421a855b0c7617f201fc0290cda43f4013849300fa3dac36a860b0d8a) (ReplayFast.packedGroup 6 0x5740cd423986ee0abc12783c681f70e6437980fa838b0bf41c690791f4e214a00dc3d10036115c00d82391626004c76a8ac10cda086c73581c487a309bc17dc21b19922d1211cc01b1de60bec8064213827207e64ef8fa10df9077e0098e5a838b100c72c80ca825b04e4781401b837a004c6e5848d0dfa224400d81de80932a4c9038a9e803707140638531067e006c0248fc3154d012600d8013038a125c29881f90c51006e6e5848d00261bf444787e905ea0c9444890a3038a09fc2fd8dc32132012411c8aad025a313448186fd112e1efc33c8aaf0bda3e6c310861f07a2084c00d4239838a125c3308a9f03f3004c6e5848d0dfa2244851812d1bb242646e1804905ea2264401888f0fd209fc2fd906b03f207ec8cd83791a9a1d9c109823910ce1eb224bc531002629cc55486df0dfa22449038ad2838b004c6e5848d0dfa22440e28a57240e298a0e2c0131b96123437e8891038a077e536920714f1071629880131b96123437e8891038a428c6e1812b100a19b419f8e5b0c521c3c388870d03be0fb42b4849b154e125c540449b89a6126a2b4c7110e1e2b0c543849786e6473a0efc4b3159107162b481c5092e298a0e2c719038a077a2b4d0b914b9081e10385688c5744540458c91020e140c1e34629898619f472d44998b221262313c5910f9d17d60408f66802b29c45648acd14b600545424007800e17722aecdbd1d7902ce059907b0be900ae159855d162600ac58a86611665189658f8e5a8a0b0f9c1a344cd899a28321e5c6db0e16211437f88910c4a26bc1e543e587ca2eb4282462594be19a45554461825e118400440078136001a311cb3b0cbe2ce2227c5dd089d185e33588fc800f009c04b80068c0325ac3004603975e119c5df4007800e4632300c7310e5e1d5425545ff80261c0a2fcc6f31bf20d1a226c2931cb5089e4fd8227159d0a8e1328db502ea113202bc057054517de0958d3e8beb10ac34b45e98cda39ac06745d781ca06ba2aecb130cd2198c0158c2089ef162c27b44a189e23f72051cb2b01463062181cb490aba2d02123c3d5048e1ce20f3c1e70e1101562558055015a128406a8fd085671bfc37e82b30b1e0c0c44843a3a0b214cc1d145d58d3e400a2e8c58f0b0a2c822e5c0c1183d038e0718b788af330245ef846717ed06ee0dd85791c5d16c634786968b5f193434d408580a602122d5c5ab18a60fc41fa8c308b570fcc1fa8c188b0f252c132898289a315d42bd872d1f8e1e0203bc4d100ed045e38a81168b0316142c58c1c8917163c4d644418e222f221d5c7230e2a1c840238f6508810cae06883aa83770cac0b8816f1df1000e18f8e11088a3adc001858103763c02243c48709163cd22c0cf15088a3c5a2bcce4b1c7115c633685f30c2115b62cc9064883b0ba41d88277083915a610685a684531064114455b943628645028a1d0cc63b52204c991130e25a44998409131515667d48edd050e3f1223fcfe71fca111472f444189561dd2107c0d301c6083a14cc2991c610b0e23f8f92825f04bc16142b185621562114c229088238dc73345599cd23ff42248ff8888339542208e628a93069c0d9403f8bba00fa0ecc1d90bc90c0e90383028a8b16442c28b148a43218c43989e51dfa40a2254c58f0b0a310203bc0770dfd04f62c78b7e827712a47398d33027604f42ee45198cbe19845b5450f82722ca2285d1771579142638881728a0f00b427891d684d31b7c13442bf8cc6396a156c671055908566a1902919ba0afc10a42df8d863da416f87388a0b198457e45038e621cbc8a744f78b0a318a00dc01b0471109e386842689df13b485088e0899b198c3308a0884d30bd413444c18bde0af2258d0510059125e3308a56892b162c72d44938b9e193a239c4451cd111662c48172884f198c90043e5975a2c021cfc3490b610b6616c83e48237164c08d40e18cde03820e9c39f03a5100e1c9864a83b316d40ec405980b2125203cc69d00f110061b0840085b31bc416c436781aa109a1b0c5f108050b7e1b082de856b13bc15a436586ca0d9a226c70d1a0d0a7e071829e851b0ddc14642258592089203cc71900f1112e3bc85f8886b1c44663442781b617521f4cceb0b5d0f8e0988a16874b43bc72d43898b162bc20fac0130e221a74353870d176e07d451142a3854635721a0c12b09650c0e2c28c0e8567163c82042038ad20f020ebc59116d5071e2c88a2e802701f400941bd881a2d120d5c6df0dba2e420d1c1ab034615dc36790e8834706ac2bc407b86ee19c403d41938d76071a0c3c4590a5d032e8ec85a7194d004e00980cb004e052610d810e82471c443868a8c819f19b407f840b037a342c8f185f1019d03ce1d291d8819703cc06580130292001437d854d06a2048a0a4ce6b0b7e1a24396873b06821792091c02702461cbc1f18691059617041814123804e1a6c34982f10596075c1cd838881fb1d1c31440f3829203cc58c84270b16068c36f8ce50e1a2b8431e8ada81e7004c68580270c55004e06580fd0a8a05240c38013072e048a009c0cb029203f4079866d0d2635bc2658193000a354433686931ade153426384cd20f619e436a86fb06a247a48888435023a1cc42f18013078103ce0a480f301fa032c2a2814901fa061c22b870b056503f6065853301f9068e58c81a281fb)) (q (ReplayFast.packedGroup 6 0xbb403d4061860a030a025c04b20f1006e009807d00c20044057801b0166477c58c807f067e048c8f091dd14c101fe8ef89d71c6a1bcc1b98e151ab641e40e9807f0b4e0d943e381b10e520f7a059c0611252006e00d80af00c200440598b19067e4784529850914a1039e17a82f714d102be0308011015e039c4eb85a10732477c489822704020e7a073c011015e269403080b316322a242848a7481671bec1c98e4d06e61bc4152810f01e6057c165835104120f0a057c0611252006e030901f0a62004437d853d0a720d4420c801a814f2c9c448888f07da458a030c07d00c10266069832b078501a617687df06b501860308069013200148f08a6680f301e42ea86fe813301a403080050202295c33291a080d3004456f80610022001442288910e16039c58c8531013101860098061002201a458c80af02021c2c52e8a5708b22942034c0a7015d0186008806100d202ba030c54701662b045338adf156629f41fb80611c0a181a073caab157216341e540b388ae0f2a057ca6723c22b7a053cacf155616241e54099934a1df2034cb19108a2244851806902aa27ac6ec8a5080d3211444890a31daa075c6ec81c680c3299c8528ade807b482c279402b813202742bb401b80b203ac7fa401782c6060a008c007037a029c0088d510762006c1c68395002619b417d82ed1f6e00aa008c007037a0184824801b0daa029c00885ef1eae476c32e801703ea077a008c01b0022275c379866d1822390c36683e700d1004605380612092006c00986d50cda304417d8e4300221b34137803d083a0a2a053c541000d00463368c111c860f9c008402b82862584015408185da3542030c539000d00ae4798f2c80532cdc87c40079b96001c1768029000e006c36a866d00561c4c1cc8b4518220894008850d178100ae030800705e2022c33680290036004c36a8081005600f42be80a5049631cc053403d807a0e92053c01300c2001c00d80290cda020401586d5014e0f0420b84070e4a1cc40a080af0746185c01f40af82f60b9430c403d963e1b6c01e40818cda1b541d883b7239e2cdc44d80470e6615f404080af0db61892057c03d0dfd02061db86f9010101b61a4817c80c314dc014402b86e60e346ad9079239e1d347d3833c8053001c17680af0df6153c00d8007005601b40578143005210ac36a866d1c860bc4174861104b2022c36285f10022459412583b5195a164c03040af80da00ac00d866d1c8607ac30840a787821cbc309406d8df6006c1a4854f005200ac00d860f0d7e001c1d886c50daa1b2c19b86cd068e32b42f885f30692050c1db83bd085619b4178811701160186291816300c100ae37d802b0a9e01b461f833b000e006c17882e9048609640cd83b5208d01b6015801b0df6029a01ec12702b900a6003801b1ab6321461f8570800f372c003401785fa09c4129400781ce006c003867506ee0a9c1578017073238d44eb84c907860b4c0f4831c802f005c29880290cea0ddc153803d047215c485f4029869219d41bb82af049e0a3401190c5015d005e33a86d50e2e15b433a8377055e00a435f8017218a3322003c0e70036001c0d6806d0732275c1e28531041e147c69c833d05fe0962036c6d50036039c003817f035a07e4336828b0c5611c412783c70e6209ec37c84eb078a07b405983110026071403681371c26049430785710d9a42cc0c185590a46067c23f4125824a0504485427b8df213ac172832904f506b629b80e681030bf41c68e151ab641e42ae8081035a0bf443d86f90bba0d1c451851f0551028636a860d0d8a1cca003c01b0692039c36a866d02fe07e414580070e260e9c1cc86f313ae02843988339091e006c00986d509d6470c28f83470d9a183c26f840709f2160c22640a193ae1bcc1cc83a70e261b541a484eb23860c1c28f91510c1d001e33681f90daa006c1a4828b02fe039c05083ad0672001a0f6c3d50d2d001e009806d21de006c003850302561c0c44890a3024e396c8d58bb8838b07b4314406d838a1b6c03640078e4a1b540a084170746001c60843398e6219b427682a901ee147c28e803506021412050c01b069219b40fc824f0786006c07383790cda0d2400986d5060e183c362873301421f7c4094307a22a1434238842285170dcc1c690790786012c127c20f20c616c20fcc53101cd0716877854502ba1bfa0bfc66d1e4e43820aec3e522561332093c6630cd22aba073c6fb0036039c093854f1c8642dc3668c10824f1bec073801b014f0d242a740299ab609cc33a807f06e638541c682fd0daa00a471f85f5068e113c053817f2335039e33680e700361b5430886cd0be6071409383771cde0a9a093c6d50036039c30886cd0d7e1b1436581270306058c07386110d8a1afc36a86cb00361b34093818302ba093a030c0610076000c204412783f2039c36a801b0c221b340e283490286093c35f833921b616f4093424f83f2039c36a801b0c221b340e28929028618442f885f3002602cc862808b00c200ec14582931daa26120fcc6d5049e006a0e2c373071a045c1df83730aba0712073c66d003624a48628cc904de00ae00d89290daa19b4127889b07da004c01583970a7a039c36e86fd112220e47fd40e781ce07e462d402b8db6211444888390055093e37c81170b2616cc1b983068337) (q (ReplayFast.packedGroup 6 0x2ac00e869684e707a4337859706ea1c5439984230a0e09cc150822e84e70bb435d8375055a19bc155845b01560b8434b41e98a0e0dd433785970e2a15bc23b82730e660dd435d82ed21d23d9c1b78335015607a2139c50708f211dc2b7809d06ea19bc01a8021060a112c874836f066a0b9c05582af0b2e1c542118e2c83d30dd433782ab055e4004139861c80bf257c7ab820500be23ea096c1a7103102ce176867106ee0e6426489d70de60e9c8cd81e9016604b2138ca6515ce2a3c0778cf684cf0aec7cc42659aa2193460842579a0634043994255874e03a2127c13902622892123c13113e9034e3628eef0cea0d848ed860b0816034c0bbd1e31aa1034e3928247010e099c06981770555091e38a8fc9008e17f488f80a483a707f40e941bd8b1604c46ec81fd0379090e09881fd126107ce334875c81673ae41d380b30992275c13e8247068e07cc10f919b063a09ba11ec6d50c221c84368423b946e00541964079898e3a9c23d8e8500f108e609c8be2846f165c26c8da6846707f416e41b384823604077cc6515b901d60128039046601d411c85fd004a00dc01c84630b461944267844307d501d60128233014a1c5c53f8025046600e411b823908d21c5436286bd23320ec407784db00ea0ffc235906d0ca20d5431b861b05da06cc1328b0e84731c843a9910104ad08de01283eb04671c4c38b804d010e035486083aa844f1c7c42386fe844b146c10242238462006a10bc13103fa44d2080c005020106de11e823b007506be66881ae82af055c57b410b8cda1a4c75384c71d0a3c4c085853912b5042e3368693098e37b46a8809d042e042c0db845d11c1085e6a8866d013a1a4c2c984c70bca16dc1654215940210a44f741cf8442073a0c9c2d723860d7c193819284233ca4349420b846203fc00d42038b1e27d2071c0e303622e520dfce11037e112418f4201802207e620891ca83eb39cc00841ed8b3217920f5c58713c506fe0df8f6f037e373478340178df213e400b803a83bf058c09e80d904b1076633a85f3047618420eac7150b2e149a0e9cd452136272209ec6f9027900a633686d518e61c5401440cf8cda102c07f8f810866033a0e5ccd123c9010609c8041211a272209dc13b0021071e385870f18e1071609c8c54837b42240e541ad8b162b520cfc139157d066e09c8b2a830708d47dd40fb86ee03ea0bfc23514c505f60ea89f482f727cc1fb89f482bb08d44f541418262283a09ec3012219010e02182b4826f2cf40fe8a0e825b0c7415540e18b221602064c58513ed030e2e49124814f1af479c407980723cf2034c241003501060d38254802b004c00a807900821c3432f80690dae167406180a70cee419c07086df019103860618079014e19dc034859d0dae419c00a80410bd6197c3868b2707da1bf444890a300f21674270888905ea032624a8b8e814f01a403c8b430186010432f870d23c2029c36f83891cb5029e02080c323c201a432f870d014e1b8c57f40a78bd6197c05386fc818714c4034c041018601a409b80c90cbe1c3407082d502e5038632f870d01c1032613f83530bd6197c3868079090a04b436f82f50dfa40b45938891111e08dc11983ef10e622243f48d4309c613941928757042a1f0440f846d019212ec8fc8654825b197c3868391025904de03480410cbe1c3409b4069818604f40348015158101a60618069027b020c03c4069808200540a0806881070dcc1c98ceb0e2e020c3598c5701fa1ce2061c0410cbe1c34061813d0dbe1b8c0a08ab6827b030c020865f0e1a416c070c49516e9030e03c80e10186005456080410282197c3868a6f0b1e04b2034c13d00d1050636f865f0e1a05cc7f984fd164d0386020865f0e1a038409bd1e1026e1b7c17a86e30ad62c8a09bd05b15dd038603c808d01c20a9411140e18082005432f870d23c22cb42488af88083005403c80e10cee01042ce86d720ce2e7417a83c9225214dc526404181c21c0c44880792146142c02040c38cee166c6e280c3040e3132070d1e114c501a61098b7e802b2114070801506ee01e433b8069112d038603c8015108a22443f990a3008245dc8ff823104d609841ac8abd16862a32020c37720b62dec5a180c705b62d6c2a48b84802b211444890a300f2005407081370bf6010408081271daa197c163862316660df410b40e1802a01e442288912146038409bcb43026e2114448870b1d8a1df42c591fa826f17ec16391771f7d038642288912146223c385804102020384762877d07120a3c2c58b2281c317ec1639177051e3efa020c84511221c2c0808b0115fe197c900401580f219bc2cd88c9026e19e4070869702360c5c020884511221fcc2fd8141002a12940d38819058d005639a801480830ba40168ddd0082414435d80390839050642288910fe61cd438580150b0a26bc76a865f16010106016837300821314101413780f2166c33788451122428c46685210b42076c8f0820b1269046e08d88c90b3619bc0708697062e11dc16541278b0a162c59740b1806e06c203cc01300f2006c11880b10cbe47fc5b64079802601e202dc51300b621f409f40798b22199400d823100f104963858440824729146ec8b8a80ef04e403b40f39e061a7435490308187166c0ec40b384560b7a057c59509dd01fe388821080f7) (ReplayFast.packedGroup 6 0x27dc4ff865f0bd61d7403f88f513d901fe03f82b913de138c38b82db13e9032e01689fb002a00140658a031daa037632f89fe819700b44fd801513fe197c38980050fd603cc4f582d1119d00b6001802c80c31c3c217402d805a280c4618148805b0184016853f008a27d438580cb168a27fc11880dd0d5e138c4fb817d085e0fc433189f303aa27aa06ec0dd00c20b544fa88cf0a010376016866d0196257c4fc853f0c1617c410886cb13fe27f45a286eb00c20b5446188370fe2407437085a10b4a14bc4fb84d1023e06dc55289ea819727e4385802d0a7e011437580610cda0b544fa88c307da032c36585f10bde18244fe821113fe037427f8837203a1b842d085a50a5e27dc268811f08020c4c4f940dd87da01844fa86af04b5032e336860d0462018406e89f480c314d4016c10d140205d450181771122428c085802d13da0d445e282310026015c0da86bf02bd00b6500810d02ea280c0bb88912146042c4618005036a04741d086f30022015c73984110b3a010c2f98061007600b406541b5940227bc10a8fad046204ac0fa410b8dbe1b744f689fd0bde015c43d810a82ef1c0438186df000a27b20baca010db604344fc91d3111e40740ba8011002607dc73989fd025627fc8d383710b4a27bc00e89f682eb28048e98891023b08c4851810d061e04ac08e89f3240e27fa08ec4110a6635aa086ca0120b627d2085c3af13dd03ee08981f91a7e01f4668923481f30e2c6e1405380a603e2071c6690c4d030e2cb80c280eb07bc1c340638262162c43c40498e2a01d47e54045809214ec0718a95027203ec551804909862a642a189f103a62a5c022806303aa2a4c3308a9e80c7018c52a40fb801224040a440e38a6a0122031c663153d012655080e3003608c40248a7f238a421c5498a9f0026198481a8435095e2a8c2c48a97001e2a62024caa100c62a6c36a80e3003608c454984c300922a8c54f80130cc203ec33a90670afa089a07dc01306e608c48ff8a6b1c6a33d458d40499542004c55088451122038c02440639542038c00d8231152617ec00a8009000a2a8c36d80630bd62a7a071caa100262a8407d8aa30012450454e86dd20b61bf454a8891111e2d0c2ce84112146038a07dcaa10db62114448888f214603ec54d905b152a2d0c2ce841101c729fc27080e281f72a848f0893714a9038e8e286b10462179c02b40cd9c5a06c2062c2d504262ada05dc5ed096d02d61a580fa8153198432c40a38a6a2ada050c6d51c9101e6352817521bd01be7a591150955003e76d806f223a0834007406f81ca16d405d859303ba14b202bcd330021014e00e84b0800f166c0f140038006028405440038a76014c29c806f0cda000c02b8579000e3184305812f0be20842003c06f0006028400380570a7a17942cc832d0afa1cc429c866d0d360fb483b8c3f016a01e46118c190662096c0518602816b0cb463a8c5d0662096c5e680a385e60bb407140799916119c3308d47188d015e037866d0d261a6c03c853d0142001c00185e50b320cb40a186790afa14e46458053018a02d45fb8bdf00ae0fb40518c0880f319b4865863b00f102d67a18f4108a638a202bc66d0c2601e402b848681471984196806f016a033418587e30f72126417680a2819b19843568e02816b02d416640c5865a28a45258a31148228f433089c907e202d641e85df04b5000e03e866d000639ac050805300de004405a80c50006100c5c440c585e20432001c003018a2e640378007019a0474008889b0462004c37e88912146042c187411d814207b2066c003018a2e640378011046214f4298848b00261bf471d855a818b14c433685ef019a318403780110a723b0a001c53900de004400180c518c1000e29c866d00de00440f48d5b00a614f405081cb0a6219b41ee8011016a004c1f586d519a242ec46581b504221be436886090006093c784410b856604d458940cda1ba1832029c539000e01bc050866d0b5e18345a285f100a607b420d407b85fa17d2003c5bb000e19b403d829518c2372c0378539018b14c476b407b8b7216f433680c4800f01bc29d8539019a026c03d801f006208fc0038922814f16fc2e082ca80df02842cd91450142076c2cd866d0daa042c6e5811d022e1ccc05386c70d8a1b24069823d00de08ba08ec0a103b6042c6e5859b06ee08bc336811d045a131405680250152456a08ec0a103b619b40548474821702840ed88c90b3619b40bb84a708ea131412682cb1a150286050866d0d36178c2f086d5076a04740858046814319b4349869b0bc6178405086d5023a478c80083b5008e131c7b240a19aa219b41dd85e3014109262c881f28153164c2d985e4805b02a4800401d8b2e00b400e866f209a090210fc6d51fe107a610f90608347294411a8a7481573ef456f402d8cde165c0d180ab005a11e412481e91bb909ce0778d6c82bb05744fd422f8cde129c18b822d820a43120f4c72b0d760dba0d1c0ab03d2068a115c58f042507a62b7802c834719bc00e80ab20c208b4115802d137e068c33787150d261d1c3a2836b0e561b420d1c01d015619bc23c802d20c208b43a684770d3635bc48d822d0456008c2cb87150b8e0d1408282bd061a4002055c66f045e00742cb866f233e0c5a00ec66f0b2e0dd428381e903460bb413982af054e)))) (q (q (ReplayFast.packedGroup 6 0x84429a805e8093354436a866d11ea10dc0248bc10e0a000c29a83dd0a5e435c0c74049814a0ec402441b1804a42ec87e836121f5063e0c7859e8353428c89f418f89a23f342bd404d809a09ba069c2ed06ee19d436a826b003609bc0698733093e076473741898e1e2d5a0bcc08d02eb0864087415188520f9472d414f803a006a0a4c0c9112200143be8ed50e1e2b3209eca8f151202fc52940518de20dcc6c9825f072633f414f85cf036226d4028406380c6471a09dc0631af904ce031814e823f054400d41079fea11cc7fc40d986e6232c1b440bd817a1bba025cacd009601ec004853f1595020633182f7054501ee03e807180e205240bc808c80e319b4735821b08063934087404b80e201ec0408071020e2fbc025820101b1012e038914117e61b7436a8231178a2d7c002804b01c501ee0388013020e17a400d80e1046201f403d89c50526047a03dc14900e3002409980150de60e641d391df02760ddc17680b300f619c4038413b817e296a099d05b0a663102083c0030a720022082d05b164103de82d8c4481c71bf444890a301ee0c3c2fb80e281ef1bf444890a3238a416c5d940e380261bf444890a3238a2ef49038baa81b32f8c11c917880e701cc00d40b98ea207ca056c0b9020e01340568c9104cd02b605c8107015a3e6205cc087009e022c0268f2d032a070205bc32d000a08ea056c04d031e0aea054d0bb19a203da028d0db0362008402840a385aa10d204acef5015a333408283c2811f162c0fd85a90bb5018e04785ff00c5024e1938ec0812308c409d408f9122038c04a8091018e244443987c9011e024c6a182751289024643987a10146350c048808f056e26c2051c091011e0adc4d5409591221fb40318091012a04cc05480d9016e005405189c0816f356c83c838d053238b405c8f8a815322443f987ed10e6018c05480b7002902a60488093138204f44ea8b431332409435580a8816f018c009813310e61fcc6a180b702aa41e44a28e2d017209e2099c8730fda1fcc099813d1a8602da09ec7cb12f103663f687f30122025409e87cb01b104f63f987cb12d904ce0318091012a1c5c1b981331a86270c00d8cdb097e26c2099c3730e2e018c04880951382336c4d584bf0035038e071807d00c619b40298133027a07a4008413d8daa19b46ee806300a604cc0098095011e3bc4336849f1cf62df2099c063002602540498fe280a70d8c02940e3912201f43f987cb125a000c543842712f9036666d8970816f1f2c4be40a399b626aa031c0630a762482031c0950122028c06c80e3138e018c4db8cdb109a1e9c04782b680c7036405180e300c614dc47640638146036407189c7016e26dc06c80a301c6271c04786d700c6279c03e81bd042e2594025898080c7024404a80631a41038e2a180e3026604f429a88d2827b04cc2bf8095012204f42b085630d5634842d08095012614d437589b918ae221c4b686790f961fdc3e6865b136104f60488063909a1e9c03141338272154a071c543011e236447a81bd12b1036605189d1137a14d42a18ab711be02de09a8552814702dc051854300e9028e47a8091011e028c27d82d501b207f409981c30f46421c41d8e6c81b30244047893912b9028e05188f50a6a023c0de8954816f27442c580b713ce1c2c048808f01b2252409e871f0efe0a043d387d10faa26dc0e480e3068104f64a4866313c1036605b89e70e16036406389b681b3024404782b705021e7c8bd87cb130200744cf866113c102de048808f121e036467e89810f961fdc3fc837f0f721e942c582b7039202dc4db812b0966038c36b859520ce2522071c3ed012a023c049827513b2038c208899e81b31b9c04880950b1602dc06c8543027a14d40a1818911ea315c32b81750ace159478241898a52253a09ec0d90a8602443e587f90f4a018c47a88c681b3023c0de8543118102fe00a800523c102c61c7820f1f15017637883771b260e4c2e285cf0b9a33ac14f82e7092608247c8405187d202c41b6402f80a20faa00bc05d027e00bc00b831a805f00dc0d480170042022427a8163060200dc37c86d50312036409e80a5043e02fa00bc349060200d4017803709ea00842a081a9031e1b54052821f002d065e2e2819722d105f6202817993d2477c1cc80310cda0e9c12c81790c1a1b342fc417ba0aa0bdc547417791e207f40ae41758262284a07bc47d01ed047e3868226823b0bf420e8c28821b46ac543410b8b82079c89c40f3a38a2a1a06eccf908f9032e15283a904a903260028702816b197c72e407f8266091a03ac02d0a6a02d2016c0750406280403f8a0323a62244431888f0db601d438e802d13f614cc022864313fe17ac81989e513e60fb48b180c9003a27ba03fc07500fe003c2c589f8816b080c03a407f819201d603a807f0a6a233a03aca0100ea00b44fd89f30cca088c351407f80fe00b44fd807513e6199414b8535140101fe01689fb00ea27cc33289f502f6122203ac02d13f6230c0658a0100fe280c389807513d60ddc05a81d505b627b44fb89f501ba1c3c24840758196280403f8a030dce03cc4f786d304fe0e4c847837318ae404400e8075059d03ce01689fb046a199c21a407f8e16032c500802d13f601fc4f586670e3e1f9c47a90a513d901fe38580cb140200b44fd837703aa) (q (ReplayFast.packedGroup 6 0x2260398077002a416c620407380ee022400a8b83012a318c009801f159a47fc42280730462224400d826b0fe62d0c130808c812b022403b80151706004c1bd81310a8e28fa039cb31003e2b3436d81c723fe2114371889100e60a243f98b43011b0d645dd407780ee02260438aca80ef007c566807d0026211403b8890810f14ec2a1853505aa0224043853f008a29c455a82f507ea3dd2044c5350a7e011451a8a1505ea096c1fa8047147d021e0238ac4810719b407f8c2b08160d8414e83da80ef296c5648003084e2b0a039c5cb0182199c58a405d800606b202bc139156d009e01385ac807304e45bb402780ae1acc01c80270d6e148c31b403980ae00e401386b30d760d0c1d891ee80af00e402b83bd06920cbc02e8d5f1a4a01d4394872b0e4e05bc0b58cbb031a095a02ec03900ae0cbc1a483bd0daa1b4c0028a0105da09040778d491a1a05bc0b58ca1031a33b202bc0391b8e001417686d50da6090413940398daa0bb412086d30072371c6b6801301dd00e617682f119720ba435b8027220e03a403981cd021e1b5412087290e561b4c36b872707620ef41a881690a7a150416a80450072004c6c08d251abe37540d180ab11e2062c1428383022a095c65d811101ea04ea01cc6d505da090436980ef007235ec0228453050a328201cc6d50da606ca013c6d505da00e404d8097004e377c02e8d811b5a337c00f8287242e251c4a689430cf6382201cc07700720b2c1b380571bb500e636b80390212046417687290daa1b4c120818512d61d54800806901de360405b8cec80ef00e4084810f01ca1c9c6b740738e561b4c0ad816506a2079202bc4cb08bd00e617686d50d761b4c17882410072007c08780ef013637c40f58d6680731b4c02b86d505da090436b8039140203bc6508d6d077a35240b890c880730bb402b80730daa09040028d8105da015c03986d5015632a402b8005062200e46cb82ed0daa057436d8077119a3d740f082c111ca1edc91384b9070901de33c845e80e71b4c36a82410dae0d446b680ef0346057400a840f1571015e17686d50da61b5c02b82410a8201646c080ef002a08ac55c405d85da1b5436980271bbe276c6c040578d7604a401cc2ed00ae36e416486d50dae097412c8023006a00e402e8541028a01cc6508cab02ba0cbc1de8c97096a3272039c54105da01dc002807280ef0bb436a86d301de28046b68ced02e205b41de832f1a1101ce36a8dc71b020cbc1de81bb02b9017636a86d30dae1c9c0228059083e378c65d8211088a37ba02bc3d30212008c043854120dd0156333818280a32adc89f8a86809f0c541ab403385aa396a018c5d123c212a2015c66f0b36003c8a2831d229a412a004c047006214fc28d800900663e14015812e806714fc00480310a360d3c2a58195045100c673f83b31f0500ae29a8418803f01f400f40258ce6015c2ce81f50822015200fc071006200940158735003e10fc025870f0066032405988912146010c2bf877d20b6013c1994033806601dc0098025002a06ac02780150df608ec37e889121463faa027c533003d010e47880f28067150400f40318a72007a012c0511b2617341c98e4d0b9e0b9c1b983c300561bc414f84930206329c039805d02be1bec06690d8803f01f4012801f010601a200fc025003e023401885bf0b82029c05088ad01f900c600f808d004a00c41038699076a1cea018c02503b601a2012c077003e00540d58009004a1c044498251006200ac00a8b83058e0622018c01f002a01dc8ff82f5035644a482d815d0a6e2ae2012c015159d007e49483990992001403b86fb00d2007c012803107c2227404a84a28063002401883490086153a00fc00900ee13240348929000a1bec21e80310692007c0449115009e35aa00fc009000a132403b843d0df600c41a48069003e24a471a89d707321c4c6ff84610a2a153c0c9841309f217e2018c0ad0561007e018801f0066025c04e82450036128c191841e81430b2c34c407788ca19bc3418c4d00d1017e6ec8b588057171467e80a10056275c00a805f001e02a40ce88e105aa004c00d823123fe2e4c5bb851900ed02a63788cfd014200ac4eb801500be003c38483790026006c4d280a9046247fc28c8b928057165c295802b0d721acc06185750e120e6c75682ea8153037c38f87fb002605cc8b78b588143017c0508068814b004c16382690665028633789d719fa05e202fc05f0daa14a467e854105f21b041ce80a50142165c2ab85ef061102963788de5032e1ddc16c84a081431bc436a8713007a10b202fc0a100be1b5400786fb0a9e14a467e85c509e202a4184872d014902a6067807d0d820e7417c8cfd1d4e06bc6f240a58de21b54389860b0da2073c0c340a18022017c00786fb0142102c2a740a1a396004202fc595014201c2024c59509da42ec66880a90bae02ba023c8f5008e19b403e8071044a012402f80e50871017e02380030cda051a024c0470cda01f411280710b8610e2023c5430a7e01146a880470762044a023c11311ea01f433683cd036210dc6a882f105d21b5438283bd009203ec02f8205046e02940728c13025e33640238bc1093e050c0df90d70d6a14ba052c66d00fa06c447a83cd00be08140388d6e80bf19b4108843b0a2e42f410f40498cda01f40d888f50092) (ReplayFast.packedGroup 6 0x2b52028c00115d5012e000892280870004595403780022cf2019c001169900c60008bae803f0004581401d80022a3a00dc001156100560008a648027000453d401180022afa006c00115cd001e38b82fd0099001601a8021006e077a000c01f00fa001c009800103222ba45338663084e1b8c44886df019229f2000c07d0db6006c0198001002208c482d8fe9013a2c4a000c7350036000404180448003006c39a8005108a2264401888f203a225c3da88910fda20e424280070b1600c41a98015022a023c034801d062200942748f45239a135416283850ffe489c406813307f20194000800d00d60ff422a4005800a01a2019c0070b16398200dc013002a010c53a801f15be00cc00d82311c762112021c015008600ce00a8033003e2b7a019d1d31132200c44887ed107200c40038015003a2d0c01283f9157100c600a8031063200540188a8905ee007c56f86db225214dc4fd4031800e012c028803301922244851803100fa2a342138a528063471411880308097012c048814d0462001c8e9889120b62af421380d314b1024600f905b15810146299804b00261c0c44890a304164712025d05b1505001e025809b000e032444890a300a202840868a870262471404880748143000c04d40518096026c00380c91122428c00180508097026c00380050006031400380c91122428c025801b04620c3c04ec1310a6e01d2025c04b0137001c00a8acf0136166c04e8a890e2e0dcc027409d819222448518015227e14c455c409b802a001c021c0c911222aac9038ada806300c4008400780fa005437d809b0006001c53a854d0a66010a04dc01f002a2b3c52e8a7315ae1b7c3858ce104922aa4034c0830065010e55c840f0059005603e8015019222440028155008600540648891214617ec034817f238a18e45808b430a1d010e00a80c91122218c002801f0bf63e4c05580bf0db6010c00a80c91122197c447901d10e6026c1b982fd1872094c530409b8db6010c01280150192224432f84a514a5010e00a8005019222444318f930462006c2f5865f0e1a21cc85185fb003a1b8c08f8042812f15cc012409591c2009203fc7151eb603c2027c66f009d00f603f88ce804f009c01e408d804e0682044c0271ced021e013918080c7009c6ee405f804e36ca02dc02720a5013e0138732809b009c3684049a02e2ae2019c007000600cc03e8013003e0b541158c5f157a0afc52c40398b2e0092019c00700fa19b41e680330bde004c13283eb098100ce003866d21fa1bec03e8071008a08040098211006600e41c086090522041a01cc0070cda01f4038820103d2004c1188b9900060fec305826507d61a6c01c80d9009243bc07081508073009c286824a80670bc486240078066001c00a801f009e22448518a371e76021a003c531002a001c019803907c6011400a8033000e009401c801f009e2244851812305ea1b7c00f8015009e223c3f483251132200c80e88910fda224c0c4808d0afe169488d91cd09d235140a583830bb2018c0d281b91a42157c32384e708dd00e600f8015009e224485184152356389c012801516de2e2c5ac8b4b0b4a0dcc35782f30dd9001e00a801f009e22448518007235610547138b5902a608c40a740078066001c01c801f002a013c448801d0099013e8e98908809b0054019801f21460234026888f23a5013602683e3051e0232026c05f00e900e62768595003622c402d40338a6e00e40448007009a004c052801f002a007409286df0dfa22448518feb009e07146fd8679023600ca01cc01516ee00e479d4089802a14dc29e809501122ddc01c91788113007c00a85370a7a0b8c04a84a9004a16940e38d8d0536197479f404d80d2001e0228007009a006c118801f002a02245e28b968113006c118801523a62244851828321322e2c5b58b7709a6031c2748024809b007c00a8007009a02348e980891122428c091408d972e12f4524408986ee19dc046801f002a28dc17191d31122428c41c8087139202240124095802a2e2c7798ab6811b02340638024811b474c447901d22ba4732026c0070a6e00545678027003e0054171867706ee416c5bb808d009a0092046d1d31132200c447901d03fd0226013804d8e2a4252003c015003e004c0038b9705ea1b7c8188131038a151c5244007804e004c1bb8015011219dc0038117004a0134422837b112204c485187f3025a013c2a38074809b009c1bb80890cee045c012859b20ca001c00a801316b2069c8df903504620132044c015003e0c84009801b046247fc5c981d70a32089a043cdc316ed01de203841709f101ce333875a80a70fd4022404b80fa014c83e403180263f847394025804a2b0c001807700fa01cc565801f159a012c0028089029214c4018407780fa01cc565804b003e2b340018b33020231b2003c027000d00962e980731596007c566804b00ee052416a80e100fa2d0c0938025020213da03bc0731596007c566804b0192224438e8077010e01f40128089177a2ccc1ae8c6c81131c7438580b5148d00960398acb003e2b3436d804b000a038c11880250035021e0398acb01ee198c03e810480ef012c37c82fd071a41e41b9849d1f4e0d1c03e8ec080e723d4025c077010e01cc0448b8718de311c17a808d05ea012c385856b0cbe31d2046c3f504b5))) (q (ReplayFast.packedGroup 6 0xb52008c001000a002c023800915821c2c1a58a6f05ea01f400880b914b100460028048800700040058003069e0042003c001000a002c1a78057069629cc07c80390a7e01bc00340138e361aa4353896680233c743008006801f2c6483f400d8a760002005c1130001001e000834f000a000c32b8f1d0772001c0a1803d001600041a78075000a003455b801900a6011c567400d83fa3c7c710807b1e35002e000834f000a00f403a814311ea2a1c54181fd01ce3c7c710807904b5001e29f80008007000429f80010d7a1c1c1a787250e261c5c47a8007000a050c001400781da022c7c280988007001401e84308003001403e8001000e0074001805d0186374a001c07d000e007400080b3014601f40008083004e0024028870b0119000601880030002197c006400380fa000c38e8061000e002c0078039001a198c021801f015606a44598011069a02d2008c67b0c2a01ac00386e11b3e168405b8181012d003e0038011001e007a008c00b0006003c0218041006d002e004800f0065001e0058031000a0024003801300220244248400b800a001c009800b06e61c5c02780390186009c256400b800a002c00780aa801700140058043001f198c006400b8e2e0dcc0278039000e03e400940078e2e1be417e837320f2356c434838d01260d1c0b18165238201ac00d805f002d001600380090b3a14d4002800109d6009c00580a1101201f400a400b9686001e29a8533000a01f4003800101660202003c00f000100163368533000a43f40038537168a318474280590d7e17cc06d80d501ca084434d81d102b2059c01091ea800f14cc29a80070a62001429b800b004600b46a8911506a240f446240238a6614d429b85250a46002c00281670242008c03e8035043a304428f90d7012a00b433680090a6237b434988bd197a0192011c609033200bc13280448017143429b84170cda43f40038d3f0a6614d400284eb01ae0394005852503e2058485e85dd00763044110804c80170344042802d1aa20d4401488c4800f001c29b807d0395001e2888b44800b001c0238537000e008c012840d0822101c88a804b000a019c4c7842500e6002c03f8470800b001c33684070df213ac03b803f1a6a00d40b180050a1a0f9c0448346804b001c33684eb00fa1be40038023005614c4006870d005a18442f98017004900ae668823f027e016c3918512804701f42988023002e0024048802d004b009c0068131002a198c06040078a6a001a00bc06d1ab604740588276800f001c2ce807d013a000429b802d0a6601f4012870f0b3a16642be877f1006005c01b8069018e08ca00bc0250e1e15f43ae90870a6e023c01640078a6a001c00b80090142009c03e800109d62024013812b003e029c6e940178a6214cc004807d004e001c0158037006614dc385802d002e018c7ef8071018e295a031c65d00c501c6121809f200100ae0048027000213ac3338235100e021a003c4eb0a6a14dc2898001005a0fb403886670056001c2f382350c0a21ac3f3808f826241d2015c0270012028401540718a6a01f400480330e1614c4275851307da14cc29b802d004e03140578071014e02a43ae807b0f2501c603e800900661c2c0138531006e14dc05780a71b09006e0068071011e018a007c00f0035023e38680270cba020c001808d8166352a043c0910eb9020e29e85310a76026a022c4d7008a1552040c00d0bd6197c00480510e16009c43f40078df2001a022c447008901ee229804480f3114402240738aa21202012c595004901c62c9802480d713c401240678e2a0092030c009010501660048d6e806301f4047402b90120002013c0270a6202b2013c58f0021003e1f980448013108400488f500b2009c012870f08420024379802b001e02d4006807b0002197c0338061150e007c2bf807311421abc3d78d0b006202ec39b903680c3108400486f3001a01ec000806700c20052033c06700b31084004817d0842002447a806b00b100c60348061006101ae210800905de0ddc15680ca80b310840138025027a069c05f40278b8a10844eb800980b214d400488bb0cde05d2004c059008e01c400486e7004e003c2cf808704821064383834f01d600f40a18f2302ee3c52013c0590a7e016403c80270dce00ac38982f900d6065a013c6e70e26009c06e407989ba01c629f805880d702347944061846a47143f187dd0f9a45ec17b807880b301f401580b5001a17b4035853300e2016400080b3014e3aa4030406b805602d42f6800f05aa1bc400e8081002901868e2801c80571a0c34c8263240602f415282ca801f00ac298853b00060004052807d00d208d429d800f00d6003432f80610049029629d800f004a0034233853b001a000c0008539203e21b402280a5016a19e431f82c2814b003402285fb001e21b480f8531004a19e405a863f00fa00ac0528483046a01a2015c86d0d161bc4152859b021600aa063c4d3008901960328217003900060008adc80bb000402e40c580020502061c001033d0306000817a817f000413840b78002055a05ac00115c502ce00080ee815f000409b40ad800206b2055c001033502a60008302814f00041e740a5800216aa050c00104d9027600083d68137000419640918002323a047c001186901ae0008c1880d3000458e40658002) (q (ReplayFast.packedGroup 2 0x1416a800b069e00f403e8009001e001a001cf790cde00e400140078002002c1a78005007a01f4004800d155219bc003400f8002002c1a78075000a00f4009907f00aa0f62004c001000a0b5402380091582405c1998e80801b01f4000800d00160d3c03a8135002616342428047001d00360028011001a) (ReplayFast.packedGroup 1 0x214ec000800d0016011c1a78075069600140038ab914ea000c55540078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37676 : (runProg 6 (evenMask 217) (s37676,get4 s37676 0) p37676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h64 h78 h84 h90 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37676 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3610,Z7769,(R u1 Z3 1)⟩,⟨(R Z783 u32 32),(R (R Z4766 u20 20) u84 84),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1741,Z5693,Z1741,Z1741⟩,⟨(R Z2581 u58 58),(R (R Z6684 u104 104) u116 116),(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R Z166 u20 20),Z3824,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1077,(R (R Z5104 u20 20) u84 84),Z1077,Z1077⟩,⟨(R Z1922 u117 117),(R Z5849 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2850 u56 56),(R Z6872 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4144 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z5231 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z6162 u116 116),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7060,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z579 108),Z4415,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1569,Z5481,Z1569,Z1569⟩,⟨(R u62 Z2354 62),(R Z6394 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,Z7336,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z4818,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,(R Z5728 u117 117),Z1763,Z1763⟩,⟨Z2635,Z6733,Z2635,Z2635⟩⟩,⟨⟨(R u14 Z262 14),Z3873,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1108,(R (R Z5136 u20 20) u84 84),Z1108,Z1108⟩,⟨(R Z1971 u104 104),Z5974,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2940 57),Z6898,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4183 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z5269,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6216 u104 104),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3197 126),Z7081,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u14 Z603 14),Z4552,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1592,Z5524,Z1592,Z1592⟩,⟨Z2401,Z6460,Z2401,Z2401⟩,⟨Z3452,(R Z7472 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4881,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1819,Z5762,Z1819,Z1819⟩,⟨Z2674,(R Z6777 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z3979 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1146 7),(R (R Z5156 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z6030,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z6932,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4231,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1390,Z5301,Z1390,Z1390⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6276 u104 104),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R Z3233 u64 64),(R Z7158 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z663 14),Z4627,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5565,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2437,(R Z6548 u28 28),Z2437,Z2437⟩,⟨Z3521,(R Z7550 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z87,Z3775,Z87,Z87⟩,⟨Z1023,(R (R Z5068 u20 20) u84 84),Z1023,Z1023⟩,⟨(R (R Z1867 u104 104) u116 116),Z5788,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u62 Z2780 62),Z6832,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4026,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2083,(R Z6096 u116 116),Z2083,Z2083⟩,⟨(R u57 Z3029 57),Z6973,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u107 Z532 107),Z4350,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1484,Z5447,Z1484,Z1484⟩,⟨Z2319,(R Z6344 u116 116),Z2319,Z2319⟩,⟨Z3328,(R Z7290 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z725 7),(R Z4715 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z5662,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2487 108),Z6620,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3566,Z7675,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R Z7798 u104 104),(R u1 Z7 1)⟩,⟨(R u96 Z801 96),Z4773,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1749,(R Z5703 u117 117),Z1749,Z1749⟩,⟨Z2596,(R Z6710 u116 116),Z2596,Z2596⟩⟩,⟨⟨(R Z191 u84 84),Z3835,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1083,(R (R Z5109 u20 20) u84 84),Z1083,Z1083⟩,⟨Z1928,(R Z5859 u117 117),Z1928,Z1928⟩,⟨(R u120 Z2859 120),Z6885,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4152 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5250,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2164 108),Z6174,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3124,(R Z7066 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z584,Z4476,Z584,Z584⟩,⟨(R Z1578 u32 32),Z5487,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u62 Z2362 62),(R Z6412 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3424,(R Z7356 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3677,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z4847,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z5734 u117 117),Z1788,Z1788⟩,⟨Z2656,Z6742,Z2656,Z2656⟩⟩,⟨⟨Z286,Z3877,Z286,Z286⟩,⟨Z1125,(R (R Z5141 u20 20) u84 84),Z1125,Z1125⟩,⟨Z1975,Z5988,Z1975,Z1975⟩,⟨(R u57 Z2944 57),Z6905,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z436,(R (R Z4188 u20 20) u84 84),Z436,Z436⟩,⟨Z1370,(R Z5273 u117 117),Z1370,Z1370⟩,⟨(R u107 Z2230 107),Z6232,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3205 126),(R Z7128 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z625,Z4566,Z625,Z625⟩,⟨Z1598,(R Z5528 u117 117),Z1598,Z1598⟩,⟨Z2411,(R Z6476 u104 104),Z2411,Z2411⟩,⟨Z3471,(R Z7491 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,Z4893,Z917,Z917⟩,⟨Z1825,Z5767,Z1825,Z1825⟩,⟨Z2723,Z6790,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z316 7),Z3992,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z6040,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2960 121),Z6938,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4247,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u96 Z1426 96),(R Z5308 u117 117),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u108 Z2283 108),Z6294,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R Z3258 u128 128),Z7176,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4644,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1659,Z5576,Z1659,Z1659⟩,⟨Z2441,(R Z6568 u28 28),Z2441,Z2441⟩,⟨Z3528,(R Z7613 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3782,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,(R (R Z5088 u20 20) u84 84),Z1041,Z1041⟩,⟨Z1885,Z5821,Z1885,Z1885⟩,⟨(R u62 Z2792 62),(R (R Z6846 u28 28) u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4036 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u57 Z2102 57),Z6108,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3046 121),(R Z6992 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z546,Z4376,Z546,Z546⟩,⟨Z1495,Z5456,Z1495,Z1495⟩,⟨Z2330,Z6356,Z2330,Z2330⟩,⟨Z3341,Z7299,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z740 71),Z4732,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),Z5667,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),(R Z6634 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z7698,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R Z7821 u116 116),(R u1 Z13 1)⟩,⟨Z811,Z4799,Z811,Z811⟩,⟨Z1755,Z5710,Z1755,Z1755⟩,⟨Z2611,Z6716,Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5114 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1939,Z5956,Z1939,Z1939⟩,⟨(R u120 Z2908 120),Z6889,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4167 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z5254 u117 117),Z1341,Z1341⟩,⟨(R u108 Z2177 108),Z6184,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7072 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4500 u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u96 Z1582 96),Z5494,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6428,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3430,Z7399,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,Z4857,Z864,Z864⟩,⟨Z1792,Z5741,Z1792,Z1792⟩,⟨(R Z2660 u116 116),(R Z6754 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z296,Z3881,Z296,Z296⟩,⟨Z1129,(R (R Z5146 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z6000,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6921,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4207,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1376,Z5286,Z1376,Z1376⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6244,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3209 126),(R Z7143 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4575 u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u96 Z1637 96),Z5541,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2427 u43 43),Z6492,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3498,Z7506,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z941 u20 20),(R (R Z5058 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1834,(R Z5775 u117 117),Z1834,Z1834⟩,⟨Z2738,Z6811,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z320 71),Z4010,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R (R Z5173 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2035,Z6056,Z2035,Z2035⟩,⟨(R u121 Z2964 121),Z6947,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4316,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5420,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2295,Z6308,Z2295,Z2295⟩,⟨Z3317,(R Z7200 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z710 7),Z4667,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1674 1),Z5586,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2451,(R Z6584 u104 104),Z2451,Z2451⟩,⟨Z3534,Z7636,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3801,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R (R Z5094 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1895,Z5827,Z1895,Z1895⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6856,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4123 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5215,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6120,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7025 u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z557,Z4391,Z557,Z557⟩,⟨Z1499,Z5463,Z1499,Z1499⟩,⟨Z2339,(R Z6364 u28 28),Z2339,Z2339⟩,⟨Z3357,Z7308,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4756 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,Z5681,Z1723,Z1723⟩,⟨(R u121 Z2541 121),(R Z6648 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R Z7741 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z828 1),(R Z4809 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1759,Z5715,Z1759,Z1759⟩,⟨Z2620,Z6724,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3863,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R Z5131 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1949,Z5964,Z1949,Z1949⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6893,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4172 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1358,Z5262,Z1358,Z1358⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6200,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u62 Z3181 62),Z7076,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u108 Z592 108),Z4531,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u96 Z1586 96),Z5502,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u126 Z2386 126),(R Z6444 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,(R (R Z7451 u28 28) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),Z4863,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u107 Z1805 107),(R Z5748 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2664 u116 116),(R Z6762 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3895,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R (R Z5151 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z6020,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),Z6925,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4215,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1384,Z5292,Z1384,Z1384⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6260,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3229,(R Z7150 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u14 Z653 14),Z4587,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 Z1644 96),Z5559,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u107 Z2432 107),(R Z6516 u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3505,Z7539,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R (R Z5063 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z1846 108),Z5781,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2744,Z6818,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z325 71),Z4019,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R (R Z5178 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2053 u56 56),Z6080,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3018,(R Z6957 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z525,Z4339,Z525,Z525⟩,⟨(R Z1469 u30 30),Z5425,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2310,Z6328,Z2310,Z2310⟩,⟨Z3322,(R Z7273 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z719 7),Z4687,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z5657,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6600,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3550,Z7667,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3808,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1073 u117 117),(R (R (R Z5098 u20 20) u84 84) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1902,Z5837,Z1902,Z1902⟩,⟨Z2825,(R Z6864 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4132 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5221,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 Z2128 121),Z6144,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7051 u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z575,Z4399,Z575,Z575⟩,⟨Z1553,Z5468,Z1553,Z1553⟩,⟨Z2346,Z6380,Z2346,Z2346⟩,⟨Z3380,Z7332,Z3380,Z3380⟩⟩,⟨⟨Z758,(R (R Z4761 u20 20) u84 84),Z758,Z758⟩,⟨Z1734,Z5686,Z1734,Z1734⟩,⟨(R Z2556 u117 117),(R Z6668 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3595,(R (R Z7752 u28 28) u116 116),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3611,Z7776,(R u1 Z4 1)⟩,⟨(R u96 Z790 96),(R (R Z4767 u20 20) u84 84),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1743,(R Z5694 u117 117),Z1743,Z1743⟩,⟨(R Z2582 u58 58),(R Z6688 u104 104),(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R Z188 u84 84),Z3825,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1079,(R (R Z5105 u20 20) u84 84),Z1079,Z1079⟩,⟨(R Z1923 u117 117),Z5852,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2856 120),(R (R Z6876 u104 104) u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4147 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),Z5233,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2161 u58 58),(R Z6164 u116 116),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7061,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z580,Z4416,Z580,Z580⟩,⟨Z1571,Z5482,Z1571,Z1571⟩,⟨(R u62 Z2356 62),Z6400,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3388,Z7337,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z4822 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1764,Z5730,Z1764,Z1764⟩,⟨Z2651,(R Z6738 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u14 Z267 14),Z3874,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1114,(R (R Z5137 u20 20) u84 84),Z1114,Z1114⟩,⟨(R Z1972 u104 104),Z5976,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2941 57),(R Z6899 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4184 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z5270,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6224,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3198 126),Z7087,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u14 Z605 14),Z4560,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1594,Z5525,Z1594,Z1594⟩,⟨Z2403,Z6464,Z2403,Z2403⟩,⟨Z3454,(R Z7474 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4882,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1821,Z5763,Z1821,Z1821⟩,⟨Z2680,(R Z6783 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z3980 u20 20) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1148 7),(R (R Z5165 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z6032,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z6934,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4236,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1391,Z5302,Z1391,Z1391⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6284,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R Z3234 u64 64),(R Z7161 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z674 14),(R Z4635 u117 117),(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5566,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u107 Z2438 107),(R (R Z6552 u28 28) u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3524,(R Z7558 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,⟨Z1028,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1028,Z1028⟩,⟨Z1871,Z5817,Z1871,Z1871⟩,⟨(R u62 Z2781 62),(R Z6840 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4028,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R Z5185 u20 20) u84 84),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u57 Z2089 57),Z6100,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3031 57),Z6976,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4356 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1485,Z5448,Z1485,Z1485⟩,⟨Z2320,Z6348,Z2320,Z2320⟩,⟨Z3333,Z7295,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z733 71),(R Z4716 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),Z5664,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2493 108),(R Z6622 u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3568,(R Z7676 u116 116),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,Z7800,(R u1 Z10 1)⟩,⟨(R u96 Z803 96),Z4774,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1750,(R Z5704 u117 117),Z1750,Z1750⟩,⟨(R Z2607 u116 116),(R Z6712 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R Z192 u84 84),Z3837,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1086,(R (R Z5110 u20 20) u84 84),Z1086,Z1086⟩,⟨Z1931,Z5862,Z1931,Z1931⟩,⟨(R u120 Z2860 120),Z6886,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4160 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5251,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2171,Z6176,Z2171,Z2171⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7067,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u108 Z585 108),Z4484,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1579,Z5488,Z1579,Z1579⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6416,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3425,(R (R Z7357 u28 28) u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3679,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z4848,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u43 43),Z5736,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2657,(R Z6743 u104 104),Z2657,Z2657⟩⟩,⟨⟨Z289,Z3878,Z289,Z289⟩,⟨Z1126,(R (R Z5142 u20 20) u84 84),Z1126,Z1126⟩,⟨(R Z1976 u104 104),(R Z5990 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2945 57),Z6918,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,Z4196,Z440,Z440⟩,⟨Z1372,Z5275,Z1372,Z1372⟩,⟨(R u107 Z2232 107),Z6234,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3206 126),(R Z7130 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z641,Z4567,Z641,Z641⟩,⟨Z1605,Z5534,Z1605,Z1605⟩,⟨Z2415,Z6484,Z2415,Z2415⟩,⟨Z3472,(R Z7502 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,(R Z4899 u117 117),Z935,Z935⟩,⟨Z1828,Z5768,Z1828,Z1828⟩,⟨Z2729,(R Z6791 u116 116),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z317 7),Z4004,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R (R Z5170 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z6044,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),Z6939,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,Z4248,Z493,Z493⟩,⟨(R u96 Z1427 96),(R Z5309 u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u108 Z2284 108),Z6296,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z3259 u128 128),(R Z7178 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4646,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u1 Z1663 1),Z5580,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2443,Z6572,Z2443,Z2443⟩,⟨Z3530,(R Z7616 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3783,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R (R Z5090 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1888,Z5822,Z1888,Z1888⟩,⟨(R Z2795 u56 56),Z6849,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨Z334,Z4042,Z334,Z334⟩,⟨(R u96 Z1222 96),(R (R Z5192 u20 20) u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6112,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6999 u28 28) u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z547,Z4380,Z547,Z547⟩,⟨Z1496,Z5458,Z1496,Z1496⟩,⟨Z2332,Z6360,Z2332,Z2332⟩,⟨Z3351,Z7300,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4751 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,(R Z5668 u117 117),Z1706,Z1706⟩,⟨(R u57 Z2512 57),(R Z6636 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,(R Z7713 u104 104),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R (R Z7825 u104 104) u116 116),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z4803,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z5711,Z1756,Z1756⟩,⟨(R Z2612 u116 116),Z6717,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3860,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1100 u30 30),(R (R Z5127 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1943,Z5958,Z1943,Z1943⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6890,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4168 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,Z5258,Z1352,Z1352⟩,⟨Z2187,Z6188,Z2187,Z2187⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7073,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z589,Z4516,Z589,Z589⟩,⟨(R u96 Z1583 96),(R Z5495 u117 117),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u126 Z2377 126),(R Z6432 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3434,(R Z7424 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3694,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z873 26),Z4858,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u107 Z1796 107),Z5742,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2661 u116 116),Z6757,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z297 u78 78),Z3882,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1132 7),(R (R Z5147 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z6004,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R Z6922 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4208,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1378,(R Z5288 u117 117),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6248,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7145,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4576 u117 117),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u96 Z1638 96),Z5543,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u107 Z2428 107),Z6500,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3500,(R Z7510 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z942 u20 20),(R (R Z5059 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1837,Z5777,Z1837,Z1837⟩,⟨Z2740,(R Z6813 u104 104),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z321 71),Z4011,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,(R Z6064 u28 28),Z2041,Z2041⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6949 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4328,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1447,Z5421,Z1447,Z1447⟩,⟨Z2299,(R Z6312 u28 28),Z2299,Z2299⟩,⟨Z3318,Z7203,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z713 7),Z4672,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1675 1),Z5653,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2454,Z6592,Z2454,Z2454⟩,⟨Z3545,(R Z7641 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3803,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R (R Z5095 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1897,(R Z5828 u117 117),Z1897,Z1897⟩,⟨(R u126 Z2815 126),(R Z6858 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4124 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,Z5216,Z1235,Z1235⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6124,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3057 121),(R Z7043 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4392,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5465,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2342,Z6368,Z2342,Z2342⟩,⟨Z3359,Z7309,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4757 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,Z5682,Z1724,Z1724⟩,⟨(R u121 Z2542 121),Z6652,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R (R Z7743 u28 28) u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3656,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z830 1),Z4811,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1760,Z5716,Z1760,Z1760⟩,⟨Z2623,(R Z6726 u104 104),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3864,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R Z5132 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1950,Z5968,Z1950,Z1950⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6894,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1359,(R Z5264 u117 117),Z1359,Z1359⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6204,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u62 Z3182 62),(R Z7077 u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z593,(R Z4539 u117 117),Z593,Z593⟩,⟨(R u96 Z1588 96),(R Z5504 u117 117),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u126 Z2388 126),Z6448,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,Z7461,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,(R Z4864 u117 117),Z897,Z897⟩,⟨(R u107 Z1808 107),(R Z5749 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2665,Z6764,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z305 7),Z3914,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R (R Z5152 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z6022 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),Z6926,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z470,Z4216,Z470,Z470⟩,⟨Z1387,(R Z5294 u117 117),Z1387,Z1387⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6264,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3230,(R Z7153 u104 104),Z3230,Z3230⟩⟩,⟨⟨(R u14 Z654 14),Z4588,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 Z1646 96),Z5560,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u107 Z2433 107),Z6524,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3506,(R Z7541 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R (R Z5065 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1848,Z5782,Z1848,Z1848⟩,⟨Z2745,Z6822,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z326 71),Z4020,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1182,Z1182⟩,⟨(R Z2054 u56 56),(R Z6084 u104 104),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3019 57),Z6959,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4340,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1470 u30 30),(R Z5427 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2313,(R Z6332 u104 104),Z2313,Z2313⟩,⟨Z3323,Z7275,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z720 7),Z4688,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z5658,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6602,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3551,(R Z7668 u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z163,Z3809,Z163,Z163⟩,⟨(R Z1074 u117 117),(R (R Z5100 u20 20) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1919,(R Z5839 u117 117),Z1919,Z1919⟩,⟨Z2836,Z6866,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4133 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),Z5223,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z6148,Z2136,Z2136⟩,⟨Z3071,Z7056,Z3071,Z3071⟩⟩,⟨⟨(R u108 Z576 108),(R Z4405 u117 117),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1564,(R Z5469 u117 117),Z1564,Z1564⟩,⟨Z2347,(R Z6382 u104 104),Z2347,Z2347⟩,⟨Z3382,(R Z7333 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u14 Z762 14),(R (R Z4762 u20 20) u84 84),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1735,Z5687,Z1735,Z1735⟩,⟨Z2560,Z6672,Z2560,Z2560⟩,⟨Z3596,(R (R Z7760 u28 28) u104 104),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R Z7777 u104 104),(R u1 Z5 1)⟩,⟨Z791,Z4769,Z791,Z791⟩,⟨Z1744,Z5696,Z1744,Z1744⟩,⟨(R Z2585 u58 58),(R Z6704 u116 116),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨Z189,Z3830,Z189,Z189⟩,⟨Z1080,(R (R Z5107 u20 20) u84 84),Z1080,Z1080⟩,⟨Z1924,Z5855,Z1924,Z1924⟩,⟨(R u120 Z2857 120),(R Z6881 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4148 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),Z5247,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2162 u44 44) u58 58),Z6168,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u108 Z3107 108),Z7062,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z581 108),Z4420,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1574 u32 32),(R Z5484 u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6404,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3390,(R Z7338 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3674,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z4839,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z5731,Z1765,Z1765⟩,⟨Z2652,Z6740,Z2652,Z2652⟩⟩,⟨⟨Z270,Z3875,Z270,Z270⟩,⟨Z1123,(R (R Z5138 u20 20) u84 84),Z1123,Z1123⟩,⟨(R Z1973 u104 104),Z5980,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2942 57),Z6900,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4185 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),Z5271,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6226 u116 116),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3199 126),Z7104,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u14 Z606 14),Z4562,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1595,Z5526,Z1595,Z1595⟩,⟨Z2404,Z6468,Z2404,Z2404⟩,⟨Z3456,(R (R Z7481 u104 104) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u90 90),Z4883,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1822,(R Z5764 u117 117),Z1822,Z1822⟩,⟨(R (R Z2689 u20 20) u56 56),Z6786,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z314 7),Z3990,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R (R Z5166 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z6036,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),(R Z6936 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4239 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1392,Z5305,Z1392,Z1392⟩,⟨(R u108 Z2279 108),(R Z6288 u116 116),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3254,(R (R Z7165 u104 104) u116 116),Z3254,Z3254⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4636 u117 117),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5571,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u107 Z2439 107),(R Z6560 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3525,(R Z7568 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3778,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R (R Z5071 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1876,Z5818,Z1876,Z1876⟩,⟨(R u62 Z2789 62),(R Z6841 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4030,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R Z5186 u20 20) u84 84),(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨(R u57 Z2093 57),Z6104,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3033 57),(R Z6980 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4363,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1487,Z5449,Z1487,Z1487⟩,⟨Z2323,Z6352,Z2323,Z2323⟩,⟨Z3337,(R Z7297 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z736 71),(R Z4720 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),Z5665,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6628,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3569,(R Z7689 u28 28),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R Z7801 u116 116),(R u1 Z11 1)⟩,⟨(R u96 Z804 96),(R Z4780 u117 117),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1752,Z5707,Z1752,Z1752⟩,⟨(R Z2608 u116 116),Z6713,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨Z1088,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1088,Z1088⟩,⟨Z1934,(R Z5865 u117 117),Z1934,Z1934⟩,⟨Z2868,Z6887,Z2868,Z2868⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4162 u20 20) u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5252,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u108 Z2173 108),Z6178,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7068,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z586,Z4492,Z586,Z586⟩,⟨(R u96 Z1580 96),(R Z5490 u117 117),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u62 Z2365 62),Z6420,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3427,(R Z7378 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z4849,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u43 43),Z5737,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2658,Z6745,Z2658,Z2658⟩⟩,⟨⟨(R Z294 u78 78),Z3879,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1127,(R (R Z5143 u20 20) u84 84),Z1127,Z1127⟩,⟨Z1977,(R Z5992 u28 28),Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z6919,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4199,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1373,Z5276,Z1373,Z1373⟩,⟨(R u107 Z2233 107),Z6236,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3207 126),(R (R Z7135 u28 28) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z644,Z4570,Z644,Z644⟩,⟨(R u96 Z1633 96),(R Z5538 u117 117),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2423 u43 43),(R Z6486 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3488,Z7503,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R Z4900 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1830,(R Z5770 u117 117),Z1830,Z1830⟩,⟨Z2732,Z6794,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z318 71),Z4006,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R Z5171 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z6048,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z6940,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z514,Z4252,Z514,Z514⟩,⟨Z1430,Z5312,Z1430,Z1430⟩,⟨(R u108 Z2286 108),Z6300,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R Z3260 u128 128),(R Z7192 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z705,Z4648,Z705,Z705⟩,⟨(R u1 Z1666 1),(R Z5582 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2444 107),Z6576,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3531,(R (R Z7625 u104 104) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R (R Z5091 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1893,(R Z5824 u117 117),Z1893,Z1893⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6853,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4043,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5210,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u121 Z2115 121),Z6114,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),(R Z7017 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z548,Z4383,Z548,Z548⟩,⟨Z1497,(R Z5460 u117 117),Z1497,Z1497⟩,⟨Z2334,(R Z6362 u28 28),Z2334,Z2334⟩,⟨Z3353,Z7301,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4753 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z5670,Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z6644,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R Z7716 u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R Z7830 u116 116),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z4805,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z5712,Z1757,Z1757⟩,⟨Z2613,Z6719,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5128 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1945,Z5960,Z1945,Z1945⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6891 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4170 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1353,Z5260,Z1353,Z1353⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6192,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7074,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u108 Z590 108),Z4524,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u96 Z1584 96),Z5497,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u126 Z2380 126),Z6440,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3437,Z7428,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z882 26),Z4860,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1797,Z5745,Z1797,Z1797⟩,⟨(R Z2662 u116 116),(R Z6759 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z298 u78 78),Z3885,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1135 7),(R (R Z5149 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z6008,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2950 121),Z6923,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4211,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1379,Z5290,Z1379,Z1379⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6252,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3211,Z7146,Z3211,Z3211⟩⟩,⟨⟨(R Z650 u78 78),Z4582,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1640 96),Z5545,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2430,Z6508,Z2430,Z2430⟩,⟨Z3501,(R Z7520 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R (R Z5061 u20 20) u84 84),Z943,Z943⟩,⟨(R Z1842 u44 44),Z5778,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2741,Z6815,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z322 71),Z4012,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R (R Z5176 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2048,Z6068,Z2048,Z2048⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6953,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z522,Z4331,Z522,Z522⟩,⟨Z1461,Z5423,Z1461,Z1461⟩,⟨Z2304,Z6316,Z2304,Z2304⟩,⟨Z3319,Z7224,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),(R Z4679 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1677 1),Z5655,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2463,(R Z6594 u116 116),Z2463,Z2463⟩,⟨Z3546,(R (R Z7650 u28 28) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3805,Z141,Z141⟩,⟨Z1070,(R (R Z5096 u20 20) u84 84),Z1070,Z1070⟩,⟨Z1898,(R Z5833 u117 117),Z1898,Z1898⟩,⟨(R u126 Z2816 126),(R Z6861 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4130 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5218 u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6132 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7046,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z573,Z4393,Z573,Z573⟩,⟨(R u126 Z1535 126),Z5466,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2344,Z6372,Z2344,Z2344⟩,⟨Z3372,Z7320,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4758 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,(R Z5683 u117 117),Z1726,Z1726⟩,⟨(R u121 Z2547 121),(R Z6656 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,(R (R Z7746 u28 28) u116 116),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),Z4812,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z5725,Z1761,Z1761⟩,⟨Z2632,(R Z6729 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,(R (R Z5133 u20 20) u84 84),Z1106,Z1106⟩,⟨Z1957,Z5970,Z1957,Z1957⟩,⟨(R u57 Z2938 57),Z6895,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1360,Z5266,Z1360,Z1360⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6208,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u62 Z3191 62),Z7079,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z599,(R Z4540 u117 117),Z599,Z599⟩,⟨(R u96 Z1589 96),(R Z5505 u117 117),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u126 Z2391 126),Z6452,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3447,(R Z7463 u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3712,Z35,Z35⟩,⟨Z909,Z4866,Z909,Z909⟩,⟨Z1814,Z5752,Z1814,Z1814⟩,⟨Z2668,Z6767,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z306 7),Z3915,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),(R Z6024 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),(R Z6927 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z481,Z4224,Z481,Z481⟩,⟨Z1388,Z5296,Z1388,Z1388⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6268,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3231,Z7155,Z3231,Z3231⟩⟩,⟨⟨(R u14 Z656 14),Z4623,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u96 Z1649 96),(R Z5562 u117 117),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u107 Z2434 107),(R Z6536 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3517,Z7545,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z968 u84 84),(R (R Z5066 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z1853 108),(R Z5784 u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2772,Z6823,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z327 71),Z4022,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5181 u20 20) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2055 u56 56),Z6092,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3020 57),(R Z6961 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u107 Z529 107),Z4343,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1472 u30 30),Z5430,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2316,Z6340,Z2316,Z2316⟩,⟨Z3325,(R Z7276 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z722 7),Z4692,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R Z5659 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6604,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3563,(R Z7671 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3817,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1075 u117 117),(R (R Z5101 u20 20) u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1920 u117 117),Z5841,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2839,(R Z6867 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4136 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),Z5224,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2154,(R Z6152 u104 104),Z2154,Z2154⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7058 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z577,(R Z4407 u117 117),Z577,Z577⟩,⟨Z1566,Z5471,Z1566,Z1566⟩,⟨Z2348,(R Z6384 u104 104),Z2348,Z2348⟩,⟨Z3384,Z7334,Z3384,Z3384⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4763 u20 20) u84 84),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1737,Z5688,Z1737,Z1737⟩,⟨Z2573,(R Z6680 u104 104),Z2573,Z2573⟩,⟨Z3606,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R Z7780 u116 116),(R u1 Z6 1)⟩,⟨(R u96 Z794 96),Z4770,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1746,(R Z5698 u117 117),Z1746,Z1746⟩,⟨(R Z2586 u58 58),Z6708,(R Z2586 u58 58),(R Z2586 u58 58)⟩⟩,⟨⟨(R Z190 u84 84),Z3833,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1082,(R (R Z5108 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1925,(R Z5858 u117 117),Z1925,Z1925⟩,⟨(R u120 Z2858 120),Z6884,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4150 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1282 u90 90),Z5248,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2163 108),Z6172,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7063 u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u108 Z582 108),Z4472,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1577 u32 32),Z5486,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u62 Z2360 62),Z6408,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3422,(R Z7353 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),Z4843,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u43 43),Z5732,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2655,Z6741,Z2655,Z2655⟩⟩,⟨⟨Z285,Z3876,Z285,Z285⟩,⟨Z1124,(R (R Z5140 u20 20) u84 84),Z1124,Z1124⟩,⟨(R Z1974 u104 104),Z5984,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2943 57),Z6901,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4187 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,Z5272,Z1369,Z1369⟩,⟨(R u107 Z2226 107),(R Z6228 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3204 126),(R Z7108 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u14 Z609 14),Z4564,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1597,Z5527,Z1597,Z1597⟩,⟨Z2409,Z6472,Z2409,Z2409⟩,⟨Z3458,Z7489,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4892,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1824,Z5766,Z1824,Z1824⟩,⟨Z2722,(R Z6788 u104 104),Z2722,Z2722⟩⟩,⟨⟨(R u7 Z315 7),Z3991,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R (R Z5167 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z6038,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),Z6937,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4240 u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1393,Z5306,Z1393,Z1393⟩,⟨(R u108 Z2281 108),Z6292,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3257,(R Z7170 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4643,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5573 u117 117),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u107 Z2440 107),(R (R Z6562 u28 28) u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3527,Z7605,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R (R Z5072 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1879,(R Z5819 u117 117),Z1879,Z1879⟩,⟨(R u62 Z2790 62),(R (R Z6843 u28 28) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4034 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1212 120),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2100 57),Z6106,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3045 121),(R Z6990 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z540,Z4364,Z540,Z540⟩,⟨Z1490,Z5454,Z1490,Z1490⟩,⟨Z2325,Z6354,Z2325,Z2325⟩,⟨Z3339,Z7298,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z739 71),Z4731,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),Z5666,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z6632,Z2507,Z2507⟩,⟨Z3570,(R Z7690 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R (R Z7810 u104 104) u116 116),(R u1 Z12 1)⟩,⟨(R Z806 u78 78),Z4782,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1754,Z5709,Z1754,Z1754⟩,⟨(R Z2610 u116 116),Z6715,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3858,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1095,(R (R Z5113 u20 20) u84 84),Z1095,Z1095⟩,⟨Z1937,(R Z5871 u117 117),Z1937,Z1937⟩,⟨(R Z2877 u117 117),Z6888,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z387,(R (R Z4163 u20 20) u84 84),Z387,Z387⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5253,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2175 108),Z6180,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7070,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4499 u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u96 Z1581 96),Z5493,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6424,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3428,(R Z7381 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,Z4853,Z859,Z859⟩,⟨(R Z1791 u43 43),(R Z5739 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2659,(R Z6746 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R Z295 u78 78),Z3880,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1128,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1128,Z1128⟩,⟨(R u7 Z1981 7),Z5996,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z6920,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z447 14),Z4205,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1375,Z5285,Z1375,Z1375⟩,⟨(R u107 Z2241 107),Z6240,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3208 126),Z7142,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4574 u117 117),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 Z1634 96),Z5540,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2425,(R Z6488 u116 116),Z2425,Z2425⟩,⟨Z3495,Z7504,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3752,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),Z4903,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,Z5774,Z1831,Z1831⟩,⟨Z2735,Z6795,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),Z4008,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R (R Z5172 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2024 u104 104),Z6052,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2963 121),(R Z6941 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4315,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u96 Z1439 96),Z5419,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u108 Z2294 108),Z6304,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R Z3261 u128 128),Z7195,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4660 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R Z5583 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2446 107),Z6580,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3533,(R Z7633 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3799,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,(R (R Z5092 u20 20) u84 84),Z1047,Z1047⟩,⟨Z1894,Z5826,Z1894,Z1894⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6854 u116 116),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4046,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1224 120),Z5212,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2117 121),Z6115,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3055 121),(R Z7020 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z551,Z4384,Z551,Z551⟩,⟨Z1498,Z5462,Z1498,Z1498⟩,⟨Z2336,(R Z6363 u28 28),Z2336,Z2336⟩,⟨Z3355,(R Z7302 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4754 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,Z5680,Z1720,Z1720⟩,⟨(R u121 Z2535 121),(R Z6646 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3579,(R (R Z7736 u28 28) u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z4807,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z5713 u117 117),Z1758,Z1758⟩,⟨Z2619,Z6720,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3862,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z5130 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1948,Z5962,Z1948,Z1948⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6892,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4171 u20 20) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1355,Z5261,Z1355,Z1355⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6196 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7075,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u108 Z591 108),Z4528,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u96 Z1585 96),Z5498,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2382 126),(R Z6442 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3443,(R Z7444 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z884 26),Z4862,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u107 Z1799 107),Z5746,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2663 u116 116),Z6761,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3886,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R (R Z5150 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R Z6012 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),Z6924,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u14 Z458 14),Z4214,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1381,Z5291,Z1381,Z1381⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6256 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3228,(R Z7147 u104 104),Z3228,Z3228⟩⟩,⟨⟨Z651,Z4583,Z651,Z651⟩,⟨(R u96 Z1643 96),(R Z5547 u117 117),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2431,Z6512,Z2431,Z2431⟩,⟨Z3503,(R (R Z7529 u28 28) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z964 u84 84),(R (R Z5062 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1844 u44 44),(R Z5779 u117 117),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2743,(R Z6816 u116 116),Z2743,Z2743⟩⟩,⟨⟨(R u71 Z324 71),Z4018,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R Z5177 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2052,Z6076,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6956,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4332,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1464,Z5424,Z1464,Z1464⟩,⟨Z2308,Z6324,Z2308,Z2308⟩,⟨Z3321,Z7265,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),(R Z4680 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1678 1),Z5656,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2469,(R Z6596 u116 116),Z2469,Z2469⟩,⟨Z3547,Z7661,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z159,Z3806,Z159,Z159⟩,⟨(R Z1072 u117 117),(R (R Z5097 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1899,(R Z5834 u117 117),Z1899,Z1899⟩,⟨(R u126 Z2818 126),Z6863,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4131 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5220,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2126 121),Z6136,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z7050,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z574,Z4396,Z574,Z574⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5467,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2345,Z6376,Z2345,Z2345⟩,⟨Z3373,(R Z7322 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z754,(R (R Z4760 u20 20) u84 84),Z754,Z754⟩,⟨Z1729,Z5685,Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z6664,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,(R (R Z7749 u28 28) u104 104),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),Z4814,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1762,Z5726,Z1762,Z1762⟩,⟨Z2634,Z6732,Z2634,Z2634⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1107,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1107,Z1107⟩,⟨Z1968,Z5972,Z1968,Z1968⟩,⟨(R u57 Z2939 57),(R Z6896 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4182 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,Z5267,Z1361,Z1361⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6212,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7080 u116 116),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u14 Z602 14),Z4547,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1591,Z5522,Z1591,Z1591⟩,⟨(R Z2396 u78 78),(R Z6456 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3451,(R Z7469 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4877,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,Z5761,Z1818,Z1818⟩,⟨Z2669,Z6772,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3978 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R (R Z5155 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z6028,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z6931,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4228,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1389,(R Z5299 u117 117),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6272,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R Z3232 u64 64),(R Z7156 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 Z657 14),Z4624,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5564,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2435,(R Z6544 u28 28),Z2435,Z2435⟩,⟨Z3519,(R Z7547 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,(R (R Z5067 u20 20) u84 84),Z969,Z969⟩,⟨(R u108 Z1859 108),(R Z5785 u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 Z2777 62),(R Z6829 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4023,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5182 u20 20) u84 84),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2056 u56 56),(R Z6094 u116 116),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3022 57),(R Z6972 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z531,Z4344,Z531,Z531⟩,⟨Z1475,Z5446,Z1475,Z1475⟩,⟨Z2318,(R Z6342 u116 116),Z2318,Z2318⟩,⟨Z3326,(R (R Z7285 u104 104) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),Z4704,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z5661,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2484,(R Z6612 u104 104),Z2484,Z2484⟩,⟨Z3564,(R Z7673 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3823,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1076,(R (R Z5103 u20 20) u84 84),Z1076,Z1076⟩,⟨(R Z1921 u117 117),(R Z5848 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2848 u56 56),(R Z6869 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4142 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z5228,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2157 u44 44) u58 58),Z6160,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7059,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z578,(R Z4408 u117 117),Z578,Z578⟩,⟨Z1568,Z5472,Z1568,Z1568⟩,⟨(R u62 Z2351 62),Z6392,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,Z7335,Z3385,Z3385⟩⟩,⟨⟨Z776,(R (R (R Z4764 u20 20) u84 84) u117 117),Z776,Z776⟩,⟨Z1739,(R Z5689 u117 117),Z1739,Z1739⟩,⟨Z2576,(R (R Z6682 u104 104) u116 116),Z2576,Z2576⟩,⟨Z3609,(R (R Z7762 u28 28) u104 104),Z3609,Z3609⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37676 ok37676)
