import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s26997 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9328558120) (lf 90117) (lf 90117)) (node (lf 94569074278532) (lf 8486511185782886891584) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388872717) (lf 7969930285327948841008) (lf 44535388872717) (lf 44535388872717)) (lf 131407143297191)) (node (node (lf 95118293049477) (lf 1080966172666970123) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 5903633724897170210836) (lf 3154468903) (lf 3154468903)) (lf 1728595) (lf 132507191877809)) (node (node (lf 1220629) (lf 1008892085552283676) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 7305631311597431685142) (lf 1531963) (lf 1531963)) (lf 1777879) (lf 3326231)) (node (node (lf 990878240020267148) (lf 102261695397940) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235375299) (lf 7969741127546529169444) (lf 15235375299) (lf 15235375299)) (lf 1585320401457315920) (lf 3490133))) (node (node (node (lf 1204359) (lf 131948911853579) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 6493920523659648335884) (lf 26940786663461) (lf 26940786663461)) (lf 8707854109071898132676) (lf 15638257893)) (node (node (lf 9961593105864873607178) (lf 1080980466318344203) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1450033) (lf 6051252713483388846100) (lf 1450033) (lf 1450033)) (lf 1531272257522515988) (lf 1728691)) (node (node (lf 1252047977422446610) (lf 123151745187880) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 483373) (lf 7969759134248457289750) (lf 483373) (lf 483373)) (lf 121510733373595) (lf 3326247)) (node (node (lf 14966595743) (lf 1026937269984591924) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289221) (lf 936849888569327652) (lf 117111747289221) (lf 117111747289221)) (lf 1013431976714698912) (lf 3375461))) (node (node (node (lf 2483134469) (lf 102263909990452) (lf 2483134469) (lf 2483134469)) (node (lf 783720904639398026) (lf 7453160222693544607756) (lf 783720904639398026) (lf 783720904639398026)) (lf 7449862223) (lf 16175177901)) (node (node (lf 1187857) (lf 1080990361923141643) (lf 1187857) (lf 1187857)) (node (lf 132504104607917) (lf 6494001592850987663380) (lf 132504104607917) (lf 132504104607917)) (lf 990910679573102740) (lf 15973728446)) (node (node (lf 85232590831888008332066826) (lf 1026926274868150312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575583) (lf 7453250302382673575962) (lf 12953575583) (lf 12953575583)) (lf 15101304989) (lf 3244351)) (node (node (lf 106113677893777) (lf 125351439925300) (lf 106113677893777) (lf 106113677893777)) (node (lf 14027382981) (lf 855785095410728998) (lf 14027382981) (lf 14027382981)) (lf 57731139018789) (lf 3244399))) (node (node (node (lf 1138699) (lf 126450682724363) (lf 1138699) (lf 1138699)) (node (lf 130303739125925) (lf 828753600296828940) (lf 130303739125925) (lf 130303739125925)) (lf 12396716473473078771728) (lf 16175194287)) (node (node (lf 14027202705) (lf 1026906483658752028) (lf 14027202705) (lf 14027202705)) (node (lf 1387137825643986964) (lf 7453367392674450538516) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 118211661586583) (lf 3195149)) (node (node (lf 18143888236557) (lf 7822284272944942678060) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624272048) (lf 7674638256163890004000) (lf 106115624272048) (lf 106115624272048)) (lf 15101321431) (lf 3162443)) (node (node (lf 15235063971) (lf 981886980462428218) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 8560226090190170095654) (lf 58829979623499) (lf 58829979623499)) (lf 1062977070777794724) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 112155286634507) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 8412724221582542372950) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301387) (lf 1071964475802632260) (lf 121510062301387) (lf 121510062301387)) (lf 1071984270166769830)) (node (node (lf 7526974222789667537028) (lf 1026926274868150283) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 6493929535256949604372) (lf 7449468967) (lf 7449468967)) (lf 14430150867) (lf 132506789224625)) (node (node (lf 5704425477) (lf 864785690750451752) (lf 5704425477) (lf 5704425477)) (node (lf 11584834533905444192282) (lf 8560009908611962896406) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1843417) (lf 3277083)) (node (node (lf 2214846487) (lf 963875879145439284) (lf 2214846487) (lf 2214846487)) (node (lf 11953868503918561476612) (lf 6494019616045590200356) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1585320401054597152) (lf 3490139))) (node (node (node (lf 1335435) (lf 837764098019508268) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 7305577262904345001996) (lf 7046766631) (lf 7046766631)) (lf 8707854107422429315212) (lf 16175145189)) (node (node (lf 1433745) (lf 1026940568519524363) (lf 1433745) (lf 1433745)) (node (lf 62125695672361) (lf 828750302298767380) (lf 62125695672361) (lf 62125695672361)) (lf 119311307530437) (lf 1900760)) (node (node (lf 963857191810515078) (lf 131948911951912) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 532509) (lf 7453367393773962166294) (lf 532509) (lf 532509)) (lf 120410684874907) (lf 3309867)) (node (node (lf 12819095703) (lf 1008923970718318644) (lf 12819095703) (lf 12819095703)) (node (lf 56630687883331) (lf 7969930278730879074340) (lf 56630687883331) (lf 56630687883331)) (lf 6913040483) (lf 3539301))) (node (node (node (lf 11074117765) (lf 112155286732811) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 7453178237092054122508) (lf 1417261) (lf 1417261)) (lf 16040730831) (lf 1080994217999302828)) (node (node (lf 5435957261) (lf 864776894657396764) (lf 5435957261) (lf 5435957261)) (node (lf 1080969475564880044) (lf 7969741118750436147220) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 48934106488855) (lf 3227907)) (node (node (lf 120407194837147) (lf 125351439925288) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 7969930273233320935450) (lf 12819325103) (lf 12819325103)) (lf 8265136760400524181660) (lf 3522881)) (node (node (lf 1008894837821505680) (lf 7822284280641524072506) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15638077639) (lf 936849888703545382) (lf 15638077639) (lf 15638077639)) (lf 1603338648727093284) (lf 3375473))) (node (node (node (lf 614411) (lf 131948911951883) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 7453250294686092181516) (lf 130304007577741) (lf 130304007577741)) (lf 16174948559) (lf 1974385)) (node (node (lf 1812111379) (lf 837755299711893532) (lf 1812111379) (lf 1812111379)) (node (lf 12819308711) (lf 7969903248337021779988) (lf 12819308711) (lf 12819308711)) (lf 972895731106496662) (lf 3326221)) (node (node (lf 88521223397517) (lf 8265096202707324796972) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 936849888300892192) (lf 4765294659) (lf 4765294659)) (lf 14967070935) (lf 3375437)) (node (node (lf 12013887651) (lf 8855464078357723643962) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 7453277332776530870314) (lf 120410416455883) (lf 120410416455883)) (lf 57731273252903) (lf 774704900767711243)))) (node (node (node (node (lf 548883) (lf 123154362794024) (lf 548883) (lf 548883)) (node (lf 1324083581899038754) (lf 8855464099248444571744) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 112713566560397) (lf 1044949475108126800) (lf 112713566560397) (lf 112713566560397)) (lf 57731273498665)) (node (node (lf 139275) (lf 1026932874287022156) (lf 139275) (lf 139275)) (node (lf 12819243183) (lf 7674521155976508391444) (lf 12819243183) (lf 12819243183)) (lf 14698602707) (lf 1085498367650955440)) (node (node (lf 85771907383428) (lf 981879282806915112) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 6493992586751244533782) (lf 102816351084699) (lf 102816351084699)) (lf 1558297154224275482) (lf 3277089)) (node (node (lf 4228112411) (lf 1035933474257109044) (lf 4228112411) (lf 4228112411)) (node (lf 15369543875) (lf 8560054952304818077732) (lf 15369543875) (lf 15369543875)) (lf 123710025179345) (lf 3244383))) (node (node (node (lf 1597603) (lf 981879282806915083) (lf 1597603) (lf 1597603)) (node (lf 7046832169) (lf 8191020978444014092300) (lf 7046832169) (lf 7046832169)) (lf 5436465223) (lf 61030076604459)) (node (node (lf 1695883) (lf 1026943869403299936) (lf 1695883) (lf 1695883)) (node (lf 91882494582086001678942224) (lf 8560009907512451268628) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 117112149942421) (lf 15571026104)) (node (node (lf 729111) (lf 1026922976333217832) (lf 729111) (lf 729111)) (node (lf 1564735) (lf 7969930271034297679894) (lf 1564735) (lf 1564735)) (lf 990912328639266970) (lf 3211569)) (node (node (lf 4362346525) (lf 1026940568519524404) (lf 4362346525) (lf 4362346525)) (node (lf 1468229559387799623) (lf 8781695104366632828964) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 6913024035) (lf 3342697))) (node (node (node (lf 13221798021) (lf 117656804573236) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 7453205258689818394636) (lf 24741897609229) (lf 24741897609229)) (lf 14966972615) (lf 61030076833839)) (node (node (lf 3288604689) (lf 7084324429206577840156) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 7969759133148945661972) (lf 1466419) (lf 1466419)) (lf 52232641372183) (lf 3482023)) (node (node (lf 102815008776339) (lf 954857684640104492) (lf 102815008776339) (lf 102815008776339)) (node (lf 1581121) (lf 7969732118148251156512) (lf 1581121) (lf 1581121)) (lf 52232909938767) (lf 3227973)) (node (node (lf 1008911880453062800) (lf 8412580091001303466042) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15638143173) (lf 1071957877524906022) (lf 15638143173) (lf 15638143173)) (lf 130307766132933) (lf 3482023))) (node (node (node (lf 1663115) (lf 918836587893719098) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907596) (lf 7969786150348663422988) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 132506252353741) (lf 62129454063665)) (node (node (lf 12013707411) (lf 8412580074508629049372) (lf 12013707411) (lf 12013707411)) (node (lf 12013854871) (lf 8560226080294565445652) (lf 12013854871) (lf 12013854871)) (lf 5973401685) (lf 3260687)) (node (node (lf 121506572230797) (lf 8412697176895033917484) (lf 121506572230797) (lf 121506572230797)) (node (lf 13356277955) (lf 7969930276531855818784) (lf 13356277955) (lf 13356277955)) (lf 14967038159) (lf 3211601)) (node (node (lf 55528357437477) (lf 8486457142587358347328) (lf 55528357437477) (lf 55528357437477)) (node (lf 927853687049044106) (lf 7969903260431649685546) (lf 927853687049044106) (lf 927853687049044106)) (lf 128108608643271) (lf 954848892238331932)))) (node (node (node (node (lf 1138821) (lf 126452897726504) (lf 1138821) (lf 1138821)) (node (lf 1324114368627269666) (lf 5903624713299868942348) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 121510062301325) (lf 8781587036667273412678) (lf 121510062301325) (lf 121510062301325)) (lf 1621353597059760168)) (node (node (lf 385035) (lf 1080976068271767563) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 7010456383720266088468) (lf 16040452267) (lf 16040452267)) (lf 14698569875) (lf 679987)) (node (node (lf 954848892909928580) (lf 105557411659816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816283967642) (lf 828753600967917590) (lf 102816283967642) (lf 102816283967642)) (lf 122610379350227) (lf 3211559)) (node (node (lf 6375858207) (lf 1008918473160097844) (lf 6375858207) (lf 6375858207)) (node (lf 13758931077) (lf 7453277329477995986980) (lf 13758931077) (lf 13758931077)) (lf 123709890896033) (lf 3408225))) (node (node (node (lf 172037) (lf 94565113888779) (lf 172037) (lf 172037)) (node (lf 90068884532267569981440010) (lf 6051207673089068548108) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6375989323) (lf 1630363545428901930)) (node (node (lf 1433759) (lf 1035953265466703883) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 7674584206371291693076) (lf 106114751783085) (lf 106114751783085)) (lf 990910679573217476) (lf 1949918)) (node (node (lf 729121) (lf 954868679756480552) (lf 729121) (lf 729121)) (node (lf 12953575611) (lf 6125039693076896153626) (lf 12953575611) (lf 12953575611)) (lf 14832853197) (lf 3391797)) (node (node (lf 87046201075363972919820304) (lf 1026943867054456884) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14430101703) (lf 828759099599880230) (lf 14430101703) (lf 14430101703)) (lf 15504007363) (lf 3457387))) (node (node (node (lf 1630343) (lf 123154362794036) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 6493992581253686394892) (lf 97318390292645) (lf 97318390292645)) (lf 1712209) (lf 13503521126143398363182)) (node (node (lf 11879456909) (lf 864776894657495068) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 8560081965106489327636) (lf 12550824099) (lf 12550824099)) (lf 122610110881943) (lf 3260681)) (node (node (lf 8043618172539944263818) (lf 1080958476085526572) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691389089) (lf 7674593220167616217120) (lf 106115691389089) (lf 106115691389089)) (lf 12913148743045081579550) (lf 3227975)) (node (node (lf 2886000675) (lf 8412634134196832010298) (lf 2886000675) (lf 2886000675)) (node (lf 127557845958852) (lf 7674755353052736733222) (lf 127557845958852) (lf 127557845958852)) (lf 1062977070778040516) (lf 3252619))) (node (node (node (lf 81000834017446539126980612) (lf 1026922976333217803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 7969903243938975268876) (lf 3288719403) (lf 3288719403)) (lf 15101206673) (lf 132507192107217)) (node (node (lf 14161207443) (lf 8412670146501176623132) (lf 14161207443) (lf 14161207443)) (node (lf 101167016493206) (lf 6125039690877872898070) (lf 101167016493206) (lf 101167016493206)) (lf 14564384981) (lf 3211543)) (node (node (lf 121506572181645) (lf 954865381221548084) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624729795) (lf 8191327234213792120864) (lf 13624729795) (lf 13624729795)) (lf 53332690018385) (lf 3342673)) (node (node (lf 88255274378863047984037892) (lf 8412697187890150195264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 1071957878195994672) (lf 1679437) (lf 1679437)) (lf 128108608413863) (lf 94560953106443))))) (node (node (node (node (node (lf 155653) (lf 105562176487464) (lf 155653) (lf 155653)) (node (lf 125355869642914) (lf 1008911876761583680) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495239061920104460) (lf 8560226095687728234544) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1071984270166999238)) (node (node (lf 112711552835717) (lf 954868683447631936) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 6051207677487115059220) (lf 4228243499) (lf 4228243499)) (lf 5839167571) (lf 132507057856721)) (node (node (lf 5704425491) (lf 8855446047466539712540) (lf 5704425491) (lf 5704425491)) (node (lf 4228341803) (lf 7674566193072293806102) (lf 4228341803) (lf 4228341803)) (lf 15101272277) (lf 3162395)) (node (node (lf 990879889489035404) (lf 1080966172666970164) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8338874188302428700867) (lf 8191102056431446442020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1585320401457315872) (lf 3359067))) (node (node (node (lf 1335431) (lf 94561490010123) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 828743704692031500) (lf 2751782949) (lf 2751782949)) (lf 8117504253868195217548) (lf 16175145191)) (node (node (lf 1187979) (lf 1008923973335646294) (lf 1187979) (lf 1187979)) (node (lf 26941189365801) (lf 6125039689778361270292) (lf 26941189365801) (lf 26941189365801)) (lf 12544182333624451366932) (lf 15168323762)) (node (node (lf 10671546515) (lf 125351036878888) (lf 10671546515) (lf 10671546515)) (node (lf 483357) (lf 7674638250666331865110) (lf 483357) (lf 483357)) (lf 122610245066955) (lf 3162411)) (node (node (lf 10671579287) (lf 116555346772020) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 7674728330355460833316) (lf 125908377182341) (lf 125908377182341)) (lf 1013431976446263456) (lf 3391845))) (node (node (node (lf 4630618117) (lf 105562176487476) (lf 4630618117) (lf 4630618117)) (node (lf 837765199746654346) (lf 7674521151578461880332) (lf 837765199746654346) (lf 837765199746654346)) (lf 14027448523) (lf 15906676941)) (node (node (lf 139277) (lf 131948912394251) (lf 139277) (lf 139277)) (node (lf 132503030833297) (lf 828753600833699860) (lf 132503030833297) (lf 132503030833297)) (lf 1761367) (lf 3162371)) (node (node (lf 85232590957989897477251082) (lf 1035933474257109032) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819325103) (lf 7674611231267590848538) (lf 12819325103) (lf 12819325103)) (lf 14832804045) (lf 3277119)) (node (node (lf 123705863938193) (lf 126450951569460) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564253893) (lf 882806693175001126) (lf 14564253893) (lf 14564253893)) (lf 1603338648727339076) (lf 3285391))) (node (node (node (lf 106507) (lf 9060565044) (lf 106507) (lf 106507)) (node (lf 130303739125901) (lf 7674593209172499939340) (lf 130303739125901) (lf 130303739125901)) (lf 14027448525) (lf 16040911055)) (node (node (lf 936845490254913676) (lf 85769020932124) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819308723) (lf 7674728321559367811092) (lf 12819308723) (lf 12819308723)) (lf 122609976533143) (lf 3244301)) (node (node (lf 15944730714125) (lf 8265006130714777223212) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272032) (lf 7969786161343779700768) (lf 106115624272032) (lf 106115624272032)) (lf 15101321423) (lf 3195211)) (node (node (lf 11476983971) (lf 8412724206189379584058) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 8781587019075087368230) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1892455) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 116557292929064) (lf 286731) (lf 286731)) (node (lf 125355869642884) (lf 8855446079352376918102) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912724082829) (lf 936857586492899398) (lf 114912724082829) (lf 114912724082829)) (lf 1071983720075411622)) (node (node (lf 7527046280383705464964) (lf 1035933474257109003) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 828744804740546580) (lf 7449600047) (lf 7449600047)) (lf 14698586323) (lf 1085498367919587536)) (node (node (lf 5704687637) (lf 918828887084204072) (lf 5704687637) (lf 5704687637)) (node (lf 105015911276715) (lf 8781370837496880168982) (lf 105015911276715) (lf 105015911276715)) (lf 1794139) (lf 3293467)) (node (node (lf 4228128799) (lf 981890277923356724) (lf 4228128799) (lf 4228128799)) (node (lf 11953940561512599404548) (lf 7231889378995314442276) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 123710025212121) (lf 3539291))) (node (node (node (lf 1597579) (lf 864785690750451723) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 7453151215494289850380) (lf 3288670245) (lf 3288670245)) (lf 8707854109071898083468) (lf 16175145189)) (node (node (lf 1695889) (lf 1035947767908483083) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 7010483405318030360596) (lf 62126769446957) (lf 62126769446957)) (lf 119311307530389) (lf 1900728)) (node (node (lf 2214780949) (lf 864793387331960872) (lf 2214780949) (lf 2214780949)) (node (lf 434221) (lf 7674728322658879438870) (lf 434221) (lf 434221)) (lf 999920078253867210) (lf 3326251)) (node (node (lf 14966579351) (lf 1035945568885194804) (lf 14966579351) (lf 14966579351)) (node (lf 1468220762757849154) (lf 8560226089090658467876) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 7181475939) (lf 3359079))) (node (node (node (lf 13221601413) (lf 116557292929076) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 7674539165976971395084) (lf 26941055131685) (lf 26941055131685)) (lf 13893198023) (lf 1957999)) (node (node (lf 270353) (lf 1008892084880736284) (lf 270353) (lf 270353)) (node (lf 1080961229026328720) (lf 8560036929110215540756) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 52232641470535) (lf 3252619)) (node (node (lf 102814874558611) (lf 1080989262411497512) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325087) (lf 6125057710773940551712) (lf 12819325087) (lf 12819325087)) (lf 1826911) (lf 3547567)) (node (node (lf 1008911880453079196) (lf 7896071256936496496698) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15638143175) (lf 972878685722574886) (lf 15638143175) (lf 15638143175)) (lf 128108474425541) (lf 3408241))) (node (node (node (lf 1155211) (lf 864793392096739386) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 8560054939110678544396) (lf 130303739076749) (lf 130303739076749)) (lf 15101206733) (lf 62129856913489)) (node (node (lf 1812127763) (lf 7822284264148849655836) (lf 1812127763) (lf 1812127763)) (node (lf 12819308695) (lf 8560199058696801173524) (lf 12819308695) (lf 12819308695)) (lf 999917328870719638) (lf 3162383)) (node (node (lf 121506840682651) (lf 8412670155297269645356) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033730115) (lf 8560145022098342395936) (lf 5033730115) (lf 5033730115)) (lf 122610245099679) (lf 3457357)) (node (node (lf 15235113123) (lf 8043699256020504772672) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 7674638261661448142890) (lf 120410282221763) (lf 120410282221763)) (lf 61029808136231) (lf 85765396856843)))) (node (node (node (node (lf 548899) (lf 123151745089547) (lf 548899) (lf 548899)) (node (lf 10847144907794660253730) (lf 8855473106447699329120) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 121509793849485) (lf 1071971072872398928) (lf 121509793849485) (lf 121509793849485)) (lf 62129454243881)) (node (node (lf 253969) (lf 1026932871938015243) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 7969669061156398088212) (lf 16040468655) (lf 16040468655)) (lf 14430134467) (lf 1085497268139327664)) (node (node (lf 954848892909928580) (lf 1026915279751708712) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466155454634) (lf 7674584207470803320854) (lf 104466155454634) (lf 104466155454634)) (lf 1558297154224209946) (lf 3178789)) (node (node (lf 6375596059) (lf 105560230330420) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 828759099465662500) (lf 125908377182403) (lf 125908377182403)) (lf 123710025179297) (lf 3277151))) (node (node (node (lf 7158066364012550996100) (lf 1008900880973791243) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8559955859918876213260) (lf 1400875) (lf 1400875)) (lf 6376005711) (lf 58830516477995)) (node (node (lf 1302663) (lf 1026943867054456843) (lf 1302663) (lf 1302663)) (node (lf 91882494649641645491191824) (lf 6125057704176870785044) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 121510599237829) (lf 1941725)) (node (node (lf 270357) (lf 1035930175722176552) (lf 270357) (lf 270357)) (node (lf 11732417495893935505438) (lf 8560226081394077073430) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 999919527894007962) (lf 3244337)) (node (node (lf 6509830173) (lf 1035947767908483124) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504854511682) (lf 828755801064947750) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 15504023779) (lf 3359083))) (node (node (node (lf 882795696851353733) (lf 117653515960331) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3288703013) (lf 7674566187574735667212) (lf 3288703013) (lf 3288703013)) (lf 16040714439) (lf 13503521126143666995246)) (node (node (lf 5436088337) (lf 7822194192156302082076) (lf 5436088337) (lf 5436088337)) (node (lf 1532083) (lf 8560054943508725055508) (lf 1532083) (lf 1532083)) (lf 119311441748167) (lf 3178761)) (node (node (lf 120409073868947) (lf 981879282806980652) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356162593) (lf 8560027928508030550048) (lf 35738356162593) (lf 35738356162593)) (lf 105784551419033653416149022) (lf 3342661)) (node (node (lf 1335331) (lf 8486367067296275890234) (lf 1335331) (lf 1335331)) (node (lf 15638143185) (lf 8560145025396877279270) (lf 15638143185) (lf 15638143185)) (lf 130307766132901) (lf 3506545))) (node (node (node (lf 1155085) (lf 954865384644313146) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 8560081960708442816524) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 123709085556881) (lf 1657386792662138960)) (node (node (lf 14161191059) (lf 8486367050803601473564) (lf 14161191059) (lf 14161191059)) (node (lf 12819161239) (lf 8781587009179482718228) (lf 12819161239) (lf 12819161239)) (lf 6510288983) (lf 3293455)) (node (node (lf 88521223348365) (lf 8855464070661142249516) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 8191291205416773091360) (lf 13624713411) (lf 13624713411)) (lf 14967038111) (lf 3244369)) (node (node (lf 55528894308389) (lf 8043744292016778559552) (lf 55528894308389) (lf 55528894308389)) (node (lf 981897982156300426) (lf 8191264189316566958122) (lf 981897982156300426) (lf 981897982156300426)) (lf 128108608643239) (lf 1035913683047514123)))) (node (node (node (node (lf 1204357) (lf 126453166161960) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 6051198665889813790732) (lf 11745419427) (lf 11745419427)) (node (lf 130306155323533) (lf 8781695128555888640080) (lf 130306155323533) (lf 130306155323533)) (lf 1621357445551783976)) (node (node (lf 385055) (lf 963886877550231636) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 7305604288900155785236) (lf 12819226791) (lf 12819226791)) (lf 8043744303020015894674) (lf 1666396739890462770)) (node (node (lf 116558702747780) (lf 112155286732840) (lf 116558702747780) (lf 116558702747780)) (node (lf 855786745484361882) (lf 7674593214670058078230) (lf 855786745484361882) (lf 855786745484361882)) (lf 122610379350219) (lf 3227943)) (node (node (lf 10805829787) (lf 112157300195380) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 7674638258362913259556) (lf 15369674949) (lf 15369674949)) (lf 123709622460577) (lf 3473761))) (node (node (node (lf 303109) (lf 1080958476085461003) (lf 303109) (lf 303109)) (node (lf 102816082665643) (lf 6272568601973985820684) (lf 102816082665643) (lf 102816082665643)) (lf 7449731147) (lf 1630361895557480490)) (node (node (lf 1695903) (lf 1080989263955099748) (lf 1695903) (lf 1695903)) (node (lf 132503030849709) (lf 7969732111551181389844) (lf 132503030849709) (lf 132503030849709)) (lf 990910679573217428) (lf 1949886)) (node (node (lf 1269787) (lf 963875879145439272) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 7674566195271317061658) (lf 12953575611) (lf 12953575611)) (lf 14832853149) (lf 3522875)) (node (node (lf 106113677910173) (lf 1035951066443415604) (lf 106113677910173) (lf 106113677910173)) (node (lf 15503843527) (lf 7674638259462424887334) (lf 15503843527) (lf 15503843527)) (lf 15504007331) (lf 3506539))) (node (node (node (lf 335877) (lf 123151745187851) (lf 335877) (lf 335877)) (node (lf 97318390292621) (lf 7453223273088327909388) (lf 97318390292621) (lf 97318390292621)) (lf 62128917192781) (lf 13503516619794991923246)) (node (node (lf 14026940557) (lf 954848888547082268) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 936849887495585812) (lf 12550824083) (lf 12550824083)) (lf 119311441649815) (lf 3293449)) (node (node (lf 8043618172539877081226) (lf 7084387488397454164012) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691323553) (lf 7969741125347505913888) (lf 106115691323553) (lf 106115691323553)) (lf 123710025195735) (lf 3260743)) (node (node (lf 11208532131) (lf 8265096210403906191418) (lf 11208532131) (lf 11208532131)) (node (lf 127557846040774) (lf 7969903258232626429990) (lf 127557846040774) (lf 127557846040774)) (lf 1062977070778040484) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 1035930175722176523) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 7969930265536739541004) (lf 3288719399) (lf 3288719399)) (lf 16174948497) (lf 132507192107185)) (node (node (lf 12013756563) (lf 8855392004271011168284) (lf 12013756563) (lf 12013756563)) (node (lf 104465954029718) (lf 6493974572352735019030) (lf 104465954029718) (lf 104465954029718)) (lf 14564384981) (lf 3227927)) (node (node (lf 720662262378037388) (lf 981886979388424244) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161600707) (lf 6494001601647080685604) (lf 14161600707) (lf 14161600707)) (lf 53332690018337) (lf 3375445)) (node (node (lf 88255274414891845003001860) (lf 981890278997311552) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388921925) (lf 7674701315354766327856) (lf 44535388921925) (lf 44535388921925)) (lf 131407143526599) (lf 94567328481320))))) (node (node (node (node (node (lf 286725) (lf 105562444922920) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 8855446067257749012544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495237412451287052) (lf 936853188446388286) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1071984270166999206)) (node (node (lf 112711552966797) (lf 981890281211904064) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 6124994653782087483412) (lf 7449468971) (lf 7449468971)) (lf 6107603027) (lf 132507057856689)) (node (node (lf 3557007381) (lf 94561490010152) (lf 3557007381) (lf 3557007381)) (node (lf 34638576115755) (lf 7969714098252183502870) (lf 34638576115755) (lf 34638576115755)) (lf 15101272277) (lf 3195163)) (node (node (lf 1302559) (lf 918839882200645684) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 8560036937906308562980) (lf 1613893) (lf 1613893)) (lf 1585320401457250336) (lf 3391835))) (node (node (node (lf 1597575) (lf 94567328546860) (lf 1597575) (lf 1597575)) (node (lf 3288670247) (lf 7010429357724455305228) (lf 3288670247) (lf 3288670247)) (lf 8707800064226900869260) (lf 16175145191)) (node (node (lf 1187975) (lf 1026938371845161046) (lf 1187975) (lf 1187975)) (node (lf 62125695688745) (lf 6272613642368306118676) (lf 62125695688745) (lf 62125695688745)) (lf 1531270608053633044) (lf 7986798679)) (node (node (lf 14429642899) (lf 126450682724392) (lf 14429642899) (lf 14429642899)) (node (lf 532533) (lf 7969786155846221561878) (lf 532533) (lf 532533)) (lf 122610245066907) (lf 3195179)) (node (node (lf 12819095707) (lf 1080980466318344244) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 7674737337554715590692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1013430876934635680) (lf 3424613))) (node (node (node (lf 4630683653) (lf 105557411659787) (lf 4630683653) (lf 4630683653)) (node (lf 837764100167843978) (lf 6125012663782550487052) (lf 837764100167843978) (lf 837764100167843978)) (lf 14027448519) (lf 15906676909)) (node (node (lf 2214731789) (lf 85765396955164) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607889) (lf 7010510426915794632724) (lf 132504104607889) (lf 132504104607889)) (lf 52232775721031) (lf 3187075)) (node (node (lf 85232590957989897410068490) (lf 105560230330408) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325087) (lf 7674638252865355120666) (lf 12819325087) (lf 12819325087)) (lf 14832803997) (lf 3309887)) (node (node (lf 123708011454621) (lf 131948912394292) (lf 123708011454621) (lf 123708011454621)) (node (lf 15637995717) (lf 891813892429758502) (lf 15637995717) (lf 15637995717)) (lf 1603338648727339044) (lf 3309935))) (node (node (node (lf 221195) (lf 7113965579) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 7969741114352389636108) (lf 97318390243469) (lf 97318390243469)) (lf 123709085573325) (lf 16040911023)) (node (node (lf 1204243) (lf 1080949679992504348) (lf 1204243) (lf 1204243)) (node (lf 12416606375) (lf 7674737328758622568468) (lf 12416606375) (lf 12416606375)) (lf 999917878962176198) (lf 3260685)) (node (node (lf 18143888187405) (lf 8412580083304722071596) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624206496) (lf 8560081971703559094304) (lf 106115624206496) (lf 106115624206496)) (lf 15101321375) (lf 3260747)) (node (node (lf 12013854883) (lf 8486511182484352008250) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 8560289140584953397286) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 61029942616135) (lf 9060024331)))) (node (node (node (node (lf 548875) (lf 117656804573224) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 8855464093750886432854) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 1071965575314260038) (lf 121509793849541) (lf 121509793849541)) (lf 1908841)) (node (node (lf 7527046286980976582794) (lf 105560230330379) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 7010438369321756573716) (lf 11879702699) (lf 11879702699)) (lf 14295916739) (lf 1085498367919587504)) (node (node (lf 117108525670547) (lf 954857684640038952) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911276699) (lf 6125057705276382412822) (lf 105015911276699) (lf 105015911276699)) (lf 52232909840411) (lf 3326235)) (node (node (lf 6375612447) (lf 1008911876090232884) (lf 6375612447) (lf 6375612447)) (node (lf 13758931139) (lf 7453250307880231714852) (lf 13758931139) (lf 13758931139)) (lf 123710025212113) (lf 3162463))) (node (node (node (lf 1335443) (lf 918828887084204043) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 7674512144379207122956) (lf 57727649128485) (lf 57727649128485)) (lf 1695823) (lf 1908965)) (node (node (lf 1302667) (lf 119853881704459) (lf 1302667) (lf 1302667)) (node (lf 62126769446953) (lf 7674566191972782178324) (lf 62126769446953) (lf 62126769446953)) (lf 121510330785989) (lf 1769656)) (node (node (lf 188437) (lf 918836583665713192) (lf 188437) (lf 188437)) (node (lf 434205) (lf 7674755344256643710998) (lf 434205) (lf 434205)) (lf 999920078253867162) (lf 3522861)) (node (node (lf 14966841503) (lf 117654858416180) (lf 14966841503) (lf 14966841503)) (node (lf 1468229558850871362) (lf 8781587017975575740452) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 7181492323) (lf 3408231))) (node (node (node (lf 11074183301) (lf 116553870114827) (lf 11074183301) (lf 11074183301)) (node (lf 3288703019) (lf 8191048000041778364428) (lf 3288703019) (lf 3288703019)) (lf 14966972619) (lf 62129856929895)) (node (node (lf 401425) (lf 1035913683047612444) (lf 401425) (lf 401425)) (node (lf 1080969475564880016) (lf 6494019607249497178132) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 47834326425623) (lf 3318163)) (node (node (lf 120407060603027) (lf 837764092583641132) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564847) (lf 6493992592248802672672) (lf 1564847) (lf 1564847)) (lf 53332690034775) (lf 3178821)) (node (node (lf 8265006124671624773776) (lf 8043645209526441345082) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14564335813) (lf 999900283486847014) (lf 14564335813) (lf 14564335813)) (lf 128108474425509) (lf 3441009))) (node (node (node (lf 1269899) (lf 864793387331960843) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 7453277316283856453644) (lf 792728653582860428) (lf 792728653582860428)) (lf 16174948557) (lf 62129856913457)) (node (node (lf 10134659219) (lf 7896071240443822080028) (lf 10134659219) (lf 10134659219)) (node (lf 12416508055) (lf 7969930269934786052116) (lf 12416508055) (lf 12416508055)) (lf 1777753) (lf 3211535)) (node (node (lf 86322065875085) (lf 8486457131592242069548) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 7969885240535582031904) (lf 5033746499) (lf 5033746499)) (lf 14967070927) (lf 3490125)) (node (node (lf 1351717) (lf 8043735284817523802176) (lf 1351717) (lf 1351717)) (node (lf 120410416439491) (lf 8560081977201117233194) (lf 120410416439491) (lf 120410416439491)) (lf 108203214782563847118798886) (lf 85771235524636)))) (node (node (node (node (lf 9518817198302440800260) (lf 125353386082344) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1324114368224616482) (lf 5534689831825006821388) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 130305886871693) (lf 7969930296323065118788) (lf 130305886871693) (lf 130305886871693)) (lf 62129454227497)) (node (node (lf 385041) (lf 1035940071326973963) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 8559964871516177481748) (lf 11745452199) (lf 11745452199)) (lf 14430134419) (lf 811091)) (node (node (lf 116558702747794) (lf 94565113888808) (lf 116558702747794) (lf 116558702747794)) (node (lf 104466155454618) (lf 7969732112650693017622) (lf 104466155454618) (lf 104466155454618)) (lf 1558295504352788506) (lf 3195173)) (node (node (lf 4228112407) (lf 1080969471201902644) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 7010555471708161441828) (lf 14295867589) (lf 14295867589)) (lf 123710025113761) (lf 3318163))) (node (node (node (lf 1089541) (lf 1026915279751708683) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 8781316788803793485836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 7449747535) (lf 1630363545429098570)) (node (node (lf 1433735) (lf 1035951066443415563) (lf 1433735) (lf 1433735)) (node (lf 91882494649641645491159056) (lf 6272631656766815633428) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 121510599237781) (lf 1933532)) (node (node (lf 5972959253) (lf 1080966172666970152) (lf 5972959253) (lf 5972959253)) (node (lf 1432179870104141854) (lf 8781587010278994346006) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 15101305051) (lf 3260721)) (node (node (lf 53328528777233) (lf 119853881704500) (lf 53328528777233) (lf 53328528777233)) (node (lf 13893165251) (lf 8560054953404329705510) (lf 13893165251) (lf 13893165251)) (lf 15369789635) (lf 3391851))) (node (node (node (lf 1237127) (lf 119852807651339) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 6125057699778824273932) (lf 26941055082509) (lf 26941055082509)) (lf 16040845519) (lf 110620845065368920025317422)) (node (node (lf 5436219409) (lf 8264916049926136627228) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 7674638249566820237332) (lf 1466531) (lf 1466531)) (lf 119311441748119) (lf 3211529)) (node (node (lf 6862900449933387776138) (lf 1008900880973856812) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1441187619047604256) (lf 6494001599448057430048) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 12913153249393756454942) (lf 3162439)) (node (node (lf 2617548835) (lf 864793390150582330) (lf 2617548835) (lf 2617548835)) (node (lf 118761216065732) (lf 7674728331454972461094) (lf 118761216065732) (lf 118761216065732)) (lf 128108474179749) (lf 3359091))) (node (node (node (lf 80999653353768227677749252) (lf 1008908580172857402) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 936849886958714892) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 132505178579089) (lf 1657386792662138928)) (node (node (lf 10403111059) (lf 864776897476165660) (lf 10403111059) (lf 10403111059)) (node (lf 104465954128038) (lf 8781695095570539806740) (lf 104465954128038) (lf 104465954128038)) (lf 6510288981) (lf 3326223)) (node (node (lf 121506840682645) (lf 864793387331960884) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161584323) (lf 8560226086891635212320) (lf 14161584323) (lf 14161584323)) (lf 8265145767599913156766) (lf 3260753)) (node (node (lf 55528894341157) (lf 8486466149786613104704) (lf 55528894341157) (lf 55528894341157)) (node (lf 981896882577490058) (lf 936849889374634032) (lf 981896882577490058) (lf 981896882577490058)) (lf 131407277777095) (lf 85769020735499)))) (node (node (node (node (lf 1335429) (lf 9329000488) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 6124985642184786214924) (lf 15503515811) (lf 15503515811)) (lf 121509793800333) (lf 132506789404901)) (node (node (lf 647199) (lf 1026937272333533268) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 7453178241490100633620) (lf 16040452263) (lf 16040452263)) (lf 1744981) (lf 1859795)) (node (node (lf 1237015) (lf 117653515960360) (lf 1237015) (lf 1237015)) (node (lf 532539) (lf 7969741119849947774998) (lf 532539) (lf 532539)) (lf 122610379350171) (lf 3260711)) (node (node (lf 10805829783) (lf 981901273039798324) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 7969786163542802956324) (lf 14295801989) (lf 14295801989)) (lf 1013431976714764496) (lf 3490145))) (node (node (node (lf 565253) (lf 102263641554996) (lf 565253) (lf 565253)) (node (lf 102815948431523) (lf 6493929530858903093260) (lf 102815948431523) (lf 102815948431523)) (lf 6375989319) (lf 16175177957)) (node (node (lf 1695919) (lf 1080989262411497483) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 8560027921910960783380) (lf 132504104607919) (lf 132504104607919)) (lf 972894631594852500) (lf 1818814)) (node (node (lf 50031738740763) (lf 981890277923356712) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581247) (lf 6493992588950267789338) (lf 1581247) (lf 1581247)) (lf 15101305045) (lf 3162431)) (node (node (lf 123705863954589) (lf 123152416636980) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503909063) (lf 7969786164642314584102) (lf 15503909063) (lf 15503909063)) (lf 1035953273856082082) (lf 3539307))) (node (node (node (lf 335889) (lf 123154631229492) (lf 335889) (lf 335889)) (node (lf 130304007577771) (lf 7674584201973245181964) (lf 130304007577771) (lf 130304007577771)) (lf 12396644407632502292496) (lf 16175194343)) (node (node (lf 11879587985) (lf 981870486713958428) (lf 11879587985) (lf 11879587985)) (node (lf 3557187621) (lf 7674701299961603538964) (lf 3557187621) (lf 3557187621)) (lf 122609976631495) (lf 3326217)) (node (node (lf 1286173) (lf 7822257251347178405932) (lf 1286173) (lf 1286173)) (node (lf 106115288670369) (lf 8560036935707285307424) (lf 106115288670369) (lf 106115288670369)) (lf 123710025195727) (lf 3293511)) (node (node (lf 11476967587) (lf 8043744288718243676218) (lf 11476967587) (lf 11476967587)) (node (lf 127557846040772) (lf 8560199068592405823526) (lf 127557846040772) (lf 127557846040772)) (lf 1044961022799544484) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 102261695397899) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228259887) (lf 8781623033578455236620) (lf 4228259887) (lf 4228259887)) (lf 132506252353681) (lf 132507192074449)) (node (node (lf 14161240211) (lf 8412724189696705167388) (lf 14161240211) (lf 14161240211)) (node (lf 104465551376534) (lf 828750302432985110) (lf 104465551376534) (lf 104465551376534)) (lf 15101272279) (lf 3277079)) (node (node (lf 990879889489084564) (lf 1008908577555300404) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235342531) (lf 828753601907441700) (lf 15235342531) (lf 15235342531)) (lf 53332689952801) (lf 3391829)) (node (node (lf 125905692565667) (lf 8855419045659984740416) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 7674755358550294872112) (lf 44535388921869) (lf 44535388921869)) (lf 131407143526567) (lf 9060122664))))) (node (node (node (node (node (lf 548869) (lf 112159246352424) (lf 548869) (lf 548869)) (node (lf 125355399856260) (lf 8855464081656258527296) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082885) (lf 936856486981271620) (lf 114912724082885) (lf 114912724082885)) (lf 1044962122311188646)) (node (node (lf 6346382602072256233604) (lf 1008911876090232843) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 6272568606372032331796) (lf 4228243495) (lf 4228243495)) (lf 6107619411) (lf 132507057660081)) (node (node (lf 5704491029) (lf 837764092583575592) (lf 5704491029) (lf 5704491029)) (node (lf 34638576050203) (lf 8191075027137100775446) (lf 34638576050203) (lf 34638576050203)) (lf 1777877) (lf 3244315)) (node (node (lf 2214846491) (lf 954868679756480564) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 8781397866791225835556) (lf 55531042086981) (lf 55531042086981)) (lf 12986944728738332016672) (lf 3473755))) (node (node (node (lf 1204363) (lf 837764092583575563) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 7231790286609372577804) (lf 57727649128487) (lf 57727649128487)) (lf 8707854109071898132620) (lf 1908967)) (node (node (lf 1302673) (lf 1035945568885194763) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 6493974571253223391252) (lf 35737416605737) (lf 35737416605737)) (lf 1531272257522401300) (lf 15638143161)) (node (node (lf 14429708439) (lf 7113965608) (lf 14429708439) (lf 14429708439)) (node (lf 532525) (lf 936849887629803542) (lf 532525) (lf 532525)) (lf 122610245001371) (lf 3260715)) (node (node (lf 14966579355) (lf 981902372551442484) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 7674755351953225105444) (lf 1630279) (lf 1630279)) (lf 1859683) (lf 3506533))) (node (node (node (lf 10000375941) (lf 105562444922932) (lf 10000375941) (lf 10000375941)) (node (lf 837765199679471754) (lf 7305604284502109274124) (lf 837765199679471754) (lf 837765199679471754)) (lf 14966989007) (lf 15906480301)) (node (node (lf 3288473613) (lf 837755296490520604) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 7674593213570546450452) (lf 864788446912544912) (lf 864788446912544912)) (lf 52232775720983) (lf 3195139)) (node (node (lf 102815008792731) (lf 1080969471201902632) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564859) (lf 936849887898239002) (lf 1564859) (lf 1564859)) (lf 14832738461) (lf 3350935)) (node (node (lf 864779649745649808) (lf 7527136375461634375738) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14564335815) (lf 909828290939273254) (lf 14564335815) (lf 14564335815)) (lf 1603336999258325028) (lf 3342703))) (node (node (node (lf 352267) (lf 9329000500) (lf 352267) (lf 352267)) (node (lf 130304007577765) (lf 8560036924712169029644) (lf 130304007577765) (lf 130304007577765)) (lf 15101206735) (lf 1080995317645164718)) (node (node (lf 1543675923) (lf 7084387479601361141788) (lf 1543675923) (lf 1543675923)) (node (lf 12416606359) (lf 7674755343157132083220) (lf 12416606359) (lf 12416606359)) (lf 999917878962176150) (lf 3293453)) (node (node (lf 88521223397525) (lf 864785693569187884) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 8781442900588476366880) (lf 1597507) (lf 1597507)) (lf 122610245099727) (lf 3342667)) (node (node (lf 15235080355) (lf 8855446063959214129210) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 8781695105466144456742) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 61029942616103) (lf 126452897726475)))) (node (node (node (node (lf 286739) (lf 119852807553035) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 8486529217773582450784) (lf 56627600613411) (lf 56627600613411)) (node (lf 130305886871749) (lf 972891881070067792) (lf 130305886871749) (lf 130305886871749)) (lf 62129454243941)) (node (node (lf 7527046286980775231620) (lf 1080969471201902603) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 7453160227091591118868) (lf 11879702695) (lf 11879702695)) (lf 14295916691) (lf 1085498367919390896)) (node (node (lf 117108525670533) (lf 963864884028997672) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911211163) (lf 6272631657866327261206) (lf 105015911211163) (lf 105015911211163)) (lf 1558297154224275530) (lf 3178785)) (node (node (lf 2080595991) (lf 1026926274868150324) (lf 2080595991) (lf 2080595991)) (node (lf 14295802051) (lf 7674611236765148987428) (lf 14295802051) (lf 14295802051)) (lf 123710025212065) (lf 3211615))) (node (node (node (lf 1597587) (lf 954857684640038923) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 7969660049559096819724) (lf 7046766629) (lf 7046766629)) (lf 5436465227) (lf 1974505)) (node (node (lf 1433739) (lf 1080983764853276683) (lf 1433739) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 7969714097152671875092) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 121510330785941) (lf 15571026104)) (node (node (lf 270359) (lf 1008908577555300392) (lf 270359) (lf 270359)) (node (lf 368669) (lf 7969903249436533407766) (lf 368669) (lf 368669)) (lf 999920078253801626) (lf 3178801)) (node (node (lf 1318945) (lf 1008926169741606964) (lf 1318945) (lf 1318945)) (node (lf 1468229559387742274) (lf 8560289139485441769508) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 6913024067) (lf 3309929))) (node (node (node (lf 13221666949) (lf 116557561364532) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 8781343810401557757964) (lf 26941055131661) (lf 26941055131661)) (lf 16040714443) (lf 62129856897071)) (node (node (lf 663569) (lf 774704901304713244) (lf 663569) (lf 663569)) (node (lf 1080969475564863632) (lf 7674611227969055965204) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 65427317907527) (lf 3350935)) (node (node (lf 120409073885339) (lf 864785690750517292) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564831) (lf 7674584212968361459744) (lf 1564831) (lf 1564831)) (lf 53332690001951) (lf 3195205)) (node (node (lf 1008911880453079184) (lf 8265006138411358617658) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15638077637) (lf 1044936279760633894) (lf 15638077637) (lf 15638077637)) (lf 125909316706469) (lf 3457393))) (node (node (node (lf 1400971) (lf 864793392365174842) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907620) (lf 7674638245168773726220) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14027432081) (lf 62129856716849)) (node (node (lf 10403094675) (lf 8043645193033766928412) (lf 10403094675) (lf 10403094675)) (node (lf 12819259543) (lf 8191291198819703324692) (lf 12819259543) (lf 12819259543)) (lf 53332287348821) (lf 3244303)) (node (node (lf 121506572230805) (lf 8855392013067104190508) (lf 121506572230805) (lf 121506572230805)) (node (lf 6644359235) (lf 7674755349754201849888) (lf 6644359235) (lf 6644359235)) (lf 14967070879) (lf 3178833)) (node (node (lf 29140078370853) (lf 8265096213702441074752) (lf 29140078370853) (lf 29140078370853)) (node (lf 8043708269824413548682) (lf 7674755355251759988778) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 131407277777123) (lf 864776894657298443)))) (node (node (node (node (lf 1106053) (lf 125351036780555) (lf 1106053) (lf 1106053)) (node (lf 1324114368627277863) (lf 5682263784414951669772) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 114912724033677) (lf 8560226107782356140102) (lf 114912724033677) (lf 114912724033677)) (lf 13282160193960349040680)) (node (node (lf 647185) (lf 112157300195339) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 6125012668180596998164) (lf 12819226795) (lf 12819226795)) (lf 14698569923) (lf 811059)) (node (node (lf 116558232961156) (lf 102258474123304) (lf 116558232961156) (lf 116558232961156)) (node (lf 104466155389082) (lf 8560027923010472411158) (lf 104466155389082) (lf 104466155389082)) (lf 12765570287405265141786) (lf 3162407)) (node (node (lf 6375596055) (lf 981896874993221684) (lf 6375596055) (lf 6375596055)) (node (lf 15369609413) (lf 7305703376888051138596) (lf 15369609413) (lf 15369609413)) (lf 123709890961569) (lf 3342687))) (node (node (node (lf 106501) (lf 1035922479140667403) (lf 106501) (lf 106501)) (node (lf 90068884478223274941366282) (lf 5682272791614206427148) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 5302214727) (lf 1630363545429098538)) (node (node (lf 1695879) (lf 123152416636939) (lf 1695879) (lf 1695879)) (node (lf 91882494649641645356941328) (lf 6493992585651732906004) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 119311307415701) (lf 16040845503)) (node (node (lf 729109) (lf 918839882200645672) (lf 729109) (lf 729109)) (node (lf 1432179320012783646) (lf 8191327228716233981974) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 14832853205) (lf 3309873)) (node (node (lf 6510092321) (lf 1080983764853276724) (lf 6510092321) (lf 6510092321)) (node (lf 15503777987) (lf 8781415882289246978086) (lf 15503777987) (lf 15503777987)) (lf 15369789603) (lf 3441003))) (node (node (node (lf 1368199) (lf 119856096297012) (lf 1368199) (lf 1368199)) (node (lf 11068262641749675245580) (lf 6272631652368769122316) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 8781650092566125297862) (lf 13503521126143666798638)) (node (node (lf 10805715085) (lf 837755296490618908) (lf 10805715085) (lf 10805715085)) (node (lf 1466515) (lf 7969786154746709934100) (lf 1466515) (lf 1466515)) (lf 122610110881991) (lf 3227913)) (node (node (lf 8043492070650799079562) (lf 94565113954348) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 828753601639006240) (lf 106115691389105) (lf 106115691389105)) (lf 12913153249393488019486) (lf 3211591)) (node (node (lf 2885984291) (lf 8855301948771138011194) (lf 2885984291) (lf 2885984291)) (node (lf 127557309087940) (lf 7674737338654227218470) (lf 127557309087940) (lf 127557309087940)) (lf 130307497435301) (lf 3391859))) (node (node (node (lf 81000833945388945089052676) (lf 1008908577555300363) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 7969885229540465754124) (lf 1433647) (lf 1433647)) (lf 16175079633) (lf 1657386792259289136)) (node (node (lf 12013723795) (lf 8855301932278463594524) (lf 12013723795) (lf 12013723795)) (node (lf 104465954128022) (lf 6051252714582900473878) (lf 104465954128022) (lf 104465954128022)) (lf 123709622509781) (lf 3162391)) (node (node (lf 121506840682637) (lf 918836583665713204) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235326147) (lf 8781587015776552484896) (lf 15235326147) (lf 15235326147)) (lf 1843297) (lf 3293521)) (node (node (lf 88253503491431971867082756) (lf 8265123235300205346880) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 981897982089117834) (lf 1044936280431722544) (lf 981897982089117834) (lf 981897982089117834)) (lf 131407277777063) (lf 1080949679992307723)))) (node (node (node (node (lf 1597573) (lf 131950455947304) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 6272559594774731063308) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 130305886822541) (lf 15638257893)) (node (node (lf 647215) (lf 1035944469373550603) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 7674539170375017906196) (lf 16040583343) (lf 16040583343)) (lf 1531272257522516036) (lf 1859763)) (node (node (lf 5838725143) (lf 119852807651368) (lf 5838725143) (lf 5838725143)) (node (lf 483381) (lf 6494019608349008805910) (lf 483381) (lf 483381)) (lf 121510733439179) (lf 3309863)) (node (node (lf 12819112095) (lf 1008922871206674484) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 8560081973902582349860) (lf 15369543813) (lf 15369543813)) (lf 1013431976714764448) (lf 3514795))) (node (node (node (lf 1409392645) (lf 102258474123275) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 7231799293808627335180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 7449731143) (lf 16175177933)) (node (node (lf 7600842271574581133446) (lf 126450951569419) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 6272640663966070390804) (lf 106114751766673) (lf 106114751766673)) (lf 990909030104334484) (lf 15973728446)) (node (node (lf 85231410240267290920763402) (lf 1008911876090232872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575599) (lf 828753601236353050) (lf 12953575599) (lf 12953575599)) (lf 15101305037) (lf 3211583)) (node (node (lf 123708011454623) (lf 1080987063388209204) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486466157489704943750) (lf 8560081975002093977638) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1876069) (lf 3162479))) (node (node (node (lf 145138219352068) (lf 125351036878859) (lf 145138219352068) (lf 145138219352068)) (node (lf 95119232770189) (lf 8560027917512914272268) (lf 95119232770189) (lf 95119232770189)) (lf 12396716465226540220432) (lf 16175194319)) (node (node (lf 14027071633) (lf 1008892084880834588) (lf 14027071633) (lf 14027071633)) (node (lf 3557072917) (lf 8560145015501272629268) (lf 3557072917) (lf 3557072917)) (lf 122609976631447) (lf 3178765)) (node (node (lf 18143888236565) (lf 8264979109117012951084) (lf 18143888236565) (lf 18143888236565)) (node (lf 869299194036617376) (lf 7453250305681208459296) (lf 869299194036617376) (lf 869299194036617376)) (lf 15101321435) (lf 3342663)) (node (node (lf 12013838499) (lf 8265105217603160948794) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 7969930279830390702118) (lf 1663051) (lf 1663051)) (lf 1062975421309026468) (lf 3219847))) (node (node (node (lf 112711552868493) (lf 102263910383674) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 5682272796012252938260) (lf 7449485359) (lf 7449485359)) (lf 8855446076609906966672) (lf 132507192074417)) (node (node (lf 7748434236364146507923) (lf 8486511165991677591580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581241) (lf 7010483406417541988374) (lf 1581241) (lf 1581241)) (lf 15101272279) (lf 3293463)) (node (node (lf 990879889489084556) (lf 1026922976333217844) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161633475) (lf 7674593222366639472676) (lf 14161633475) (lf 14161633475)) (lf 53332287299617) (lf 3473749)) (node (node (lf 125905692565637) (lf 8412724209487914467392) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 7969903263730184568880) (lf 42336231399437) (lf 42336231399437)) (lf 127008828350631) (lf 3489988619))))))
set_option maxRecDepth 524288 in
private def p26997 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e763cf879c8f131e7c3c447818f3e1e023b6c79f0ed91ece3e887b88ed71f443b5469b8fc61a6a3d8c7e30f651eae3f187aa8e8f1d1c3e347af8e8e1ec23cbc7470f2d1de63a387788ea71d1c3a947958f2a1f123c9c7950f5d1d3e3e187928e231f0c38846c78fbe1b1a38ac7df0e9d1b263ef87148d371f5434d40158d920052363c6c700291b0e36180149a970c1c0c882830665070603781c098d301bc6344c6b80de31aa62ec04d18b90fbe03883ee811f01ac047408b80d6022a1f8c07107e10fd603883f4843f015c10f424780de091a11fc06f047d09060378240848701bc121424580de0912044c06b0111021e0358086811b01ac046412980aa04a2610c06d1841055e036815682ab01b40aa4d49853e3302613c0d700d602240438c270391351e28086a89a8b09f40688353055d310632384208fc3165462045518aa21f8419b4cdb8342164c0e44c978b26072a1dfc059077d1d1625a811a8e831e543a2471f99b61c7a38dc28703220c1c64b83370e361f643a047678e8e1d9a6a1c6df0e071f7438146e784f6031c64b824f0dcd350603180c704aa010403a4d3f8c4a0b3269ec02f074934ee0ce80be98570ef427446f180de30aa050c6f1014134e60708445017d34de0708d35888e02fa699c6cf00f134c6337845e9a5f0d440e74d2d80ce32aa695c7550da534a603486cd1a0d349e3eb87ac8ddb02843b186ec9a030db46804d258502325a691c0e11a3d34863ab87638fbe1d8a68fc06f051a02fa1f9c07107e51bae05086eb0fba1b4c02f800519d5347616180be9a3703740e44d19800e0eaa1fbc07107ed345e02b828f017d34460c880651a2134560fb8d13864a0aba688c0eb1955343e23780be9a1b02ac1664d0b8b7e0812684c03700f133f6066843719f9315611282b518aa325a683c42f06da0eb2682c0cd087a17a467e4d0381421bac3ee876f08bd1bd637a80a09a0318c41f34c378afa30da67fc6d70ee533f611886ca99f71bac0504cf981421bac3ee86d300bd33ae64c82128fc333ac05047d78fc21f5c34d46e780ea1b9c38f4cf78d120b3267ac76f08b933ce026811099e31b5c3994cef8afa1182676c185014e02e432c83350cd20d441664ceb8de21d0e3e1874299d31a241654ce784920b1a64fc0150142327c36347298f2a1ca2652c06f1949339602a81ab09b204a266ec19100ca33723a8c7d90ea1338e0ee827099c319fc61e475f8e8e1d7a66fc17318b13376199813f0e8a336e3ca870a8d9f1b3c0504cd98092097c66bc1dd0401335637680a099430c1c0508ca1027d30de0508461186e1baa65fc04d197d334e36b86e2846b0c1c11a4cd1890e15342884ccf890a127a666c0670469332e190898099930c7c19289d4998f1de43a386e8998b1ca4373c7950dcd23a618f88e88f0b1f843c246f38de602823bec7e10ef9330e0e283649923035c6484cc1889202fa65fc1db04011c8e3ee8722997b07642f58218995b1f6438d46d78fb21b5a655c0a1195a0482398c0df0b36073a392c7250e620ac2370c7df0dc1324e64982b08eb3019c0ec8cb5046e1c6438bc7df0e491b3e37587dd0dbd1b363af80a10d9e1bd2362c7170e3e1b1436686d30eba32aa377c6ef01411b2e05086eb0dde1b1436586d30eb232ae655805e997702841d686ef19731f643ac4cb78e3e1e543ae4cb583b2084a659c36d09a20eca159c2b3014132c603a82af0dc21cc63ef8730995f01c422180be8df71f6437d4cad8df61f6437742b38de60acc39bc6cd0e6d32ae00383ac992301ac0b98c908def1f7437b47098f861c224a4c1f5129132a61ac81c6993b327438b4ca78fba1c5a382c7df0e0932960ee82468eab1f743aa4ca3814232863828c9f8fbe1bb20acc06d02b11bf637e87c30e3932763ee86d2841701bc1054c4780e2311a64dc6cd0e3d1ed63f087b499331c7c05086cd0de5082e14b82428407080c00e820a82b701b40ad4c9783b208420adc0f502b532561578c9381421cbc3ee86ea9923011c04347cf80ae0a6c0ed821e8da31b443e74c8f803e00c41004c8d80da056a645c65d0d7532261ca8c878a8612e2642c4fb0d59320e0f281e70d4501f62a3807c9903141c63fc6270d511ce63f0873898fb0bfc3564c7b98ee160a63ccc49006525ce156897298ef1df43f0879898eb14e435a47838fc61e0a639c62f0d5131c618a831705b20902637cc6d0d450af616282bd017d31b6016802f0b7907060f58299048101f60e0807d02fd31ae14b823e98d30a541204c678906127a632c1df03ba0c62631c3150632318603781dd052e090262fc4e309ba03fa62ec0f1022130d61bc8c3498b701c4225837907ed3166076811098af0444016820698ab1c5c3ee872e8e7b1f7439e4c53815602ec0e44c518eb6313e3e186fc989b17c43514c4b816202dc0194c4983be07843514c47889a0fda622c455017d310e079849a9883111c3c6c1a10ae907463ee878c8397074405381ca8d6314243584c3f8c8e1ad261ec0dd18770d741664c3988ba1d5461bc7dd0edd30d6038844b07dd30ce2cc86b48b1f06840e4858f0d6930c60388373080e110c1f74c2f8c8e30b62a386b498570a641214c2987c218e23d1c7e10f45309e3238c258a7e1ad2611c46708f202fa610c0fd02ad307e246848f006530762a684870a1d) (q (ReplayFast.packedGroup 6 0x1d270cc075198a333267fccff08bd385e0378297017d38562b48c8c81cf039c0758a168837106c045864108fd384e36386d49c230144707c5d5040d383602880329c1716e43514e0980fe09c2703c27903ae092c11b4e05887e17941d64e038cde0ad2635c30f18d50b3e13480d901150b2616780a9059138061b181750d6937fe19c82d3062537f62a38085030537ee30986749bf325f4195895e9bef16a42e24df5890613bc25047ab8f561e826f9c7a30b8937c629e84b89bdf18a43554ded892214b26f2c0ef02a9045608d801b0229378e2458c889bc3122c25c4ddf8b861e943db4d1d8c7a1a4a526c6d10ced28de29b848b097523063be87a30b861a5424f48bf891612fa45cc62b0bb122d60a781809157122425e48a7891212ea43dc1c506c520de29d87e68fe71e642c047e7829e14b23c5c7150ee11a660db858888e316dc2da803286130c2435a84710f0e1ecc6f14309861222d42a08de088fb0aec68e447180ca01a43c5848108e21454455447191720c2445a88bf0f161ae432f86610d7a1a643f3806100ca01a40318067092e124424c83bf114e11f429783f108e216840cf8dd5149a291c2688129146d11f624c86b90cbe198435e8529034a1fcc05f815508fa0c3c2d08dd514d11fce330865f017e06f423e85a08387198405f41bd838606f405f478b91720c2445a88bf0d321ad43c58641115620dc2968321065e21ec0a787f2917f0194034854b0abe158445588a7090e145a45cc309116a1a643c588ab0abe1af435c829f0cce112444fc5090b392256333888b853e1af2430c5030b391e2e18488b50d3201940348dd90a26145444f854b0902121c45384f709ca167439dc3c109711a6603280690a6a14f44558dd9113d169e16083648613377c35a8ddf00ca01a403385a70f7a1eec39d876d0f121e2c45585130a2a37642a58699113e1af42a283310fe60c241948de48f1701a403185370a7614e444f87f3112a0ca41978ddd080610144458837118211641c382c111721a4a2d3c8bf00ca01a403386390c76192c2d386970d721aec2a583311bda22ac289878b0e760c2443d833b11160c944304ded80ca01a4033853b0a32147428d87f30d462d04191830b10f522e631588b89bc31fcc19688609bbf377c46086411bc137ae2838c729bd30a646f3c1dd0481377e6ef8de29bbb01a40318ddc9bc701a40338de31172191441b88bf0c72192c35d8321064e379643d833b1115378e45f8ddb80d2019c6ed4ddf80d2018c3dd876d1bbe191c6f0c837065621826efc8951bbb116c2014ddb8b5618ea6ecc4850a29375e3ae8cb919361bbc00582129bab01ac06b80be9ba7006c100407d8a8e01f405f806b02fd349e69385ec9ba3012c0444dcf860e0cda6e6c04d040d372e37087569b93033c06180cd14dd371e1b68d2b875a34ac02f4dc588a2066c26e8c210a4a070c2ba4d358342037c69a4dc389a21f4462881209b8300f4066823100bd36fe13e83530de61d041994dbd8a82060a6ddc29106ae33da2b3c567092214aa6dcc1a301ea05526dbc647085130862928c209b6b03bc0cd816702a936ce0648043080201e2392c24b03ae1c926d8c19d06b6073a6d5c2931b5536be01780f101e60efc6d6c5fb0d4536ae34082cc9b5316f43514b2f81ba32440b9804704d2022408d85430d692a3e547812d026e2cba547ca8f02622ba26d3c5450d6936962b0859c9b470b9c6d0c37d06f61a8a6cfc75f0755328603382831941367664e8212883310640bb80889ac7067c6b14d9b8cbe1ae26ccc075064204fa6cbcc9d042132de65b821499ef038467b4d9588a20efa6c9c4330f3d364602a81a9017d363e36e877908c13636149867f059534ee02a8d3a9b17099c35a4d898c7e1ad26c3c307032204fa6c2c2d30631360e32082729b030a440d68d36988b06b46224d7f89f212246444d7d86d20eaa6bdc4c3025135260d480551a9135e600983ac9aef0bbc3514c45853e311265bccb7076135d62e686a29ae7100403b4d718bea0efa341c6830d6935be06d8179083202226b6c79f0dea1b4c3af8d1900bd35ae26881209ad3057408c4d6782ba04426b2c371077d358e0b981c69ac3008c1004d5f8986178c1df426b84d61ad26aec301027d082662482089ab732746924d598dae017a6abc3690759355622283be9aa711dc3494d51853e353e22980be9a9b11b4349472584f21c9411b4d398f06143a699c0f30d4534c62ea820286ef0ddc1ba86a29a530124135841f011534460c9879e9a13158435c4d05822e15140bf4cb1818e010412a8cb09a0309243dc4c27808e05cc6134cfd842e33ee65b83ac99db11046764cb180c632c2373c0630dcd33be0318d32996703546984c5780d233f262ac27b1a091f8e21b8d288fbf09ec62a423580ce08d23eec0cf08b91f6e2198cee8fb301a46804559888215623eac2871a211f4621c8cb28f8f013462b47c580b234e23e1c43107591efe0318d088eb30a043ac47b9809a080209fc065027d01e60318078846f019c11b414180ca05020a2c065028901d6031807487cb01a41f2414380ca050a1f1c06907c501de03180768473019c11c43e780d20f9a3d2c7db0f4900563ec80148f3f1f7467d46c38fba1b0a3b0c7dd0f7d1d2e3ee87608e931d2c3a4473b8e961cea396c74b0e59) (ReplayFast.packedGroup 6 0x2bfa401c05700aa008400b81330a0e045c54a8a850452200a42cc5471b11214631e85d890970154545481f80461ff43538eca902b1b4c3aa83aa901b372c03b48078a7613323fec2ff0d55133632286b48047161c22c805907b618b43fe84cd1096015c00b80230d5a081c4038b5b17020d741158bbc900f088c1128eeb06ba2e723fec84b0b0e116402c881107b60f54317862d0c4e18341c2881f102a20643fe845b0b52201c2e183950f4e202c3c0810b094d13364258587099a1aa405980a5039e005c0118b5b04462bf477544cd816602940e7805900aa008400b8803160a2db409684cd155e3b9408b44cd88b20164408880d099a0f6c1ea862f0c5a189c3068385103e205440c845b0b52201c2e183950f4e39dc405484b96f231f42c384590166029402c80170046073c42583db0c5e224431682071dc62292425c85909e613d44288ee51095224622c805907b60f5431688b11176116c448839509ea2272771c1f3014a02d41668055044a04c458848738d0a1ad22c3c58710e62aa631686a890e73b8c05980a5039e2aa42c380170046081c4528ee71dd6088c4394eeb80aa2c540978b509dcf02cc05281cf114a005c0118207016a00845bc82231dce045c63982cd1dd3089409b8ab69dcf02dc05a80b3014a3b942ba848b18e63224166847f044a2e6a5bcc81116f213cc772880c914b005c011820700422d6c7748ee7022e3b9445284f3102221640f988b096b7015c02a8b1d025e2d6a774c05700aa04c409b8a849dcf015c02a8ee6914b005c011820700ae01544068851114a07cc773c13116193b9602c8055091213a25bcc81109ea202a59bc22504462e72554caa905fe161c7728055166e02cc05281cf025e2de2772c1311dc6015405980a5039e04e45834ee385fe2aa257ec62d040d2aa62c386ac95172aa4097813315152aa6554812d15f93b8610c86fd0241200e40881b710053b460978133152137d602c80570cba1822439c803064a1ff22c3ced10d4e13b46a3850710e62034408880b05fe200c0db85870f321df46fa87fc9dbf08a41188b549db30964163487385fe21ca43ac33b06c921ce0108017022e02cc05281cf1dae21d476d8873063a3b62439c873021620f276ec53b0d693b6e02b8ab104522a8a43acedb10ea0c7c42c4ad995b208a45604edb836e3b66421886b863e21aa76bc05700aa0d1c16982fc9dab08a45bf4ed18d560f4c7658ed09da708941118b929da302cc05281cf00aa2c9c0978b689d9f16cc3034ecd8c52081a765c05700aa0cf417d4df5821637d2764c6bb06ae1aaa763c27b19d53b1636282129d87091c760c2d306293a960d184db0251350e064819302c614346b98d431d493afe29d81829d7b075475dc28904253ae608b81111d6f151425c4eb588ba3ace6ac87729d63007c012802b0062307c25e4eaf8bf23482756cb65044a2d72755c0bb0156073a754c1e304ba31a2753c37307dd3a96074816302813a8e2928c8c9c330c1c1278ea3027e000c0078e189d471c2c38487290dca08d400280749d4314340a24e9f83320a2c19b4e1984f2386274ec18f01d6048274dc1970de53a661c086a29d2f00740884e9585020862749c04f074a12dc1ed4de582da3792748c19502410fa629c83e90acd260e19289829d1f3a2c3514e8d82fe36f40778c8c9d17113c744c38107e11cee2b084f70b3a122439d84e493431ecc3c348f982520bf2470c8e1020a042c47c48e191c2041c4d04e8780ae087c01480be9aab197435c469789121a8a1ecc3d91aaa0f72170c69705c13a162d585c29d070cf435e4e818f9619da73fc6b302fe05f4023808a9cf716cc73d4ddf8b56377c31a4e7d8c9a16b431a4d9d8c8e02141384d3d87220e7c0194841803634f23e6c7a50f9920a66ce805e904b209442088289cf718842ec4b2b8a021ab2521c07100da14ec2974a3f9656290c1fd8a3e96570ff41ff8b2a9cf313fc35648258642209273bc781093d39d60358027003201b408b81809ccb14d47324825863e2092739c64b0d7539c6035801900de00a410382729cdf01ac037827104da191472c4e5d80d601bc1608e5c9cdb1acc138484f80d601b4427484186562102735c53d09ee229a734c6590f2a1bca733c5ab0b893996038806d0abe14ba427c541038a05fa3f8c6150b891fb63f68107020a213a3f6c7ed02161fc2731c48309e21282682c06b004e00640368d0502f53986359817e9cbf17bc3514e5d8c8209c272dc0af01460b326e3c4371b8d396600c8029040d14ce038806d092215a42994e5790de0c944204a4b82ca057c5254e558d9a0eaa729c29503c6087a728c28f1a41393e025808a9c9b07a40f586a29c97019c13c86f29a43076c10f43e7886e0db41d98d2107cd392606e835d058d391e21d836d0bd60eca722c5eb0761390e1f883f70a7237b2720c06908721e7a71fc231179d38f614381990ddd38ee11181d503ed0dee270837b077d38e60d2830f02a938de06e8e35833e02fa207c40f0d6938ce344835d059138c606e8e2f834202fa716c28d1c59342e1248d0a9c5b0964715c1dd047d171e2d585c69c530ff41fd8a269c4f28bc712c1311429388e06f80d714591c9631887249c4300dc1fe80769c3f14341f14e19849e38625dbc27f176d1cae3a3872a9c3b013408b4e1b8dbe))) (q (ReplayFast.packedGroup 6 0x1fc41fc86b300d2018c3228641117a376c3dd876d080a0e141c388a10fea0224192831f0ff3223c440881307e6113c19d86be88370cac20d47f5803e011c45f83f48f0f02a4055824100620fc2289c40304a6152c289476b88aa0a6405f472d902e07d43fc46398bd6182c18445138656106c3f886b300ca01a40318639107618f441a8ddb0f761db43c484050a260e141c388310e5a20ba31cc7f10d66019403480630c8a190445e8ddb0f761db43c484050a260e141c388af0e5a228220dc8c30c8220e2201c2530fe21acc032806900ce18e4419854b10a61e1c28988ad08061dac3cd832b0fea20b441c814f0abe22dc22d8585035e05fc131807b01022d045a1844d0835203e22d8580880718e403488530fe21acc03184028f0f18e43f886b300d2018c3c3876b0807377420188b708b2142440785a49067094c419885290ab0c9418f886c90570c94195882a90a718e4192888c9067094c31c884d105b0c7c43e4827863e0cac41347e9865a1fa2407c1c50feb0cb43fa47e986561fa23ffc32b106518e618f83250fe20cac03480670ffe1914415882706761af440787bb1ce618e2407c54b00ca01a43b687891bba144c419855f10611ffe18f83250fe201a40318067105a18ec3db87bb0f4a1db43c48ddd080611643ff880f110e21dc426c33b0d79204e0a78ef0901f1acc44f47ff80ca01a42a585130ffe095c409855f101d20b6032806900ce1a542d5887911120cec35d86bd0c9618e43dd876d0f12377428a87ff8ffe22ca404c61f0d560ba430247f18fe2191432188088fe31fc44498647065620d23ffc55f11511fc63f887ff105a18fc424c32b107520b63ff8809865620b23ffc6410c8e22623f8c32b0fe2191c44b8ddb0b561edc3d2825710111fc641c8ddb0b561edc3d282570ff11ef616982f48a2f042c731425783e61fc2129c7bd10d2095c12988490c8e1ffa129c25310a6217c034806308061da43d88e7c84a7214c42f87bd10d2094c424845b0a2e216a129c2570f7a21a43388647104621946ed85ab0f6e094c3d285c48a2f116428b86b31099214e3de886904ae19143ffc82305521ffa426c55f113d145e3de886904ae01a4031806710aa145c424884d0f0e1dac201866f0f6630a2426c855183a216c784884d0a061acc03280690a2a144c24084870a9637c4429859d0782139228bcc1d10b62154784884d0a061acc03280690c863224235885f10ca12042ce8ddb0a961eec3c485169e1301940348dd90f0e1ecc784806500d237643c387b30ed61ef4434825700c6019c201866f185330a44324c1d90aa01940348f0d0f0e30746ec884c983b215403280691e1a1e1c60e88530a26152c28a84810d66141c25c84e5078a1aa2786c7bd10d21dac3d98ddd1e132124321885f1cfb376c43247bd8d66019403480630c7e18f4432884910be376c3dd876d0f1210141c28387109a39f442d87bd10aa145460e848110a637ee27c84b88f7b1acc432863d10be376c3dd876d00d2018c31f8849080a0e1c42683850e5b122c28384b884af018c0338dfb10d2190431e882310ca217c6ed87bd0e5a095c0f887fe9cfb01940348385070e21342818f0d097137ee4328e7d0f7a1cb46fd8f09061137ee73e87b50f961ffc3268dfa9e1b1204245851510a93c2673e87b70f4a1ffc78488230c8a191c42f88490b5618542e1838719022132784c7ff00c6019c78482570d5607c430f885e9cfb01a473e8ddb0612217c30f86450d563c244114f0b867a1aea784c2ff064e2112783c02d0036081a782c79f001a0eaa781c35d1dcd3c062278eff8532199a762c8911d893a560ec8e949dfb013408c45c7870e171a77dc53d09753be607080dd0b453bde2d9860298c70c6412c8c629d4703f47514ef583aa0a1c1084ef384b217540ee82049de3122c2964eef8b7600ca776c36b07f60f8a634c1e318d13bae163864105993b9e06e81c7039e0b1c1668ee58a82226a178c07100aa0bc464186a3070200ca771c01f06e63ae276dc69d1d97320c75dc28f043d1e2e2008043019210c41b4878b1afa1d5c65c87150ee60e2427a845c8f17100402180c909e213cc1c4878b08b9327e03280eb031e327a6c4c369086210040218db319de1b8c08f8d6199720eaa011c54b0045350e2f58eba9a57150c25f4cb58e32084263dc591173b142c2ba4b798a4e055a5b6cccd0e52392a5adc49b0d452c2e35082fc960f0c9c1584b018d6a1a141654aff8a72109a00bc0171ac103160b280c495fb019c0ec86c6818b031403b4045808a350a57cc53f1b1122ee2a18489097d200e12a8078883b107440148b183aa0842452c35d19ed228e0ec8cea913b0a0465a489b8c821ad2425c0b5014a0b3240fc69d09d120463b18718901717546e64803883e1ad22c3c647010a10aa251c359039d008e01184a30d4e207c05980a50042005c0e7884b0a0e045a251c0230a02008c2838803113604b409780b3103e02940e7802309da161c22c80590042005c1eb83851022128c08b8edb1015128e2418c7b094520460108017022e3b6c408489b900604b4097802309da161c22c80591146141c1eb889b070a160c63b84a69123004c0028d2a9007161c06780b3103e02940e7802300b2015c02a8803160e2c245808af9045210c42f486c5042e0a241438b0b0d6e) (q (ReplayFast.packedGroup 6 0x3c4622683f0917318f445c4f0f8cbe11a4345474d877a0f6a361c6c30e9a0e2a2eec5b30bb93c361de86029e1305f40c080d701153bb62d986a299d333a47764ef385b20c4a776c951064e261a76fc2db0625334609482fa8fe733442a687f29db70fcc6ecc44d1bb1241648c832712093b3618a831700de0b6a75ac06d00de0c5a756c0a3015a073c6824ea5815615d216dc2d905b600ca747c31700de3a3a751c33b06c53a860be81811d33035c0e74e8f867631c446183169c130b4c1a38e0905f93a362ba84550d753a1618981c10d4539f61b983f09bf712242a28dfa9cef141c5544e73890212e2722c4891bf5390e31e86b4948b190c5224e3b9892080247cc2d306260c546348147029623e271bc2d3068e0c5270cc2d3068e0c4a473c32511cd382663483129c070c6418a8297048124461128bc883eb07d4488461d8c7a16cc30e85d89bef0b4c6eec3430625376e028804d097d2fbe31e8bee9b5f0b4c3514d6385a60c6a616cd6312ad10267428e770f4d0aee15d863f0812213461685219b5e1482409c1f503e62422290c521102536be192832d1b5d102631f840885770aec6cd83f29b9f0e1c4604971865625c2043c0d7010d0aee15d863f0d66373a6ecc44f0d71373e35e8d9b0d720fc4745837f0a5a0c3435144a7894e1e9a6e1c2ff05e90aee63a82ba9b6303741638d738172071a6b1c3271325356614c83128fcf11b4312868a85770aec6b18d73109a1f9c6ac4daf865623426b9c7e7109a204e467832711b11f9e29d88131b361f9a6b1c2bb065a358a6b7c50918e5358e42685209ab30cac19288d0902714ec4094d4d86fe3a62290c3290a4133a6192832b12c1259e16983390629239e19589668a430cbc4a7451f8092022215dc07108123b7428f82bb0d6a148418c869f05b233a46cd83f1004a007c23e80bf04de09c406d88e699d3029c05d83f1003e0dcc04482731172081a15dc0a9017a0aec1f88271003e0222670c32511bd32f606d8088894f1e042534ca19a7a1762614c44307e1147e20486bd0d6a1ae4185851f1d1d30761a386bc94db07cc4644899870e319a347c37908960fc2204c89918ea29b403886b508121af41a58d9b0d1d2fce18981a502ad1a3e23e8bf3053e1a3a5f9c47d1c1202fa5f7c62b0d151ede0d988f08f4b1edc3d28e8497d30c7c4eb4b79851a091a3f9c7850fe52d7e4be831d1319278618f89e096870c944fe4a6d804a29b24fdc32513f52d06017801f022d29b605b83f694af0e041fb489998ea226452b4a5b8f021e9a527c44f0532293a52bc6bd0d720a5c2278a4f848e00c41fb4a478d3a1392522c3971cf5279e0d180f502ad279628084e491d70384166489998ea23aa444c889113123ae35c844f07ee0e041bf86a306161af2474c0d51a05239e766869291b7007c103441388261ad246bc247052e230e14c86ba917f393412348bd93ce1cb44f248b7916e0c7c19289c8916f25e418e8986911f02e40e74881911e2202459c0b50065227e235889e915f07cc55e48ad91be0ca44c648a9851a0b3243ec88d10f92286450832d064a23aa450c8db0652261a44cc8e30652264a44bc1e3052a091a449c19b0399223e19688e8911b0c94196831f11cd2226192832d11e921f643e888786520c7446b488193020c8c471487d91b20c8c4ba4879819e3ad243bc5411d1921d613e8e1890db06446504869889e390a432cedf1d59217e06a8e0290b7065c6e148538506373a424c4531b5d20ee21a8cb28fc7033c3f147df819a1f7a41cc0dd1b61200e0208802906b064c7504833807638ea418c43f1c8920be0648d72905b0a4471b482781c233a240bc63f1a991ffe06b8d62846b0a0c11a47db81a61f6a3ecc4370fb115660cc85588ff30a1465e47f78a7620ca3f8c0511de51fa62178eec8f7f069c5bc40c5807e03122c3c5470b0d1eee1498ce08f130674094476d81ea3a92396c60f1bed106606b84188c73030c3df4513834e3a8a20dc5f31db5100e0d38c2084a7011c6b74091882a098c3c3876d0115023e2018253011e106c289884900c6019c0348a690122000404c82490c8a098412e88bd14b6205c5364513811e106c03180690c8218f412985130406296a289c63d0c821cb220dc2530806144c20d88490c7a094c20185130836023c3f883f90d66018c03387bb0f1201940318c690fce02f4227844b0482090c01881eb07ea053c5228a4f0c72291a3f3c3f307e200c41bf87e704891eee12984030a26106c3f4478984061cb452b476d803a007c12080bd07e114562f58ec48837106c3f883f90d6601a403186450c8222f46ed87bb0eda10141c388a1065a0c9418f87f90fed023e12984030a26023c28a80db0d66035c2d080d9105a01a4033878917e62fbc5af857d0ffd1e26054824310ea20aa28ac41b105a21243f883f90116011c0468e4f0d660194034863d0656209c41a88331bb620c43dd87890a2a376424084bf105d20ce0a7852e905b1acc0488001013201a403382490c8a1904135826904c622f45c68be9102f07cc3fac2b11ab21cca047c2530806144c3f883f90fea02ac1f983f1003e20b43c38817011d20b6320807b065a1fda3fac7f107f21fd4046808b003a007c1fa83f1017a090440bc8270d66204e0a7852d0d420c62396c72d03e607bc41a47f58836) (ReplayFast.packedGroup 6 0x3ebc751501980f609d280bc6270d550dfe1bf852307ed305619d8360980f301c60a4fb38c8218947d9480990121aea7d6c4551f5915ce2b986bc977f12447c34b85970a08941118b9e970b2e141158bbea02b2434156896e9fbb033411886711fb906e62be81b8a027033413c80a0a0230d4c13e8cb0a01f076c6e64d818d72360435d4aaf8a8a2aba806c25d0591402e0278c589a7312142d583870b860f8469c4d15809e12e2399c719195a1b243998d14a013190c2f050078a8a12fa802c06f05323ec2801c287042d33f62f4828719f9145621f85149b570d746d550018186017a7ffc18b01a61bd2794cf290ccd3ff614c82469ff7150c2604ff98b3a037c2cf4ff786d2076421f8cfa9feb06e43888734964b04e40978b24894704e42514ff39906087a7f8c02d02213fbe01b80749fdb31246e64feb81d605027f4ce4d047d3f9e2268ea69fcb142c0ab4fe3849e09e41574cf199e20aba754cea90d693f8611485e91d893f7e2218e7c992b019c13c824b19293f7613c82b48ea71d4c37448ff8c8a1762479c8ff036e23ca7edc5b30c3e176a7ecc28f05993f5e750819d02f93e4e07a8f929fab112c1bc83be8f5f179c75e87210f5e185a7e9cdd7075a3f46006801319d53f3e1b98f109f9b190413747f5819a1fd27e5c42f08bd0e0634e852d0a620e047884fc98d7215a422683ee8f9b19cc3e685c2955f307c25c45c980a22aba252c5691ee90b7e3d1877d0b920b7c2524fc79a6a11142724fc58336055263ac63f0c8e0b22527c16d02ad0aee15d867b0532113c5278247006231d41f847fb80de01ac13687fa9f8701bc14a80be9de310dc1b683aa8f7f03d43df4d6b832e35aa76bc133025e2a2258ac5371de1128e0978b14816702cc05284a290d7033402f402380463a0c41ec83d1f863b5c4354fc3864a20f27e0c24900e920f676b883c9f7f10fc0ea8cfa9f7b1a7c17c4e139c26017a7ddc64105821a327dcc05900ae0154303869f05f936de3008f70913f14fc44f485f84fe217a429c19110a5221e0428db690070c9444347ff818e200a1acc3590ffd37b629a8dec9ebb14ec7ae4fa38c8a3e8a6f0c5371bc13ba607687888e7714f439d4ee386fe3b8a676c28b19d936fe0c58dbe884b088c7744423884a1acc2114cfb8bd633ec6a142bf857e0ae405f488b91161ae27dbc4ff0d513ed633286ba9f673d0464545a18aca16827d8c0df198111ce35d829908e60c5c07d81568387197c0e14faf86c23eb61498e3086830d0419f80be99870cfc35d829319853eae13a82730572091a7d4c04b009e05ea214c06b00e210a27d3c12505f1210e036806b014602b44214fa58b6a0e4c2ec4875818e21d2295c53b0a5522ce05788b29b7b066c0e74567838a36f2295c52b0a62159c0d380be9f4716dc0fe85da911f02a44474fa1833632327cfc18302fe03bc70e4f9d85ae32320a5c03302963b32249c49307053e6e4cf8ccf135d3e6648f83e11235253618e894c9bdb156c6f64f9780da01bc18c4aaf80e22aba7aec14d1eb93e5624886a29f1f02f47c74f93834604a27c8c0510bb13e3e05582c6905f010c417424583ba09126e9c1a519192ffe0168dd2960b2f6c1128bfe955f0dcc019495f8656257a549cb05155e04bc5494f8d858209d2582c12d02662c127c5c297048d3e2631882369f0f0dfc1f74f8585f20bd40d4812899bb0a0c66e4f838536087a66ec30719b93e06192897c9eff14ec24c814d1efe3c442984f7f8a7614ac29683f1029a312a0a4c1490a593da67b986a29da73da47698b7c93b70c7c4ed4f7d85f23dee07c86a29ee70b547b94f7985ce1a8a7bbc4d50d45257e18f895e9eeb12442954f6984563da27b9c2d700653dc614e821e9edf1514245853102da28da5fbcbf7044a2f3a7acc545183e00cc08684ba922f3d6418e8325122d3d667ac89189edb13947b5c6a105e93da67698bb89ecf013c08b4f65824e13aa699c0f11a653d8e16b82f49ec308c41148bb89b6f151c6db452b8a7614aa421c1cf02f520f641e831d1085301e3538c069ebf06f405f807b10ed3d7624c852c9eb70a4c1664f59863e24aa4a3c325128d20de2a086b48fef20dc3fb849707e13d5e2ce85a50ac606f27aac5ab0c693d4e1a38c8a8f4b08cc3d24f518ac230727a7c7630ee13d362848c7e9e9718347a4c5090d513d1e1a5814706293bbe1a486618cc21aea239c34911860c4a232c47308ca02fa66ec0e919b916e62dc8eee9e8b053c18a4e73870a39ca484c325065624223f3c63f0fcd3d0e663845c9e8319746aa868d1b021a2a79fc74b0dbd1e963d2863696db09e45b645c794b6171a69ccd390f413cf6050874f0aa53cee74686bc93df0c944f741f583e607d279cc60d1a8d229e27d88a69e6f189c6a3497192e226c279ac4ef11313cce2808c728d5f14043574f318c2a19d25b2c6a716c93cbe0968b248c6f16ac31b4f2d8f9a19da795c6bb1e53115435e4d0f889a15d2231c4631a1d26864d086349a9f01646a74f278062126a792c3b90ccd239e4738c2c9e4736841df4409870e1022790c17d02fe3c7e0238116901316cc4044f1d8c963c6e2a586b89e3318b46a34f17817611fa78ac4930d453c4e00e802d022d3826025818091f30ba418941c185a60d1c7048e19183a1aec47c81c109be1a8a747c33b1d1d)))) (q (q (ReplayFast.packedGroup 6 0x33c7799053006a00ec01e8a1b144e076c7074ef38da61b5c3aa83ad0bc6394c10f8a1f005a079417986a3144a40cc0c28199032228c450b85251de63232829c0cf086235147c98a1700ca41442f185f7075a28d465c82f3144a0a2c0c886eea0a339448168a1aa09f037469d502f885e0dac1f247af943640bc3d74d518c3a17a42f38a291aa228d2770c7470cb1003e0ca8ee10dde32ac656800f04313b86004800b1dc1413614d885f14393a7613b828f143a076437ec2190dfa3a72474c66f11d1412e8228a14a0931344823c6b714613dee07b8f7aa08b0bcc5125043878628ba820c0dd207f04bc50c503d89c628c261bc433186d40ee5168e23078e286481cc139145d40de1878896a06b062c13e879ea067019c14186ee86df025c04e8431085e10cc21a8a29145628c451a80711faa3eb41b78a209a4709ec1408a211a46287a816c2231feb288c7f3c2ed143938361bb8e0c9fbf0bb450a4fcb835604a277bca210456035413f866f1ca60ac41258a1e849b09342304eb380763512738c357144539be61e8a229caf067c7734e4b86ba288a6c1c369144d3516067805e9a07035433884608ec3217c50e80d50ec21dbc3e08cb90f2a10fc230824d0bc6394c6908a1f0536392c51281950e572854159c2ed1445093621f87c31a0e0ec41268a2b0a9e0acc5184237850a08dc3958654993b1a842f185e51e4628a25fbc44d06fd2c1e1748a229147019c4514ac58bd610fc65c8cad075a004c6a1485f81aa0a241128514880f101c7ef4769834228c2329c5e7044e227439087470ca618c4515876918b5194e33685e704f6194a414c5e70cae2b123b4c227030a1da422c885f1c4628640c3818d1051217e22580590bce089c70b8a1f113a329c369868f080e37045134769945a1cbc5148c5b10be1da4512485f83320644414ca310a4e285a3b4ca2d0e5e28a41bc80590bce02740c2861d04f61da450b818f0326285451884e30a46146c094801b1ed2085c39083810ef20fe465947698a4e28c40cb8a150ccb0bac511440f945a178c13d86570c3a0a843758431086a10cc5148a35146201641b78a1901c63114512812f142a06ac20746578002002c414436f8bc6016430085f5143a28cc13d82270c3a199469a8a2d0c760dbc515463b80d210bc375436f8bea28cc3008a1d044e178c35b8a2506de289c8018c9d1b81103e1db83bd0c3a089c2fd85e300b2400c65386d300be00d409480f91ed110160ca8a1509c63e4a1b7c3711e22103420742b388620acc3e0876119721dbc1d68cb306ce0fe478842b384fe19bc2188658849b003413f866f01aa10c437a8d030e8e195c1b6836906de004c00680d5086210143b487b10c760934159831d16d91cbe3978b070462217a583c2310e5e09fc33780d5160d1cbe2f2827f0cde10c439787610cb12e6621f85eb075a1d74588cc9b0ff12a062f58369087e0eca51ecd4506a6062c7fa497592b60c84193897489a7134c35144dd89ba320a51cc131026e04e454048d391a609441258a3c91a728e41278b10919f2e64469810b119d2e66082810712a1052629d814892b70c94195831f12b52b8e7148ae295cf2e6457383ff14592e6620083fb14552e5e0678eb315952e561b48e049727114c6db860100620efa5c4c62515552e1602883a496f7011c08c4b3d87f62b2c3188b398ee21d8c1f24ad9809e0462565c3fb1f952b1614482290dd52afe0ce87309557394c7288272954b00441d54aa3845208bc5be4a9d863206941894a9b9ec22fda54cc22f127f08a45a548cb919606dc0d988c8919724fc0d888ca900b2b64402822515952a5e07d8154951b2dec5c24a879232204c4a0440d881a146c7f34a7f8c8239c24d0c0af014601ac03782cd04e1162622d85888943121408384a0911b01ac0378d8290070f844d0850e8c3b1874058802b0c1a200c6a383be908f39bc1004805845208c456048038c1a1ff46408d85100a02b4051806b004e006403681cf022e05ec4468803108d215e42b8325110921be128824f156d201630e80b1005618347db8f4d077d200634f86028c3b02bc05680a300d6009c00c806f005218348188801045236144028e6f1dd61ad413986ab0d52081c7738d050222187472b886f14fe1fb455f8aa3060e2b1409782eb150929fe3068a598a0e1aa2437c06d167204cc54b461d8032009c6828111014602bc1668d8500e201ac030802900da183410f82ed05d2178c77b861d0d0212cc3f6886f150e296450b8a9d15322a7c54d8a7f086e0db40ca828320592966543830714b12a1e0378aa5025e2a1a52ccaab025e2a32437c80310dd20164009031014602bc163822f046201c40358061003201bc014806d040240cc5c98b99167a2e5c52c8b89043e0bb4174843706da030c2f18b11172a0eb40c782830d9920068188805064a2002819c0af0146006401482c704022dea818c60d0ff92dee1148231045e2dea817ca1b0b82289a6c2c06f00da3612816c0c91975190e32185d8a05709cc06c80889b4b0c4435144fd89fa3692814c33b1cba2092813c15d20414096293878ca047345c302421583aa088c10a4417882e3742810c0c91de20ff4406501f83ba172280ec5711b35406e23d86929b03036c2d24bef8c5218f45f78d810d193ebe0cd8d1a9d470cec79586bd0d76) (q (ReplayFast.packedGroup 6 0x289c714857906d600f43ee88790ee2088c3b18a1b07ca0774724c631143d1bf614484d10bd61bf2707c435087e10ec5168a29145601c43e241c38526070c05f82cd08aa3a0a57ec43505161bba2adca250332062c5188a1901ba28940ca8a150322285c07a818b1432039c1ae82e70252073c189855b191921ae09c8a18904f0a34413437f844a21aa178c071089a2bf451a8e49143228a4513845901ce0f5c1ea8e0f0bc617ac50e8e51051e345c029821f005a41041bf82f11429383e1b48431075a04bc3af8a23142a13647078f93143a0bac50b8289144a01947ff4e4988b2039c06e83d50b26392c0e74afd9452289c22c829307ae0f5433f8afd1cde286257ec67f15fa04bc50a805519ca006c01780f90bde3da257ec03d06d210c40678f010d6e287c512806703160a0c67c8cd5025e28548288ce5143a039457e4e33819e11645158ae7085e1172660c2931981101e1d3864b01c2039c50e8609080e088c5118a1b1c660d74619c2671866073a203c64b074e18243448a1d0bc6288c61e8e33051a092450f87591fee18c4513840714552a965528199031a289450c8e710522039c7734aa5819e10fc142806701421e7c37a8c4f0da61d7c7248f890bd628747288a1b0076017c8288a1509a22a946b54f8980ce0a1421f8e49019e1bcc64d86f50ebe1b2c8358a1520a21fe450e4e49819e1bd43af80e70bc61b2c83583b1142a130c09482d701f240b47768f071435196e14782cb059a10c42268c3b1456341c3ae87951c92287c14286310cb539262268a2b1a0e1d7c36e80cf04b2078c12e8a1b1f5600ec19c805f144a40b41458a15032a1f8a649c2851f1130ee61d8a1d051e0b3417f8a229877178c2f58a3508aa229614986668fab015450a8a230f7640fa08ec0670496324a073cc3b145a039c219906681cf047450c80e700ca285c0d18daa81cf30ec51680cf20de039c50e81850faa28cc1148e490dd51f563ea8a2907962292839c3c5144d047661d8a2d019e41bc0738a1d030a066c0cf8a17144a019414386eb044a08a4511811d144228cc3dd8a34a0df41bc0738e49143941be2f188a50faa28a40738a1d030a0f2c1e18a33144e08a401e8cf900d201945158a171faa06942b947d5987628b40738a1d030a10c43ea8a150352068c0d5819d144a285c5188a19050e01942be80d30dde02843cf8cb90e861dbc61b845d0cd241bc2628a2f023a28d483985e30bd228cc1e88a2715ce3c0483450739d8a0eb4114836914660f445135071807a289a837c0e7143a1f5450a81a9144a0a1c0c281a3142e019461d8a2d033a286406981ab146210c4050874f20db15f42ab47d5a07e30ec516843101ce28740cd81a1033e285c5188a25019e13443ea4fd3879228a267ec3d3145d30ee61d8a3307a6229265bc3510669209e12c88269877039c50e8c3b1fa6032c50c819d142a0684518819f144a41bc11485e909a233f40098cb69fa730ec0738a1d045206148368a290bd23f4c724c2871c922892414c229051220a261dcc3b146210f4837ca2920db0f1c4525067946230ee0d581a1187539260cf81a9187736ac50c40e78566039a3b4c5f9043d039e073811d1469039e50a80b90ed236dc514812f1432288c0cd81a1033e285c0738a31144a39246b547699b56286461d87689b5704bc50a4c3b83b6286c01d81e3143e019c0f28c3b030a029c50c819b033e285c18d8a2514460c1c14189071b5628b40679065886633e2483ca1f14362884136824b120d392637c87010e2e1d7c83281d303b6078c50d8a1f046a09241258e491441419610f8db70bc628a47f3c43d20d530ee39580b9023a04bc51a8a191876066c0d081db1a42039c5188db70bc628a46b584d1087a1c043af83b09b07069c35e4c3b943608bc1158a3320ca288208ec11d114b28bc7138139033a286208ec8a5023a2862452c12f142a288c7f39067187628cc0978a15079628a406581850352289414581a3142e01943778cb9114a0f446c183ac914b17ac836411da0ce30ec51980b9033a066c0d0819f142a285c5188a25023a288c50e906f019a033c51088a5145941be3ea84d120db0f2c5144c3ba0da28640ce8e271876288a836c139144630ec5175067888233b451881ab1c4d30ee6768c3b143a04747ef4ced887e10d45148c9d878e28b261dc5e704520a240c28c3b142a067450c80cb105130ee1448185025e28640cd81a1033e285c5188a2500ca085c375871d0e4203343a1874719da288208ec12f1432068451884411446047471380b920ce03340678a21145a0d7467b8a33193a30ec3e08cb920d60f1c514506b89a20ec2833c19f144a0a2c0d08a310882066c50b8065030a028437a87430e8e30ec51990670cb2178c729906990a6287a833c0b90cd230f4510866f07a628b261dc19f144a0a2c0d08a310882029c05c8c9d0cb219a43368c3b1441327605d80b90bc6179410f82e51fe628a40f384d31939419605d80b90cfe418e2fb8666a0c3003450f83b30bc6394a763c259059535461e08a268ca7016430e80bf1c2e0a6c1488a1f143a288403381d91aa203343298ec6a0bf0a242168658a0bb033c67c505b9c4640fa82cc453077d415e8208a20a0a718748299055960e2892829c27d0516288451a80e10892345a779c44d1461383e20d8431051e) (ReplayFast.packedGroup 6 0x32b40908d5f1d2906d65138dc11465061e38587410e521c1c65681d9046a08441538d4a80bb0054072802f01ea285c03281b5030e017451a8293053e0a645108a25143e03341838227047228a43b28a3110d228ac41a843919450c6e0e78a18847306d402e8a35053a28741e08299143e076400a801b0526288411282130bd228cc07a8a17053e289418380f70636061c07c80e5005a241c11c81450e161ca411a82491aea081211cc1b500ba28d414e8a1d0526288400a80cd030e03d450b80650a1608e436a8cd5086e10c45158a2d06fe30c483842398a1606d402e8a3505260a7c07b80f505320c6c50b8a25143e0c1c00d8a21053a287411289070782076400a82130bd228cc05e802f005a1c5c38a82350472092410283f70b7e17545158a2706da0f8401e838a878306d402e8a3501ea285c14f8a250532287c1838293144203340c380bd00ca0054072802f0e3232b438290750ddd089e0da805d146a0a7450e8299143e07641498a21019a0a7c51280bd01ea285c07c80f7002a178c6d68e5f145228cc11388a30e3e084a02ec187036a03d450b806501f203dc00a83c114420a341478a1f143a185c38c805d0bc622741148a33080e31345144407887e335406780cb145a101c50c405d8c2e1c640da83c114420a3c50e80f5142e0a3450f81d9030e019400a8c5b19aa1b04514805d1a851b060da83c1144203d414880f70c9602f401783bf18be1b0230bc0f5142e06d41e08a21052228941468a1f060e0a3c50e81d9030e02f400a80e5005e1c5c3828239028a18c483743c19fea089406683c1146211040c380f5142e019400a8617145217ac3754617830e03d450b8065002a33e4414803d20e628ca1e0c0cd002a006c0168ac5086a10fc62d8a2d1452178c1e083c9144e28cc3368dc10f5e1b6c39b87930562342c30b4ac5819a061c07a8a1700ca005437781b5017a00bc6298ac51451314e27183bf0bc61baa0c3c1b5017a02a407a8a1701f203dc00a802f0042009c049809d0326061c0c88a3114322894622882d053628d45108a1d044a314c28a8a2898a7039c32984e3146631341df4735889a28aa23ac229144636ec51941b5a09603d450b80f701ca00b419881b50e6a1c2423a8455089e40ec51844758e6a1c240da872701ea285c19882b3143a03e407b802d08ea178c6d68e5f145228cc1148c531147064400a80e5005e0c1c4519075828a10dc837c50b07ee28aa23ac02f036a1c9c07a8a1700ca00540c882b3143a03dc013802101ce02fc23a86f30e520cc4072802d20ce287c0ec886d065e08d281dca2b106a0c1c629447588ea28c421e8439145228ac434c86920b111d63b28a29086228b423a8437145511d633384751e211d9627190588e6b06d439380f5142e064403280f901ee0054010802701ce028421680bf0eca28c439a8431085e28a451584e31b5a3f5239ac0f7036a03d450b819100ca00541598a1d0e4e0284013802101ce10b405f876514621cd438e8331005a28b47118d37143228841a98225056a19a433385e3113a314a3b2c433087a40ec51447278042009c07380c1019e02fc2248a2c836b03d450b8191066203dc0728021004e00b40738a350e4e030406780bf145a11142238443145228c4515850d036a1d943ec8c53a0ce287a0dac0cf145a111c51884431456143404b87090e9e05042aa815d0aee06d46298a1898b703dc07a8441087e10ec5188a291456317c7ea4727946a03d450b819106620acc50e806501ee0054072802f005a419c50f81d9060e1c9c11c86311456316c0508709028a142c62386c098b700bc010802701ce10b421a83f108c628b2393c065002a039439387170e1233540a2843f0876142c5148c5b1455419e18a824698a317fc35142db8602091a04cc02d043d005600a8099146a0a2c82a4241824231447784099802a09dc0168099048e287c14190548133009c13b8021002a00bc00d802d05b6026410f809f8bfa1a8a04cc277005a03f41a38ec31ac5005613b802f00360084013802d01ce2874144828704f60a0451a8a251442287c6918a2d002a20b450c809905b60c3c1208c6308fa286c35b86670076088c518857d013e03e46d5409f8bc6027c04a86a31b5a28a46e3887914560fe47454099943a09dc1408a1f005a091a00aca1d0502287c13b802d048e0a2451a844f1456114c514836d08aa28c40108281143e09ec5108287144a0264072802f0036009c18082db061e285c41a870718c6286c0ea803b0029348e1448a3501ce1124691506583320bac512505f8af210cc06787790f2e11741fc8c350a16154c828c19703322854825c66514493ffe073812889bb01642bc8433019e1e7c3b787dd1c660fe40388379089630d42858f3d09860efc26e85f1003612647b444dd8af2033c0738f3d098e134e0948a1483cb39bc26e8a3103ca079c2698a2f0af228d40f18a1f078a289c59c8c5b0922320a59cc43508b228ac5738e330c620dac59c4e6f80620efc7ea9059085a11445158a35146201a47378a1d03c6287c3188fff07960f145178a271c5215e41b58b390fb93ffe0f18a1f050a076c50d8a31019e28cc117803b20ca3fde0cb8199209539be2288a31085a074c7378a330cd63e227d5c18d186d3e262f382890452084c390874720bd39be1e583c5145e))) (q (q (ReplayFast.packedGroup 6 0x2884718835b1d5505362c980a9017a1e3419f814d1125016e04b8a290132287400a8335066628d40a986ef19aa1b5c65682190752180404c8a1d01ca083c02d86c6843300543778cad1972026450e8097043228a2199c099143a025c51480150bd60ccc0a28a3101fe285c0178069145611342034335828a28c407f8a17005e02f419a80690df728ac203c52707ed0cd619a8a210132287400a86ef195a101c51a8299143e08946924407812e28a400a85eb044a085a19ac099143a025c514801505260a3451a8a1f0bd6019c14acc991d29026604c8295143e019c00a828f1442033402e8a15053628940ca86f30e82101c50c8353032a0cd2360c0ff142e025c514850b0a4e1f64515440781320a5450f8067002a0a3c51080cd00ba285414d8a25032a1bd43b3829d146a02f40a28a3101fe285c04b8a29080e130c2648a2f0b261b643c68a2b0a161f62203c099051e2884066805d142a0a6c5128195052a287c033801501ca32aa04cc407012e28a402e8a1501ca02642f183b10eb6313c7489054880f101c0a28a3101fe285c04b8a2900ba285400a802d09861324517811f025e28642c986d914561b043f146d9889a4092203c1451462017450a8021004e28b469a903e85e3008401380e70182033c05f8447145905160a28a1d080e0a6c02e8a15032e025c51484d101fe285c00a80e505e232ac0339037143d0bc601682f10d83178c10f4407944a025c51480e500ba28546b587010ebe1bec0a28a1d032e134400a8407195640cc830440781fe285c07e80cd14420a3c7f985e305e1051678d81451442017450a8197012e28a4268801501ca0a4c3938cab02a703fc50b802f005a019c0348a1f02a628aa16dc05d1b55061e2f58225027d0516066805d142a065c04b8a2909a20054112813f0bd205145194153889e091c0a983f6828b017451186a71c4d04fe6eb8fd1076503fe07f8145146a017450a8021004e039c1498727080e051451a805d142a063c032809714520054216844f08aa1bd45158a310ebe0db426883aa81ff288407f80971452017450a8021004e039c3858a21027e28940668145146a017450a818f00ca025c514801501ca4124655413f81fe033401681870e3e04fc16d8a1e830f025c514805d142a008401380e70e1503fe0668145146a03fc50e805d142a063c04b8a29002a039401780bd053e0a645128a1f060e061c83a871e828b051451080cd0db1051636080bd012e28a407f8a1d0bd6017450a818f01ca039c1468291143e28940ec8e9d060e1bf426184c90ff21b645188a2f0e32033c3828a2d18f605123d7cd0714551b6604b8a29087e017450a818f002a019437a875f0de6326c07f8a1d0bd60862360c097145210fc07f8a1d0bd6017450a818f00ca005417883338de61bd464d875f043335e410c42f1812e28a402e8a1501ca008401380e70182033c05f8a2d088e110c518885b145503fe01680ff05e2033475d8a2085e30bc4199829505360a3c50f8a250e3e2882199c0ff01310bc604b8a2900ba2854010802701ce10fc2188a35145a0a747d8903e81ff2c1c02e80ff14660bc406780cd145a28841478cf705ae0bdc1ae80cb14310bc62f18a2501fe28cc2fb8097145228d421f805d142a063c032801501ca008401380e70de61bd465587410ebe13442648a31145e1b641998a211a6e28b46838a2b07a20bc2199ca2501fe28cc2fb8a35012e28a421f871f143e1b0409fc0971452017450a8065031e039400a8cab099228bc2688a310de61d0466a87051b7e0ccc09f8a1906a2057464b471f812e28a402e8a1500ca063c07280151956132451784d114621bcc3a08cd50e0a361c1838d4b02ba36fc1a88c9714311b6614a906881ff289409d80971452017450a8021004e039c30680ff053a1b64385c42d0862416c05f46d980ba025c09d860d01fe0a743938a15031e019400a86f30e82214c19b8a1f0d830c0444b40ff9002180c34e80fe8783111451642278d6e28920dac7151461025e02e8a15002a039404b842d08a2112c2228453146228ac5168a35032e01a406786f519561de42638a2f07860f2c5138a330cd62b2a04bc05d0782313c36c8097143a089c5108e2707860f2c0da4239878a28ca113c02d01ce089c1478238812f0f0462786d90dfe326c00a86530d82288404b82268d83017400a8601045228cc1e58e268c03180402f4653844a0dfc300c00504210f0602e8a15005e039c3008a250d8202740cb8189031e089c5188a19142e288407d80fd07822874112871f077e1c2c6d68a2d1c4628d41e4865314651c7e02e871589ae389a385c2271442005401783bf0bc636b410b8a350e4219bc77043c185360f02360c601144a017450a801501ca00bc010812109860efc2f18e27025e0f1c1e58a19144628b451980cf06de185c1748a1c8c03017450a801501ca00bc01081951d22130c1df85e31c4e04bc1e183c7079628645138a2d14660dbc01e80cf044e185c5108a1d0ce208c43008cf90d22208230bc2290cae1baa113c05d142a0054072802f0c2e0a3c148828d143a289450f819500ce089c37780cf145a0f1c713461780ba2854010802701ce101e82080be8783009c01080e7017e017450a802d032e06240c78a311432285c6e280fb18a2087a11cce0f146a180410f42278df6) (ReplayFast.packedGroup 6 0x3e3a07fce51143600ec147821f03a6394c6ff82c101fe40b450a8c9f1fe6144c50b40ff924e24543158948812f0a3c74380b100ae070a02ec61d00ba178c37d8097143a16447288701143600ec04c8a290bca28d402f844f08aa1b4c5158a310eaa3bc405aca2309a23f7a04cc28f0cca0f0204bc05d0c3a039c2f385e9146a28a41498d4e80bb017402b8a1d04522064511805d012e016402b860d0c1202d435b83571aaa0b3204bc60d1f710176073805d04522874511828f080e3c0c50c405d8dfa28d430e860d01ce18ec04c8a1d0c120a2404b8d1f017e287c07f8291113a289438e87430e9e017450a8e27032a33b430b40998c761bf451a861d0c1a039c68b842d077628a440086ff145a110c2239053145628c41b68e050eb61d0c034828f01ce3fdc36580cb01322864179814d1dcd1bfe30e800f019e1bfc50d81db1c1a289c265803d0e171d7c36e8d448c771874073863b143a16441478e5114361c0437f8a290f8a199451647018566026237fc03b085a371c02f8a2b0da611343aa8a3120d61caa31dc6fd146a18740738289012e347c05f8a1f01fe0a4444e8a250e3a329c3a1874f0da618ec514843f1d8918ee02f803d00ba289c1e18e26812f0a2430e80e7017a10b404b8ec514521f14228844b145a28c4515866b0c763e240c9819903b2285c5128a1f061e38b40ea8a1a812f025c3ae8c9b042d1bf630e80e7002a0a4c51680bf019e10b4229844f08aa28a45158a311a0e01a43ae8cb91936198c37d8dc70076286c7288a1d1c7a22745128a1f1c5a0c3c1858c628df708a41178a1d1ca2286a360c35b143118ce81e8a148c033bcc51544cf801e3ffa265c4311aad05165148a1d04f6033c216885f146a113c22a8a2b146201a40a283058de61e7c64d86d30c0105160cb8a15028a3bc43ae875f19361b74300411d946a113c515845514620db403481d3019e10b410681db03c6286c50f827904963fdc08e86f30dde2db433887291972381c1d583ad0c66133c26584d11a4e28541829044845b288433880cd08a6112c51a8a2b043e076c0f18a1b143e08b439246658cca28c421980cf1ca2286c01d86c108a6112c51a8a2b03ca28cc117866b00be2e5c36e8a270ef211842bc904283cb07943b446c18ab2039c743466581ce1144332828f0ab23a1a332c66508a2288436083bf0df3138c71346c1819e00c41b3837106f2289c515842f1ca63dc450f8a350cde2cf2332c4510786135c51383bf1faa0f2c01e802b145628cc2c88a21046219c45cb459181ce345c2acc0dd081f2864203ca2307cf0bb46d543a98076030409c805f143208ac06e8a20866b1994713433384f61b5c65686528473340c11c430188b2089413d80cd0bc6195c3cf840f086a28cc2fa8a3485e31b747ea84c320be28c42718e2485b7287c0c59032843304a426a8f78841f28cc67e8a33041e2884435844901ce037c10c8225143a089e14e85f71d0d0866066867d0892086416d8a1f0da6089c50e829d20c50b6e02f803d079e289a113cca71a49086606f844900de0a6469d83d31c4d083e51983d3145e288c3dd886a82a71a2417988eb029b32dc5124145801e039c6bd41219c96286207fc0cd1442033c516800f01ce0a4c147828d146a287450f85e704522274390875f01fe28a4702883106d2130c5138129079a389a07fc0cd14420a3c50e8229052628d42f3828d143e227438e874f0e860a44512809900bb003c07381290986138c5188e9f0ab21c6c180850b00b902660658a19019a28840678a2d01ce288c1ae87311c4d025e07380c1019e28b430e80cd1442330451a87c5017e28a42218e0506da28aa02ecc8d142d016e0c68e408043039c1e48a330c3a016421c8a2b08c61a3a00ac0e11981003e0178097145203fc50b800f085a10f421b86fb1461003e04b8a29001e28d40a28a310042017450a801500b6048417881531ada06541134021801e28d404c8a1d028a28c4010802705b628647d682251441003e02e8a15207e083c0908145146200840a68a2100b6017450a8099143a0bc400a8097145217ac0078a25004e38c41ad80dd089a3e3c1668831044628ac334875d14361e5412c8e490ca9083e09081451462025c5148099143a0bc400a8514829b025c5148099143a17ac0a28a3102420bc402d805d142a00540108027044a04fc0c48a191a6a217c516412180b6026450e80971452017450a8015029a04841078a350bd6003c5128291052e288450f8225209a227451687210ebe391c5408a2b1862289a090c05b0132287404b8a2900ba28540728093019a2884149828d024228d450f8b110dfd083e02d805d142a0054072829f0532289450f81951a59053602d8145146203fc50b805d142a00540728527145601a40a6820f146a0a7c51281951955083e0a680ff142e051451885271456142c02d8099143a025c514805d142a00542f5800f07ce28943188297143d053602d81451462017450a80e5012603345108293051a048451a8a1f0df21d8c360405b813228740a28a31012e28a402e8a1501ce130c2648a2f00b6033c06682f1145a288405e859105260a342ba8a35143e17ac74a88110d81016e04b8a2900ba28542648a2f0986026450e8145146203fc50b8021004e016c0c48195143228942c986b7146a053469a8a2d10be)) (q (ReplayFast.packedGroup 6 0xec3e18a2714361d742ea81db0e6e081412482b0812f19bc21880cd0da61b743aa8779049901760298a29002e0a840738d21143600ec1158d450db61cdc77b821f023a3a1a029c5f903ca17e407384531d0d005e510805d1466005c04b8a2d00a6287414785f90cc9014e04b8a2d1442005c02c80e7016e014c21a842f146a28ac1498071017d014e09e8099143e0a040338097145a033c5108053052904f605b8099143e07645118a21002e0164029805d1466039c04e855b05220d5c05f831b059a0b1c0388a350cd2092451581218c6208da05bc099143e07641408a23012e28b40678a21002e014c05e842d08a2112c2298a31145628d405b9065032e285205bc63100ce1bd437987470e521954649866904920b2a04cc0991446088c50d8097145a033c510801700b2039c68f80ff016e114422584530cd20d741ab8a31145628d450c8a2500d20a240c58c368133025c51680cf1442005c02c805301ce288c0908d1f013210b4228844b08a6286c5188a2b146a07540348ebd0512326c0a98cea8243288c04b8a2d019e288400b805900a6017451980e7143e019c140889d195a326c09e8121017e10b422886f31462054e8328e9b1429048650f807110360484515413d943e019c0678293052228d4512855b15f904862fa80b5946a18c440e4099812e28b4510801700b2017451980e71a3e03fc3f8844b0cd2289c515803d172d025e510805d14660f2400bc05d1466005c04b83d30131025e02e8a33002e1a2404b8fd91439025e514805d1466005c34483cf144e0da41078a35087e014c1d68097197211d405a82cd144a286414680cb05b502d602e801714661a240738223059230cc50d4097887e33ec7df81d91436209c50f4017816a28a4029805d1466039c51680cf0862005c5158d0719721dcc0908a1f00de347c68b8a1d012e070c334867f08be28d4714828905e61fc41118a1a812f015450a80970fc60a1c1da40978312065404b41219452014c51680171456341c3ae8c9b02423a5450e4121824208cc5148053145a005c5158d070eae1d8c05a805d1466039c1138d171bfe28d403682850c621f6450b87e3027a21fa090c017145628a451680b500ba28cc0738121143a0a3c69f8e86824308cc0298d070eae1c5c02e8a3303b20a043f1831b144628d42ad8c930522339a00bca29145a10c406780b500ba28cc07380711a2e287400b81530386287c166831b14460a4451a8a250ab604820e1c0e71096347a0a9c0b501ce01c468b8a1d145201745198153146a0a4c3ea80be82a710c4067828905e6088c50d8a2306ba0d5c50c8a25031603fc50f8121a06632b43fc40ff851a3b1a00bc0b501ce01c468b8a1d145a28a402e8a330cfe28d414482f30446286c07f82c1002e0af207fc05d146619fc51a8a2d0d0a1ad414482f30446286c05b8a1f154a28c42068a2706d22e6205bc28d1db102d6514805300ba28cc05e80b50d66054c05b831b19ee0b3451a8a2d0cd203fc5c48a1c81ff0924216828905e6088c50d8259143e2a940ec80fe816f054c216805300ba048450e8e4b1432032c05b8a2d076628d422a844f038628c45158cb900d238f41dace7114490ece14482f30446286c511825906ae287c2ad8aa50fc6180205bce4b1432032c21680bd016e02c400780e7041e34dc2218d23146a28c4515818d00d21bbc65c8e470fa2130c26942f3819e14520e1c20f089e1ebc516412182a60b0405e812082a7017402980bd146636341658a350d1228b43348f8f02a62874511835d07ce28620a9c42d0512288c1ae8357143228940c587e31456113451887db0eee1e5432c40b580ba02f451980b51602017405e8a330d6a1a141338a1b04462874090ca23187a103a07fc237146218c439a40b580ba014c5148a33016a28b407f8d8d089e28ac683875f0dba351401d8d8b143503fe2168a2900a602d451680cf0d8a224451a8d43143a03fc515844d14622a947548a1e81ff10b45148053016a28b406788910d8a28d46a18a1d00ba28cc1ef845710e6196a05ac05d00a610b405e80b7016228cc073820f0d1234dc2218a35059628c45158249016a287407f8a1b104e287c3188758816b0db467b80b507661d6c3a18153142a04bc09041539fee054c179828b144903fe1b68fbe812f1b045124053812e287402e8a3300a60c6c51a85eb01fe28a20a6c5791b1e351207fc097143a01745198053063628d414480e700b20f241e583c5145a289c0e18d1f01fe287c518806702990c6e33f8f5a81ff039c02c8d1f143e28bc2f180ff0df23f5207fca2d01ce2ce42bb857f0635014e04b8a1d00ba28cc029867f01fd070e228844b146228ac034814c80a7025c50e805d1466014c6c680ff946a17ac514805d14660f2c04cca2f02720482029c097143a178c02e8a3301ce0ae404c8a2d019e03fc5148059078a289c01e8053143e019c14081d9029a28c422880bf00da00ac0388a17077e28ac271842f06d6327c50a414d878a289c1e58a2f20a21372029c05d14660f1402c800f01ce096468f8053076a0ee47378c4a81ff30ec73886bc813328cc1078a350bd63f4a04bc05d14660a3c04b8a2d19ee0f4c63e40978bc601745198e53143e039c04b8a35050a0a3c7438099145210b40678aa5146230ec226868514560db431880ff1556) (ReplayFast.packedGroup 6 0x1bbc3698cb900aa00840298a21144e02646e0822b1466286c7578d2100af28a42f184ca80ab004c50a905b0005014e0098a15032a000c06080a50146003c0108a2114460b940298a1b007608ac67c405383b63832010c5590005005e0098a15144a065400180c1025e286406e8a21044a0c14000800b1b2e0dfa009c0030182133c261801301ba286400b8755004204e42038a23145e287417584db144a28a40c582871e090086001801301c228b42678431086640f451440179fea1dbc36980030026037450c80170452088c5198a1b144640e4001801301ba28640708a2d099e0304055800f01ce136c26a84d9043228a46248a31086238442be845d144e0fe47448e32802f000c00980dd1432038451684cf098604e451784db09b228a45188431031a005c143904a8027133c51082b3143a08940098a2909b6138c5178a3100421b4c3b78053145a10cc2bc80990472289a029c00301be21aa010c4cf002628a42718a3109b628bc51082b3143a089400180c106661dcc0108a2d086615e422e84610472340c714866f144e28cc5158a35013217d4178402183a2133c0098a2909c628c426d8a2f0986000c05480df143206342bd80210aad004e51082b3143a09ec11284cf0986014c3698755194e015c02a821300260eba02bc4cf0986014c369875514420acc50e827b044a329c51684310756004c108405394420acc50e8225099e130c00180c1014a028c00780531462137c26c8a2f0752017c50d803d012e31247068a2680a709ec1128003087a005c0c68a191c46351432980071b3e1c8200bc003018204fc02a8a2d1ada00046a24003800628a402e801708a24144518401780ba015c5168003145201640298a1d002e039c04e8a15032a063c0cb8189144a285c5188a191c2e01b46228a1f146a19bc71387df0b2634ba04ec4cf00ba000c514809d142a065c0da409d813a28940018a2909b60cd204ec05d000628a40ca81990c65017602b8a2d00ba005c0298a1d04f60894066809d144e00f404c8cf90da6002c6538210813b02cc50f806f00ba000c5148059002e014c50e827b044a0334073809d0dde01a4515844b017e0a6451a80b50bc6195a05ac0031452014c50e83c50612179c51940b380ba005c0298a1d04f6033403386ef013b005c02983331439026601e8d4480af01740018a2900b2005c0298a1d04f6033407384450132083c30e80bf0532287c033809d0dde1b5c02b409d8132000c5148059088a039c107861d017e0a7c5128199032228c42028a16813328d40018a2900ba005c0298a1d04f60f241998a330f8219b42f38658812f0b9c511405d80ba389c0018a29012e28c42198c9c812f000c51483c309ae289c64e803d013a000c514801700a62874112842f1a8a28ac36983011fa901760018a2900b2005c0298a1d044a003c073812909c628c42198441087228b451a8a2b041e32bc14c8a1f1a4a329c36980579b823542001c00f01ce015c04e800280af015c5168017019a014c50e827b044a01547624025801e039c261811f09a5000e0018d7b004901562f5805c804b000c02a8097086e0094515409780ae28b400b8053143a09ec11280cd027e061c02ec5e9041e28d2012c057145a039c6578057145a005c0298a1d04f608940668515146a083c14c85e9143e22743908ca70ebe1b4c1d7800706fd000e02b8a2d002e014c50e827b044a033450a8a23004a178c02e8a35041e18747628c57087a28ac518903f0b2a025c0018a2501663112001c22520061c746538c4f0da63a44001837e812f015c5168595098613243f086d9145e146c0c08cda80bb005c0298a1d04f608940668514804b005c0298a1d04f608940668025146a17ac21f83090dd5009650a8057145a005c0298a1d04f6089415080e7041e18342f4830918ae31545158a31207e009450f889d194e1b4c6e08e27079a289a012d0051e02009440b8f1080af0e9c00b8053143a09ec11280cd01ce217c0a28431146a015c50f806f053202fc02a8a1500ba1f94182405d832a025c512405780a6287400b822510be28d41d3814500ae289414f805d012e28546c8806d142e064c8234097832e411a02ec053143a07640338431002e09ec11280cd00b9015e0298a1d03b2019c218801704f60894066805700bb1bbc656821080af10c400b8053143a09ec112800f01ce065450a82110e42329c369837f000e04a42618d9e80a7014c14e829b0d75014e02b8017019a039c0298a2d195e28ac03480971452017421b836d046208ac1078a1b144628d469082e905da09fc2f18a25142a065465d409780a628b402b80e7088a02fc30e83c9146501760298a2d00ae039c02e8a31088e3f0c05f8a1f0c3a083c05a405d886e01a40298a2d00ae005c066805d041e28d413f8ff70d9633e42f1803b1a42286a02ec01701ce187405f8449146a179413f905118ad014e02b80170542039c0298a330c3a08c405f805d045a28a43978a3508aa113c5188a2b1fee1cac26882411de2000c385405d946601741dd8a2880bb178c21680170ce208c406680e70e5e28d422a844f146228ac683875d19721cdc3b98d030fb615dc50c81cf06a23f7415b8a1f049231a2029c01700a628a4218805d0bc617dc51a827f0cde025c04c822b14361d8432c4099819a351401a8007007a))))) (q (q (q (ReplayFast.packedGroup 6 0x16043cd86d10386192c785436582ba01f44de8057138a218c433832111020cec42686bb0ae6152c2b485710c960afc4da8365035e160c3cc879b0efa1b4425089a307be266c79c81c287bf150c1d043c18c521ff21dcc21f1ca216dc2ed42c5858a18f4315901a80af0c8419e82ff00ad0ed62b68d9a820f041c79b89ac820f01f44de81070a961ae432583b913820ed44cd8f350efe1b44493861503850ee603e89bd020e152c35c86630a9a26d452283b9132621344c0832311c614ec266832087730d44444831d0fee2602083c62700fa26f427a8107138229144cd845b0b021e643be8c67070a39ec3fe86451859041e313807d137a13d43fe899305a21e643be8e631132319c1938101020e266c1c2895711c6151c2c380851bfa11bc6de8180876b01f44de854d136a14e41d043af87ba35941ed435780fa13cc4de435596ea1a9c5b442d1836e13d42c1407d8a1201f463e8888837b3ca435d407d9e9601f447385410d6a06f41aa407d90c6219c03e823985fe3a8a03ec3570ac6159443188670a82330c05f807d0ac20ebc2af8927037a35bc4e28f5f191a255c07782a90ace036c06c8a8b1dae2d942d241bd84720ebc4d681c5132635bc4e28927055a0d5c2c986a90c1a218c4338f4d0c5a270c4e085a90d4a157c2b189b5037a121c1a686bb0c960a7433a82fd0f960b443eb42398ac20d5a03ec541038a08e40bf835710c615942b186b5198601f4167833d06c90ebe1ab81ab025203dc07c83af076a2aa42a083570b260b6c67280ed02f90ed61ab81ab02521a8c7a68c6c875f0ebc44443b38a0a04a407680f91df50ebe7c9896711010ea64f3831487431ad41d0864712ae070466543a78a7a21821d0c8e3065e1ad4323895686af142435e83570b3a167c7fc886310ce1ae41b7c449001d0d5e2a08881109a22221aac6b310c6219c28485a50b3e11e4233856518460d541a082bf06c90d564c9834d0d760c7414c8e1913010c864ab8321065e26040e088e2866b07842e68dcc866708840ea8255018e010439941498ad60522039c07311a628ea18dc0dd039d0a6e17b82f905363fca184cb57060b04bc58c428185021af2180c3851bf5095e27a83010c1a18b4313896b121a25b42d483090c961aec19883050cee15fc4a882570f521d2418f835512ba0cec4b043098b5219d4182c7cb0f46095c4a8430189ea13b4334901518fa2582179c04307121d4c03b42f18406081c3208ce285c32ff45d3822117b10b6e26c8f92858f0c7c49a42b79d260f5a159c67b0d690ac634f82d705aa34f4428429f820a16f46368e96852b158c33186b885130e5c804428186c60d847d686ba823b113408e4261947e2ca2039c07311a62c3c12a8b1e84b302a46b9408d81ae0232126c44307dd092e21c8e1e848335142188814847305fc023817c846f01340248180839b028c05681cc846703bc0ab422d808e32f2113c0ef0336055a109c0d70113011c044420f841e08ac1118b54841f2d341128b4a83cb2e5421f86cc83c706b464541c388b619ca0dac7a30e720b842e2418983122f9c1118bb0831308a41178b86830f061c117893f031215f476a418984522e0a0c3c18716a62ebc2be8baa830f061c1118b5d0afa2f920c3c22317c1054e19d8f2a828b19041608692827f0e1c2e1413d874234aa08fc64704e904761b983f6820b00bc00f811081cf041c08588de816f02dc083810b11c902de47d8105134902d6038844d1c5d00260048a7314be092c53540b3839203741b040a5964e04b456d409d834e343a04bc1a7191901761698f9c80b309fc658405785820d8202ac7fd18fa370c17b836108363ddc7c940538c1e16a43e64025872a3fea010c6450bbd005e190897c802710cc0cc879e801f0a7c71a400b81de293a003c43301920ff428681410e1a1c243b386e507c6001c03b400980122fb41288b9e801309541278b90800b034c6c9400389a22bba000c013142a40fc00180dd1442000413e8a2504f62c1c50e4001802628540019041000201542198a3108b20014514801300060294071871506dd00160098a15000610c482d4001800a28745838000800b001450d81d50012365c0028a1b0076002402c40058012004c50a8003014a003c0978a191c46002c3698099144e00143908cad0ebe005c0338069143e407c51540178006004c50a812f1432388c04c8a271c4e03043778025078628a468c8d44800b00240018013142a04bc50c8e2300161b4c10880051a89002e0008013142a04bc50c8009000603040078ca700161e7c0c782111a4a285c0e98a1f1c7231ac0b582610d69002e00582108013004c50a8003044a415a000c013142a28940018017143a014c02b8a2720b6003c0338a1f03c601a45158003014a172450d8065142e00240008013142a11640108a2101c6389c02e86d30dee3a4426183c3145235ac51885930db1017611580598006030402f405780262854001905700a6019450b80691456019c50f8013142a000c82d8003018201643aa805d0db61b7439b877900ae28cc118867108be0ac41fc82490f0d015e0f180030152394c3b4805680bb000c05480991b8208ac5198e5314363abc02b4059800602ac369876f1b8228cc7298a230bee17cc1728a350d4632cc29483f91f0d014e0098a15032a000c06080a90f3e) (q (ReplayFast.packedGroup 6 0x3a0c22a8f0a87530ea417e47218e420c523e0c5650e49181e169860706291eee1698e37068e181e7c982fc843b087430347b3864a25023d8c27d00251ebe07682f88f530fdc7c2478d810a151c0bf471f8676213438f878d034e169c74747a184e231242fc479d85a6069c18a46378f421ec431b479b8a8630fa3cac6b304e91e1e7fe82708e1b164435d448f8a8a28dc25d848f0e19128e2518b5102622bda3c2c5650d791c3638681808f070b4c1a38f471e8a3cea232c4650cf50dbe1b786b88eff09bc139877b81b20b323bbcf931fad1c7e19d8e8d109919ee2a0871e8047008c33d45918046164232bc0230cad125e011849686df008c1b7432180460c822b3c0230acd145601185148a23008c28844a180461282140c02305010ac601182b0816b008c05a45b9804616e23b5c023195d172601185c8802b008c00a400f8046003a3b4c0231ed111c601184708ecf008c5f7476180462aba3aec02320091d6e0118ede857f008c15f434180460d023acc0231f611d260118fc68e8f008c7d6414b8046052a202c02308091d0e0118f5888cb008c232474180463dca39fc0231ebd118e01184628e73008c7664735804634f2399c0231a3d1cbe0118e308e57008c70b4729804620b223ec02308f91c9e0118dd4857b008c15e40bf804602fa392c023184500ce01180328e2f008c60f44ff8046158427f87168e433e4c17b471f80463d5a34ac695027d070e1c388c10f321f2c0e1471d8c8e0214139450f994a09c2242c3e1070e121438e860d0d5213b4667877f0ef61ecc3c18f551e3a143a38ec38707c234e478e8dde8e3300b4793471786de342238ac45b00a51c367d081828e17066c0b381c6846b084c0b98111022a03cc6444159861e0562020c04104a2075c03a8cc504691c061ad8e568dff037445446fd81da04a237dcf7b0251008e01182ff10790e261b483888387203c78e81c28df32b041118ab68def3cbc56b46f3826e04c454446eb8272083a36ccafb02622d8a368ca9916a6088c5ae437f994e1b4c1bf46cd8c8a369a08fc085023d1b2e32288368d8b12dc7b340238d5a142401146c38a7a16722d7c62f0d550fbe2d783ee8d83013c70443118d460c447f44297852e11d2342ce530f79190e1cb86428cf734cc25883208ce70d3c2b9466587fa18e2297c52f02c60584556452f8002057c5294527805601ac24d8e6d0a5d0176293805c8cc7018c0348a4880bb01741898c8c80b715f402d443f887e0ec2318c6310885196e21783fd08ba331c03c4659887e32ea0a1c19110a60c1c39f87050285195e35184978932125c0194261947e0984520840116591956033806917e1194e21a866f08c118ee0798efc8c6716940d0859c8c2f12c462146098b5a1934401436f8d7a167c1b7859c8c033bf456c85de8bf3012410345e1896e04522dbc44f07e116c62168dcb1b651646037876a8b0b019468845838076088c43c405b885e034c02d8cf4861b06941868a968b033f2c17e45718abe1ae22b5c43511d115a643780008acf1aec7d686bc8ab315640bd455b82f6060c29d8dd28ab33afc0ad455780ce09e4377425792d2095c4b745158c8a18ac28a8fa31a79129e1c384a7027d14ae1a68fb487bf18941ef452989f20452279c0c909e5146e035826c8a2b176423881ff0bc114467d18ca08a0b019428684391e7913ce1fe842f19dd1376166826c89a72ac41188aa6899f2ac40968b08899313245b0866d16ed1326338866b16cd0a6e34f829a89431a7c16b8ca0890f0a1c1418bb2820f041c50181b1120111d635088be88e73ad4638436f81be0dba237c0c71fc5115e033901287cf00b41f343df87be322a225c19110e911161128e3e88870fec817442d886235f220dc24912e9105e01b9000881f19047c6421382e6084a113c167044d056e0d1815a881b036c20b4407869211ca202c4910a550fde16b8f7c87cf006c7bf43df9bea3d021abc0d71ba10276293809c8643013463c43018a7e1692178c24f1fdd0b4601d822f1a8908e60cc8e68820f06cc0db88f480fb0bc413a405780ae264c18e8981111201f419089bd047226b408389c50c823b746f589b51346121c2a682d10f321e141f38510820f08e44d6807d00ae22244c9831d13020d944cd810713860c841ab89bd08b60c044d183df1382191435a853b136a1fcc1f3c13b1c6d0f7e2d48f350c1e296c09f430180fa26f402b888913260c744c083651336116c11c89ad020e270c19083571b4e141c32286a9138218342d48927055a19dc3e587d30f461e742e18581070a15346f089b4847301f402b888913260c744c083651336041c4e18357137a3ccc6a38f19138a18344e0845b124e16a415686770f961e8c6e785c30602268a083c32110c6219c0838fb31389041e0838238874319046d34365985e07021abc357135a3ccc03e89bd138a0d5c4d684f5134635fc4cd845b0912015c4c981b709da1aa41f3860d0a96249c2c282ad149a1e6a11ccc811345015e11c899b00ae152c7414057a06201f44de8057138a116c1ef836506ae26b2191c8bf04d908e611c83a111c508e611c8323130108e6431886704710fbe2d485b10d850d961b284ed18f90f9e79b86b911163c944f2436586ca238c1f383a18a8e0e821f3ce8313363ce403e89bd00ae271422d854b07bf) (ReplayFast.packedGroup 6 0x1ae2297c52f167614bc5258a9e86c73e0c7b886ba816702cc1b149538c5a1ff2464c45312b520d662484e68b0f20d43514085810a161a3e7c7cf1192348217dc2fb06c51a167a986848fe301fc07141f5855a0a9c4ac41f18fe207d40f889528a2f296c28b44bb8d420b5416b87d30976151c088496d8be63ef22b4c0010ad2095456642fb85f6204a4b5c6fd0ab125a626a8d7685ef00b416a82f692cf3ab443e496385ae3e9a19cc6fb18da04a202ac2d3067201544b343f59a9a0fd24a8c27104ea07744a8410f89f2151c087839d200d204e7b18cd08f531a7435087a88fef1c9c13844e79c9a139a17cc2f901da3e123b0c5bf1025182e19c87bc8a3701bc28d45478fee1d82042c0850a8e37f44b1817e8c0b182c1e5860492c703bc7b349618642236e01888da92bf0f3c1e984b88e4b1c9444e495d9bc226ba4adcdd107a9005e4af8016829300ac0a444978a76125a361c1e90d85048e16b81228a4f01b429345058326141211cc28b0471034e0698faa901f0d44407470185221c0211ac0470469128616a84a085bf1e8c16f495783e624b216fc38705bd255649c85908cb7032432d4949863a2612427c2d3068e1aec6ac81bc8e4b011c4a44685868e1a1470c41c58a8a071442785030e490a6e34e829a91a70e8c1c988d28c0334cc30042fb833a0bea4a8c3391f15253e7b18fcb05f50a0619e828091fb0f4447e4017802e2552310c6451fb5177631085dc865f237c197832d12a9252627380890152091a47cce5311f1247629a852c903f029c78b44639cbe36b41eb442b88c610aa004c06f001111c623886568be317c440f40098c3a01ac00447fb9ed6247417e45818b021af226ec06f00d6028c05784dc8013002454687fa928f00a401585bc927f02e41a781bc8777197431283ba8fb30d3c3ec4123869e048c17e4939814e3a9240ac81511d524d617e8ce50d7918de31b8e66911b31246d446038c4a1a4211bc2371e1113be320888c87771ae478686bb0c0606b41dd44839c9a235a19fc33f1f690e5628183948813120c27784088e4b1c942d2492996a604bc58b46f188d6093217bc2f71f961af2105c6f104161aea493c19f0d79247626f891585d61af2484c1a51b05241e76b8aa7025a2bea42fca7d14e229ec53b885f14c924160978a82920715a455a48d586ee2d6a0d8c1b7036117b62d485ec836306c446a426191f604b41304073825a01ca480cb6b02662b7a47ec3cf0b49171631981c70b49125e52184970a5913ae3d585c487071a841c143f3803e00c4038865707e5139e815826e87db0efc1ea414982920fb4202446f8d42139c1e584ea856b105c36d8737056a11bc5db44cf899e04cc0978a9491f72b9c5718ae087db0fb405f48f7979604c458c48f5a0ba33e40618a7491e323c42f385e9181923c65e285e517a123be59b8bbd04562e0237bc8ed044a1bda476cac9025a2c72474cb7d14c209445d948e7815202e40e448e5839202e416548e3807200dc00043838d3e0e0a307c0df08fd129e30785a9094d234e23887410d2d16e670585b90ed10536219814c91930a7435d46958c820f7a16fc69505bd231e037806b04e523164c5832d11dd230618f89c6911b223423e9019017d1b0e7fe82970d751a6e2d585c31ce61a6a1cac53d004a378c644839508d6123436186330b4a309c6238422916b0ca467048a98366258a451c1b10f6d22761398b7904e9224e08588a091130ca44624881865a29b2409c813150e07c44a7487f80f602fa434c989065a23b23dbc8f7036e240a3cec86903621edc4ff4749817a1d22220c4410a4105460138150868b0d143ce465381aa194a178c0c305e121be219886e8373034c0dc4821896220820acc1a502b1198e29d88b48c2f0dd430b43e7805e0f9a185c0650cc50a5e1858296896b05d425a8114866709ec199405585fe015243ac02f1dc50536067814c8ad709fc2b5474981621d22203c0b9080d21ce0648d8887730a3c1dc40d181a240d2002c18d000921be0c6906c90d7034451e40078326001a0dcc18d03710ac631582b090d323c40db88fc90cf0ca40db88de90c70ddc430c04f0749216e484890490a721445f4899490a30c744c147f98ff2274418f898e8eb724341558938887713e445541218876048211dc1ab03521af20a8c02f00361d6c39c823b02a202fa2bac8c7063a23222b9c34b0ae511060e0841b92b6106c4a6894e8473110411c43bb877615d2426c32d1191212e0768fca9007173c401483da0b2365435c483581f20bda418c1ab05f920b601984711e2920a60de86bb053a0bf2330c34d0cc11c5e1c98716904f173c1ee482181e63d9a40ec9471251176601885d88a231914288481b8172029c165481981da0bf2163c2c712511766017801f191e19142ec4815815202f423f47178b660e8c38b45d98c3a183439a84710bb1204682c868a901f06c4479480389521a8a400cc6d1a651e161a787848ff30c74192897e8fef0e3c3a142058062007c10244919ca634841374149892205223f9c2db05f91fc60fa891e8fcb0d3c1a6847a8e2f1c5c3b4447b88d211ec05f47e3863a25e23ecc34d017d0d0e1a187d88fbf332402b47d9868a02fa3ebc32512391f560978b268e430b4c39045f984de17e413847d39a2a12ea3e8c6b30b491f361c780328f8b))) (q (q (ReplayFast.packedGroup 6 0x2f440068bb901ba2d5c0638bc9014e01fc18c87db0ede074443783090266130c11e4319801a2ee406e8b57031a031c5e48433018202ac32789b51786034c3b9879108ba15541fc850b1d4d034e0538cb9087e3f9c2618b19026608f203fcb57031a2f4403180c7179210cc06080a701a61bbc3358cb9179e04e45e583d10701003603180c7179210cc06080ab054209fc32987730ee21dbc36b86e10f3e004c2c280c5032e2f0459f86c1163200dc5e380f506320fe42008f9317862efc62485c8800b02645e28bcd018e2f2406c80d717722d5c0028bc700d200345e8827f0cde034a006cbc706da035c5ab80d91772031c5e48bcd0c9601fc0068bc280ff10cc01e89ad07f621e43b9877100b608c411587510ec609e41c58637088500365e3836d00d2035c5ab818d01b22ee40638bc9086603040068bb304f2155c0698cb90ce20eac5e784c500fd00365e380d9018e2f24054800d018a097c6f340c59da63acc5be400d818e2f2421980c1015602a436986dd0eaa1de468384610bc619a4333400581b22ee40638bc90866030400286d30dba1d543bc800d08ba194c1b383f90b6e2f42002c0d91772031c5e48433018202ac002845d0ca60fe40628bd080ff0f445e5400d818e2f2406c8bb90ca62f4421980c108ba0fe474584610cd2035c5ab818d01561f0c2f18f011766115c3a785550a163e1c351400581ae2d5c0638bc9086603043b9876f197201fc0028585001a0c2459f83ab02b3130c7c9407f81b22ee4055827f17a201fc062c3f11d160fca03fc0d9177209e45d9827f17a2031c03f8bc88133031c5e48bcd08661db40628bc706f2056453080d9177209fc13c879717a22ecc3b985b70dae01fe03f84111bd22f0c769809882b32f343b680c5178e031c5e4843312d21ba43bc879702b125a65e6876d018a2f1c0638bc9086625a40accbb901ba2d5c0ac8133158525a61bc827f0f2e2f443b985b70dae0fe420b82a30c7105665ab80a7131d03160638bc90866029c4b487730ee21b5c3a887630dc205645dc80d901ba29845ab83fd018a2b0c4c7c13906122f2c26d86fc82b3031c5e4827d04fe09e45e08bb3131e29840ac8bc3078a27fa0acc7e9105e142c286815d02b22cfa4ffc445082d263e5d980c71792263c5e782d116fa097c630498f818e2f2430683c5178600f41fd809906d6110c1c5822b0c6d25a60638bc9018211741fe83fb14c22f0c06c898f17711db60638bc9179a10cc1f38a6101b2035c5dc876d1a061e5c5e78bc7078a26b45e1476d96ae031c5e4843301821dbc2c2813906122cfc3b68bca8f2f031c5e480c108ba0fe461a80c71792194c6818bd1179e17d47458f951fa90f9e0638bc9179a10cc060806307ce2c640cb879f0dea1dbc3cb845d07f210041fe8bc3178e30d42858553098e212e1e18bca87cf031c5e48bcd0866030405580a901460f9c5ab904f177200dc3608bc706f2212c2c28b3f12d2017c43c86dd08021de45e1898f9a060f145e7496981463b4c07a8f9309b613845e5832112a304dc561484b806e031c5e480c10da61dbc02f845d088a10041e28bc28d8300dc5dc8063018e2f2421980c101520ff432d845d10f20924127876f1da62ecc2c280131c562cfc1878bc087cf018c0638bc9179a10cc00283e688e3092412a824f16fa379c5d943e7818e2f24060876f08ba10045e183c303d704e45e540d19bd22eca063c0db14c200dc03180df16ae03845dc80a7014604e4184813317962b0c37e80ed0986136c26c8bc505562f340c683e70da61b5c3aa80d1018e35f41d58bc117662f0c1b3896903d6013c01943e78182017c1e9844487630c2409984d910962b0a1c0cb57061204cc56186fd0986136c1d88bc4863301e403b824f02ba38e45d9423d8dfa2b0a0ffc95106c100860a782d306320f9c1c0823d08e207fc36080209283268c0e7470d83420c6a361c18912822a32207c72b0e19082e3a082f48357225c33086c30f8a3a0c46b820b05fa06ac0ee85a70e4e103a4b2cbdf044a300233fc59d0d66259433f86a892cb18bc6a949038a120dba2b4c36b07fe092c79f807680e701cc2b489028ca300747f843e58ca20f921d8cd7d076230242f58bc2928325e445248f38a8213fa458c2ff0501228e16988f90c0d0a9e1538a0712820aa44b241cd9d5a073214ac2950f0a14ac05f451f81ae147a2dac68f117218ac2da8c2907ad1d8614e8ff305ca027a110c27b044222c22e6c5cd1e0d0cce0ea8221066609ec10841ef8ec22a1c4c781ef12c9203e479880f036628023dbc7b70366228c50249e580a2012c44e49c583521bf24b0ce5912c1270e0e08242902320441eb424583820912012c5030049270626f8c48937b26b47a787e8936b100461c84ca818f031c2ab49af819a09ec7f049ad885e0fec3ee49a58e32312211bc26b046d268e0cf81a10d79109609b842502622a124c1c0b91305266e51c8a929327368441e445187aa16742288f229307029c16646eb8dd623ba4c0c267059125fe568812d164125e605e8d0c92eb0c6c05c897381ba0b324b7c2910d75252e4838231099d244e556812d16051ebe08281110e821eba30bc2d718dd12ae19e82fa887b12ac30b83d485572f1421e8bcc854f0aac15389728557244c155894a92b73e4c7748e6092b3141c63e4895912a) (ReplayFast.packedGroup 6 0x1e2418284c3178a0264778800c8143029c05480ab0e4e298401b80dd00fe02745e680050d42031c5e480a301e2089c59f81930142034c0ef832106ce03ec54d8207040216fc2ea8249178610046d98753071503ee00280a7015202ac3938a6100c600dc06e8bb9018e2f2404e8bcd086623d413e827917820a5c5d940d3814e02a4055872714c2018c01b80dd1772031c5e4809d179a10cc0608ed316fa105c47a82550daa09fc3708bd10cca01e40698bc6814303745dc80a7015202ac3938a61018e2f24026804f1da62df45e1841704aa334c6d9407f813a001435080c71792142c03f80a1167e14b4359853901f629840b0816316ae2b0c06e8bb902b201340278ed316fa09d45e182550802242a0acc0050a1601fc0508b3f01f629840b18ac301e2027458a8d6881f70274002850b01422c5459f807f02ba035c5ab815f158603c45bd40a180fe057400280a701f60b4c0aa407f818e2f2404e8bcd08660014060815914c2018c03f8b5701ba2ee401b81ed0af202645e58bc5032e0c1458c80a11fd62cfc152830d00ea2f043d886de814300dc03187070e121b5c37280a1082e0a8c03a430d800a0c340b3812d15850c1607b84db0f11065e04e8bcd000a065c0cc8b1905530bbc5e041ed80fe2d5c06e815914c202745e681ed01360f9c3608bc5001b00345e341ed8182031c5e4809d179a10cc0ac8a6100fe2d5c06e8bb9055207445e180050aa607b458c82ef178209f418242a9806e1e443c7874f0dae1b843ba841700ea0aa423041ed813a2f3426884c710962f120e8c4011e8620ba03fc09d179a031c5e4857d035e05645308005014e0c2409c80f702522f2c26d807f178905660638bc9013a2f3421980050182036406b8bb916ae15f40c681eb05de2f041a9827d03721c3c0e885850aa6056459f41eb81ae0c2204ec09d03d6001434f80a70df60c2204ec1eb000a1a7c053809d17861bec47b83d10d55027604e8b3f014e02a4055872714c2031c5e4840100c6028c3978bb903d6001434f86fb163204b40c78ac30ad62f4435b8bc104fa07b41248255049e2df45d9824518b907b60638bc90802018c2b58bd1000a029c34f86fb163200dc31c887309e61b8c5e28bc70dae3f542fa89fe813b029c05480ab0e4e29840638bc90802028c3978bb903d6001415286390dbe0c643a585931272027428581ec86330c645e542a5800a1a7c35080a90492093c15241ed8fd22f1a0f5c1eb1786031c5e48311178a0e0426c8bcb0f1607b45304381898607ac5e180c717920c445e2842d0eae1b8401e83690482001435080ab014e02a405184e906121c9c3978a611da61004208431189ae0c420f5c0c7179207ac2188bc507860c4627188f6854b0c445d941eb83d62f2c26c8b19000a04b456180f10d8907ae0f5800509da0bbc47b41eb800a02ac05480a3178207b453081eb16ae1cbc5dc827d054a2f2c1828191167e0c6609b8ac305a636d2182c0371772018c00280c119f2111476981df1c210a965e080a3015602a40f58b570e5e2ee413e81ed14c200dc03184c3000a030426b84d9178a2c640ca86f519f204b43af8ed315863bc40ef80f10b922f1a0f6c0d716ae07ae18281ea800b07b45e5800514c2035c09c8b56800b07b45e58005018e2f2405382a5178623dc09b878b15862f1427186fc854b0c6405180ab000a02a41528b570e5e07b45e580c71792029c47b813715861bf407684df06ee0c841f94319800a031c5e483f907c50a960f681ea846708cc59f41ed870229840638bc9047a2f142188005015602a405183b116ae1cbc5dc83e5054a0fcc18c81ed014602ac0548b570e5e2ee40638bc908620a94306803701820da420886e30dd232e43a88779085a132c1c5883b08be1a942f687ab0e59104605180ab01521cbc5dc8593006e030431c80770492093c0ae8bb30396305471543f397722df40628cd30ffd0f961fc8005070229840638bc907c70ff45e384011f9e2f0a1d8c1af06d90e0600280d706d90c1626c830486db0ec45ab423d87961aaa002c0c7179202ac05380a9179a10cc002857d0af22d5c5e5872701ba29845dc8099178a08f41e582a5818e2f240608bcf13fe19c467f423d800a02645e280a7015202ac0638bc9179a15f45ab872714c215e45e5840107862f0a04cc0a7015202ac0638bc9179a15f45ab872714c202645e3823d014e02a405580c7179215f45ab872714c203745dc8471014e02a405580c7179215f45ab872714c200dc06e8bb90af22f2c21980c10c721b8c3748cb90dae1de44ff841708be0a94677854f085a0c661e88bc28133031c5e4857d16ae03745dc80a7015202ac3938a6108660db41fe80990cca1b8c36f8cb90e963bc42a683e2813302a42384005818e2f245e6843301322f140028a6100fe2d5c06e8bb9006e00345e383fd0d82196c1518878801b00dc06e8bb9001a031c5e4843301820c6422e88790ee23b4c37086390492093c0684319818e2f24055823d87f2100473e8bc281a70fe420080d280ff00340638bc90866030403f877308ba0fe41fe8401178e034e5e183730b6d01fe0d780c71792029c65c8139061204cc5e58ac301da1bf4261842d00b71b145e1400d818e2f2421980c117a200345dc80dd16ae01fc5e3836d07fa117402d87730ee2034c3b183e480ff)) (q (ReplayFast.packedGroup 6 0x116021815d14c200dc5dc804516fa3b4c6a08cd31a890116021815d14c200445e180371772032402883d113fe1b5437082f100ea2ecc1248cd6808700445e18bb9008619c4022405b81da1b12021c0111786010c022cbcf07a22f2c47b813720162b0a021c60d177200445e18a6100c611640058b57000a3d8401b8d4500261b7466d83c30ef20aac6818577039206140cf88f504fa2f02009c45900162d5c5e588f707b604dc0a68ac3179a0c44774401194c210041c2845900162d5c00880130e02010a009c00b16ae003420080c900c61c045e0805b049236cc37486e10ef21f7422f85770cd225d40098d1b030a067466a8b1911ee121c096825d158612d435a40138572002c5ab82491b661b7c5e0800d03760afc0098487051609745e886b51c021d1c227816b15862f345e38045167d004e5e080c900c6002c5ab80050f3e004c0ca8191179a2c6459f844d01ea3e4c20282f505a63e8202dc00b16ae1c045e0800d08020324031800500b6057441786df0dd21d2c3bc845f0cd20b2c40d8277051a0a4c3cf801317662f440ca8191179a18c458c8b3f178e03d402e405b80162d5c3808bc1001a10040648063000a36c402d87710ede1de43b186e1105e01e403f82cb04ee0a34149879f00262ecc5e8819503222f343188b19167e1efc5e3407f837e0034064806308b20af403f8bd105161e7c009819503222f3458c8b3f0aba279a03fc7470566165c33f407980162d5c3808bc100c6346c7d78185033a206c59f86f511ee058c1458ac317a212d4159405b8fba117c2bb866911c9010e5e0806d00de01c475a8b3f1766108c1838870802329845dc80430ea22ee453080110087100437187730c721ffc41d8249049e2df40688bd080232ee42008043070a018c0058b5719721b5c20b89ff1b823b4c11580111586013402d8079178a01fc77484e109b63ae203fc3cb11ed01e6561800b16ae0da421883ad071210b41c586a5093a130c2d481131dd237cc0b38b190f5a2cfc0c7856b0bd9016e56180e501da03bc58c88f7167e063c2b583cb178a0da421883ad085a0e2c35283ef09d617b2008c00b16ae04dc0968bcb163200441e58bc480230da4216838b098616fc7838788801b10d42198bd10e8e2f32005c1af026604e41848ac31796003400584db05f1002e00681af02722f2c1b68bcd02662b0c18480ed01962f140058b3f00b6004408a849d096e2c545e1803d06d20444082804714c205842b482f308022f1c1fc824d179100460d4815d01722f340c680ed01963e145e08b3f0556130c26a80111c9a419a02dc00b035e04e45e5836d02662b0c18480ed0252016c53084f91e3d016e59f82ab178a2f340c680cb02c200dc07681290986019400286c5178635f42b487571972016c5e3400b835e04e45e5836d055600345e6818d02662b0c18480ed0196001403681a31f260bd4261800b14c2018c03c815d0366279c0aa8e390a160d0c5d98f3d0aa60a143a78bd10eea35242278bc9178e0ff422e400b80da37940b6800b06860fa404440799f26130c5e280ed006e01e45e386c517863bc41ff880c80f3018c7c984c3034603b400286c5178635f43ab8cb900b71b84377882f04ee1dac5e4400d835e04e45e5836d179a06340998ac3061203b406580050d421a7c0068a6100c600dc17782d305aa2f043628bc300f22f14155807f00b62cfc036815b1b72068c7c98f7502ba05243b584c301320c845e488e90b61016e5e6818d0196058402d407f817209dc37d86ef098632e46be405b82762f0401b8bcd00b602645d9848700fd0266031823f1ffa09245e8807505161b3a03cc0ed09b604a47c980ad167e05842b48bc706f23f54190860516fa3ff40208bb280b7016c59f8bc1006e018c5e680050ad235f45e3875719721b8481986ef00ea2ecc13e828b04922ee45e882bb059500360d7813917960db45e6818d02662b0c18480cb00f20032008cbc5176621b481980111ac101e60d18b3f00ca06a45e080b9008e01ac5e6818d01da0b4c16a8741024e04441b3815d092e01e45d98487060e01fc4ee850d178e0de45e282ab1ca901fe18380650aa2050a03ccbc1035e08fc124825b04be2ee41af8ed306a621ac49e854d12750036023806b0d3e0db418486fb05de0b4c16a820b0986136c5e08de506ce2f141558b3f00ca0eac65c90330dde2ecc1458ffd17a10016051800d16ae01e4530800502ba04cc56180470f5d0016002807914c203645dc80c7179202745e68433001a2d5c0c6807f0e22115c5d981e903d603dc054813315860b4c023823f00f6044203fc07914c207ac06c8bb9013a2f340068b57018e2f2400281b906a60aa203cc09d179a00345ab80c7179215f421980c100f211743b886e100fe00dc03b407f81322b0c0068b5700fe029c0ae8161046501e60638bc9080201e45e14099818e2f2404e8bcd001a2d5c2be8433018200fc0b281d1178601e47a1807680f301fc0638bc901560fe41fe8ea7178d003604e8bcd000a02ac05380a90e4e03745308bb901422b0c006870700f2092412782a517662cfc0c981e9047e058c0748d5c80f3003437180a7015202ac3938a61006e01fc0638bc9018236cc332807917862f1c1fc8ea6801b028456180a7015202ac3938a61013a2f340028cb9025a04dc58c8bcb01ee) (ReplayFast.packedGroup 6 0x166c00781c919b606140cf819d179a2f0458c83d3078e0f345e78bc505562f0c2688369075632e43af86ef0dba0a2c13e8487082e2f445dc8aa30d0203fa007c00d14c200dc0038bc900162d5c00283d3078e0f345e7861d002619a423480150d02003c5dc8a9b178209f43fa8249049e09545d9824516f900560038bc908da2f0c5e28bcf02ba0034530803701862f445ca87570ebe1b8436e807700ea105c1ff824915462f1c2da82051851004e0038bc9079a2f0c1e38bc506d20f4c5e7861d02ba002c5ab859b001a29840618063000a00fc4ff841717722a8c4ba8701002603fc0dd8bc1167e121c00a816717a22b0c0f2812d03322c6403c8bcc807f003453080370186001c5e480050da61b543aa86e11c0a01dc5e883f9089211fa009c61d178a003453080c300c6001c5e4800b16ae25d438081bb178200540c88bd111e20a2c32c4011822a044407984b8801b002c5ab800d02e62b0c0968b19026e2f2c0038bc9157e01e40ce806b002200541ad86be8023001c5e4800b16ae00340b98ac3026e2f2c1e38bc5079a2f0c1b483d3179e04b458c8011157e01e41558169167e01740ce803900ca03a40358bb9153603347098cf9112209dc3ac88f08023002c5ab800d02e62b0c0038bc90b36010a006c0071792002c5ab8005001a07242cd8bcb11ee04dc01f8ac2801b001c5e4840d1786002c5ab8185033606840cf819d167e2f345e08b1900ca04b45618b2f04262ee41fc840b019a09f45e3836b08721bb41254007801a0044003800b16ae001400981c90b2e14fc5e5808912a1004e008800700162d5c0cf819d01162c640e5812d06c22cbc561400d802200345e28431000e002c5ab8005008a15dc04581c70026024c03f80050022002c5ab80450116071c009809301360d4400382490d6a09ac1348bb91da633c4062408b80162d5c0ce8b19002223dc0968ac30a060452009c0450aee00440068bc50862001c0058b57037e033c009807f992202340438ac307f2006c025812d08ba2f0c58c877306d204a465c84c30755004e00380cf06a200345e2843104d61ad45be826304d2004a022c00b16ae001400881c9033a2c64003812d1586084c61f8c90802300345e28431000e002c5ab800502ba05cc0b4817715862cfc07480cf025a04dc58c8bcb033a00440e7805d008a2f0c1b48079179a01fc5e0808b0756130c17d408b80ca1d5c65c87050dde2bf40a0827717a21434393844f178d01fe0bb80390d6a20e425584c309aa090454d8ed30092174c135820880f31364255405d80162d5c002819d039e064419e8bc0808b0d4406786b500960014694841f16fa393c167826300272ee47698c9517650046003800b16ae05cc56181371796033c0b48b3f02ee00345e28431000a164c5e686b5032600445e1804b1a52107c167808b018a2ee413186d70aae2eca008c00700162d5c0b48b3f02e62b0c09b8bcb0b262f340c98577025a2c640ce8039001a03a40328bc50022004c5e3850d1379004e0058b57000e05dc35a80cf02e62b0c0b48b3f01d205740068bc508621054048823717663b4c4368701178100461b480cf0862017c67c88791c261b7413b83fb11221de43938bc708c2113c3278bd0801b001c22c800b16ae00340088ac3042632443238013007f011c66f401391ee104c648804702e6084c3a28c40802304dc11e8bca801b001c0058b57001a2b0c09b884a801b1074109400780222f0c01f88f7078600445e1803f11ee0f44530800b16ae001c0cd8b3f03422f3401f8b1900222f0c47b812d158612dc075819f1782004c056800d0192018c5e78045022a05740ba81bb10da0acc37f8bb2800f00fc00388f6808b2f44478866b0471001e0088bc3002600fc58c8a610192002c5ab8005025a2b0c0278701178201140e3831b0e1605740ba8593167e1ad45e680eb0866001c4368bc717660dcc146825d0e72090a022c00b16ae00445e18013007e2c640968ac30e0212dc027804510f6046a022c01300162d5c01f8b19000a00445e1812d15861c045e0819514c203240e4815d02ce380459f80eb008a2f34219886d17660a3412e89c2808b0324031800507862f14218886d17660a342c880b517a22f1c14586cf1c4100fe0058b57007e3ba45618013033a00445e1813717960f4435888391025010e09b8bca807f29840088bc30026010c022815d158600fc26180c900c6002c5ab81371796136c26a84d9178a2f341559021178e01c41b9805d0e022f041058199090e01443cf88e91c3501760ae8a61158600fc0058b57033a001414687331c9a113c02e8d09107101765e087bd03320262022cac312c6002c5ab819d000a071c1a8835b0c162f0417a8fc505aa2cfc0b18cdd17660a34761404392c6130c0058b57002600445e18a61009e011402e804300e22f1c6b380c91c421b8c65c83c51de22f1202ec037009e130c1b98371178e2f148138c58808b00445e1804f12c6004c0058b57179e1874021803100b631642a38f668087013c380820a802700445e18a6100162d5c5dc8037008605740228bcb11ee04dc5618ee900f201745e78a9b0ce2004a03cc4c310ea0dc45e39021178901760058b57008600445e18045179604dc56188f71dd2130c076815d14c200dc1e28bc520422f1c410807109ca0c841f983f91f9d)))) (q (q (ReplayFast.packedGroup 6 0x5c43381b311b106a629481150736049424a8c2b0c2d069e3ce86150f6d05566e984a502a9068e1c18740834311d4138419f8b660eea074c31f01d1066e02883d4818f1974063419983be07745f98c64832f06541ea4091812208bc1148a54832b31fc6ca4181822a38746178bfe82eb19b402a411d8bae080a084c8ef026a0652081cf071c3903563948566810f3e6402b40739c6e0d1c70c8c1d034e255435d4025913e2be4039813b004a02a417181bc804b01cc57c846b0a7e13f42b1850906020ebc09d82e502ea1a7c37d802507f203442bb840f023a0604211842118820f5439382031b2a007c1b38087198631d408188ef01aa0422081c103084a035606a8054830301cc29f846b02ea14241808af9027600941c683990e8202bc73a8ca9037904767ea811d07a905d62b289270b4101ce012853f08d613f406885771e92142444f8d6f184a264c319856306720604351894714ae0f541bb841f02ea079c7268c7d00e605842324181984a191c29f846b09fa14243198339113e3d244c9802501a215dc34e871917ee0d8c1ea841f11aa03f40c08e0311ae31f403940d3884a23ba039c64704060fe463a8073119e0654084890f09e2034a096c6f30ded040e0988a8f15222a0c0818a84821304b45648abb15d2040e217858281ab04dc4bf8655025a3cbc06a875b0206042447681d91c25065637c822b044a2aca0c9c29312dd06464d18730831b059c08a418581f624c44998715125905de111822f1769033e0d888a911a1030e06780c314a505d63168da882db37641f84169a03a19cc33080be80230044260412d966204b407b4161869a20a20afc5091551056e2ec88da82b316ec10e4151804e149a0a6c4290855052617288f882870c94440413b8a121ab202ac81d00aa0b1a073c03b06fe088204cc021002d010e00d84490582169c0a884190f0d008618f80fa802f005c42e88b0802f015c0a48045137e263449080171372185404c4017931a01144df80431376202432580170f960ca446f813b0f062d7a00bc85d002e191402189bb1fb607f473d87170c3e1aa42768385029226343be8f9b116a2d7c29d8020808b005c02189bb10ba1a52021c01710ba178c022860d1242184c30889bf008626e203bcf3300ed01164c68017028626fc0228c2f0c5e37ac43381cb01cd01160a189bf002e178c42e8045027f18a4021c7671f46197c1b186610a2a048c021404580ae16b44cc8143137e26e40a68045027e0e1c3d387811e6631cc4d484ed18cd039e022811501ce2ac20a6c143137e263400b83a11169052600b8c2f1159050e33485e3109e2d7a00bc32f0382005a0a0c5071bc102664cc809906a2192c35d834716bd043e244810e813302642d5850712420ab433a87cb0f461ed42e18635070a0f844ae409986a201141c3809916bd04ee4908f19055a3cc44dc411b868e0b4c7428c211c6d044e2018da481ff133c175890081f703a47c089cf00b237e207cc62f0ff903a64be80f913c6254c07440f992fa3e044e782ff12b224bc80b8b2b008a07cc45e851713bd03de56d86a715d901de3148397148a11b403b40e9864a273a001cae500062a42069c07312190346732855f0a6a240a064c89311b1031e23d8602818b1aac17282e905da20a205acdaf068e0b4c3fd8b0b01f21602050c61f0d51027625582f71ee1026e3c286b90d7615c42b1834d068e1cfa04cce190f4a015a03ccc1d068e3d441698d851052158c35d8f291f2602a414c8078805300a400c884681273074741887c81173e442ed407f811618ac23b863d0a1201fa048ca5f0446299a046c2d30751022e31e86290d52162c35a407f8cfe1a2a03cc3431ac501de31e88b907ae0df4408406589ea070a02ec507170901164cf804513dd01661608641067a1f1474186610b4e06840d587f6808b01544ed404388f611f468e403f868e228a00ac6fd025203e425e4013985e080a007cd5b082d00365f08c1b0bd6305a005cbe30bd23062003c0a90526408a002c00b16ae003c47b8bcb026e2b0c076819d000e2f24002803f08ce0054006806d02ce0d0c0aa400d80262ee40058b57001e23dc0ce8007179200fc2338005002a1cac5d982790b2a2f342bb8bcb026e2b0c77484c3001a29840618b3f1bda14145e388750de100560038bc900162d5c01f8595179a11ac2bb80131772003c47b8bcb026e2b0c77484c3001a29840618bc105ea3dac7b6827d002900fe002800b16ae001c5e4800d14c2003c47b819d179604dc5618013177200fc77480ed0392073c0ae816706a22cfc0218bc11ed6112c3a48bb30c1e1d746bf8bd11c3a2df476980588087002c5ab800f000a23dc0ce833d039d00fe061866908ee11a40e481cf02ea0d4434186b506c22a6c33c872b0569004e0078bcb026e2b0c0058b5711ee06740038bc9000a004c23b86870392073c41c8e008027002c5ab800f11ee06740038bc9000a004c23584670e661c040038bc900162d5c2ca8bcd0aee003c47b8bcb026e2b0c77484c3001a29840618bc105ea3dac7b68487002b0c6448e8c35167e14145e3401380162d5c00788f7179604dc5618ee901da06740068a610186001c5e48005039220e40ae816717823dac59f87490e66183c5d98d7f008238745be400f801a29840618063000e2f240058b57000a) (q (ReplayFast.packedGroup 6 0x13fc1b785630aca0684054840f01361ab463e85a508a20ce461382e51c32034c48b409b8a360dbc2b28563034202a42078df718fa3d3448b81a30a3613fc1b785650ac6068436586a911fa309c19c809b053a034a0d1c51b01a20dbc2b285630342101c0cc41a18e4e360405f4161834605820cfc6a90c5e31fc427819998fa21f201fc86913120c7c4e587831e9a1424356831f007e272a04ecf4d013900967a6802482e31e6c4ac844082df21dc43e401d803a007c2de416b8a72011209fc39307461d0209ac4531ae101fe118805480f719043308169203a19cc161807b0a1e13ba03bc135064a2302006c2d3013e181a005c00b0019010e09e80770b66054c021807f027d022e403815280ef18ac322808b1f46010c03f816b1cee01dc6f786a90c02072c0b78027015a187410c84ce82df0ac432b407782d6191403b86b482d701fc0218ead00fe18ac32285db11fe010c354851505620f3468e82c304ca1a8c69980fd128205ea0a9c04300c621f2005c00b0bce17945eb407780fe39dc03b8548829315bc35e413f9d5a04fa04ec09d13ea0c944d540639e32018a0a3c325028b051c4f88f4d0c4e351c0a24147828e178c42788b6828f261c18f89c905a6051c34283471c6e307463981490fe5051e44183df0c8233a20a2c8a10f0622da033c067088104f61e0844082470d3c091858082770d3c41886bc826b25244bb4061996a0184363412b9166087a087cb250db103e62b1840e80c701fc721806300e5023e0f18d5480af22fc38c8246808b023c02289b700ae31f45a14057936e1404192813513f90116317810f008a18fc32089711e663d2402b81f101f1015e09e805702a61c7a07ccf491bd63ccc07c89a7133a005c095899681f33d246f58f3301f20c944fb89f313da27ac095c5c71e69011608780f90089015e4f08056808b37ac7a48c7309da3ccc09d814508b204ac19289971362269c4ce8045113231dc34c412b9e6604aa0a2c68b0cba04ac09e8325132e26c44d389b3133a01142048611123d04ee7a48f33027504f64fd8056827704ec095c12b131504ee192832910b22372087c0f910ae110403f819f027d010e31e862b1e1e0b142668e5d1f7605147d1834100861452012c025072a0452047c08f021e05044c5410f8cd204ec313810e82773d246a3831d00e625ea047c325011e04f47a6850918fa04ec442831f118a27340a488f30f7504f609e89f7028331f42808134827b04f478c85011a8e31f430689ed13f2019418f88c513d60d944e6413d825604d619e87fd05fe189c093412b863e01cc4e641278d7a0bdc1b1894e813b0cf478582ff0139023e2838c8118fa023c4c58669021f0c74427897a811f141c63e8c810cd20c9418f884f139901a60348bf90ce2304a034c66b0cda2fd2033c56d0ade0af2031ce370a3a3072030c061024e018c3f7832d1089018e0308325021d0186093813d00c2018c193882b1045018e030882b108901860d0836500c23b6c0b8806302820004030806900ce29a4185830f028e0c2c03480631e761af404786b502d629440348063025604d452084d914f105060a08171061605bc0cc41419db601860b8853b0342053c185817f06ca3aac73e814106ca0184331814f0616023c5a08f110a76053c0bf86631eba14b470e86a104ea1ca418a417182e2068642a8845063a20fa0b8ce3702e2066604786b4830b034476d413d811e20da093c0611161043e19487ea81d33b4448940b38f4209ba058cce304e9025e7cb8199006502366ed82068107120c1a386ba80a702341cd873b0106122404684fb012e1f4c45380b106ee321463e889b1fda13743a18e4d0e3a1aa41e284e905d60c4c34b8a471f9e0f3c0f3810d0b7203a413682351ede02cc7e783850d76192c029810f030a0152087c8ef041e15fc0db82e113aa271c1f089cc80a70c7c42987f9122e0c74477820f132215fc02940e98106122404684fb012e1f4c45380b1190a31f444d8fed09ba1aa41e284e905d604342dc8979114a1aea059c0e9002d02c60d48110812f023404184890d66150c2a2869706ee3cdc2de888d003a139a046c4fb010612247228dfb190e22ac6f086b3190a1aa434b8651066a1c94554829f0be617c4175808c8107020c08782d705aa0b4c27c843b1bf602cc0884083821e0b5c16a82d3012e150c3238429010622ec019811106f2221a04bc10f01620b5c16a82d30d3e12242a186470852020c45d80330222124c3c683eb012d043e08782d505ae1f341cd82d505ae043c0588d05022206bc453410f85aa0b4c08740b185a60b54058810f810613e405940838912191c041813d009a2272059c4890fa61acc2a289e51156317439240b1816202cc27b853d097502ce16a80b10166043c0e540b381620a0405982d505ae02c4019879b05a60d7446d81270d66043c244811111ce12fc1ab8322824f0b5416984891b4e17e447388be816702c43cd82d705a61a7c32286cd11a6177c28f80b306ba239c0d040b38d3e191405882d711a6177c3cd86cd0a3e0b540198fa503fe03742c780b308dd02c609381cd1cba02c20d7c6b3040e231a058c0b1015e3c2c6408666824f02bc05682d71cd614f435a84cd0c82049c0e28110824f0b5c244896109b9025e16b82d3012e3d9464640b3824e0bbc17380b28357) (ReplayFast.packedGroup 6 0x1ea4488827b00c23fb40ea8ba081b32c9c098823d181d02ee0a081cb022a2da40998ada816305042904011802a0042049c2eb1295022627683d107a6301a03ec3550faa1a9c0978b32803f014471d40158d5218bc2a28015095e007c012401598fa151429e81cb00a601f47588c7f011200541df408980fa151429e862f01b2150c02983d5103e0544049407d98fa151431784ad003e148200ac0bb002a266a00fce7718fe31f42a1801f00fa1acc4d08835071e185c019407d89721acc6f88c87097a3adc00f8c7d011208b473b807d102a02c46e6827480fb39dc116807d0d121aa2044c4b901b23adc00f80891cee081c0aa819881130f746438eb7097a014c63f8163011202ac0b041638c5e12e463f8eb7097a014c63e879512f205861ea8105077d007e0298c7d003e1f4c3598c7f073a12f4026804707b21e54139862f051a33dc4bc83ec80e301540f989e880db01b4038415781fa053a07cc69d01f2144209fcf2b1739044e16980c51c6e38641a386bd0d76044c2f785b30bfa1aa47838934808b04fc7888044829b191c0b5814c82ab00b416c8c6503ba2a747f2415396e62dbc2868b3a80a7014c27d8c7d088101c6038813e80d701ac43f40b98d7a3cac06880b9173905462238b9c829f142c24d41498a163232022c52d008904fe2988044827b148c022412d8ade0112090c5190089046e292804481ff053c02240f989320112070c53b0089036629b804481af06940aa40078172001a033c48b00cd034600c81bc80c701c403140c785ca0342062c019109d023e00789408117006444a4087803224fa03dc00f0f0501be4518720800f02bc0034067891210f2031c06f02a1016602180c480af0b5c2c3401d803a1a8a00cc62f003100ae19980048033018c3fe802b0cc2003c43e844112ce0e8403d805700c61ff435480190c821a4c0c88043005634141d0807b1f9a26942fc40198086019c161801914fe05a200cc063058619047878019005637ac23e8909001e01644a0804510fa1e3403b87df0ff2121445b40738da2133c099822f120900660158deb00c6003c16180590d5625040568d051e760cc400c402b9bd600ac32080678ffa1102015c02b011604f2015c06714fe00aa00cc019004e046430e80fe80cf00ac0318824805700ac33087e50d7a15bc23d402b810e1a4c015807300cd021e0398e83088100ae039813d076a023c00c802b00d601c429983bf15fe0e941eb40738d2601cc35a853b02a629fa039c2c3076a1f640a4847c80c7021c063864100c61a2c349865f08fa0d2c0a480c7010e1904349800f00c61a2c32f847d0ae601ca063c1c1068e307435d83450235021e04380c705a63d1a063cdeb001e021c1a580c711361aec35e86810ade205c2a440c7810e0d2c05c890908e5021e777847b00da01bc043844100c7018c53f40b3890602ca046cc490119023e64580d92052035c047833f018d036632e80d708821904311868c81af19743128ec901ae1a5422040d78cba18947648deb0086178c007866900de0064013806b00e2187472c811710861fb455e8aeb15ea2b4c000825103ae048203ec64100f9034e245804481a30ba418a88968143396426e409b9dba011204bc13f1005021e19d8316801f142400740798ba21ad2007c6a918fa003c3178c7f00f2106a012cc7d0a41003e04d800f004a01ac069826a804b009468486b90d7606b404d8509010e3964068800f0fc231f43e0834902dd021e00780250d7216342664025801e021c2c684cd010e15842b2809b0a121aa400788db0792396433e80d118fe1f041e786f1004a01340b040258136142404385610aca3c1c09480251335021e01285090d52003c33e844918fa1af42cf86b3134211e43ec40258a121aa4007867d0892026c2ca859911160dbc72c80a10ccd003e04d815f1cb2003c284809b02be236c012836f0a82024a012c5610329003e28483d50136014435485d511b6035c1038c490902076c0ee81df03c23c1c72c8c7d0f0a03443178c7f004a0e941fa853d074e1cec01183b304d6152c2b180d501c2055c04b800f01b22a3c043812d044a04dc5634087808a015404383250351036663e8a7b169203dc4b281630ae9003e284809b0d520f542ea8e5900a2081c0ef81dd11b600941d281e1004614f413580e101ae0e9c2b180d518fa03441fa8c7f0c5e076c12480d9001d038633d8ddd091d003e2bb88e304b2199c42f865b17e22c140078bda804b026c28486a90baa30bc01240d98a120f5404d80510d52175446d820703be078472c8785049203441d283f50a7a1cec01183b304d615dc09b800111c6196c54740d78602169429e83a48137142404d80d701b2038406e81931df216943e8827318fe14f40d040d78136064c2848c7d18e60b3204dc51b013609b43ca80d71206159407c41858fae00fa06bc4790a1202a428d867b033d026e284809b0d6609bc2a0853f0a36034c3c280d7030a158c46486b881af142428d809b01a61acc29e826f1e9a02a406b85a3034315840688e530f76015a0c2c0bf0e56230a069c0db0b1a1af435c84490fb1026e284851b06de15942b181a101520a5428d84ff06de158c2b281a10152068c207871d1dca026c0c280810d961aa406983c902c106a649b89430c1225120b0c33902c1034e0d186cb0a36))) (q (q (ReplayFast.packedGroup 6 0xec00381f9065607ea003c14103aa00ec004800702820014353801500a618bc02a86270c1a000c33b87cb0f921e8c19282dd128600fc352869b12890026317805500761834001800900c219dc3e582df02820c9448b814306ca24da004c141000f07dc124885a8007000c07380130006089413d8001000a2d0408a809d0d4e140400481031756001c5d183d71b821b4c65382170bc6179c82c8bac800f0504150800710c1002604e8501000a1a9c5a08225041a0a840218055014a2eac00482890cda2eb405d804f10420f0c3a086a3174a3a2c4d78437174d02ee1eb85dd20b1029628080050d4e3c4c5a082a11c3a1ee407680f301e234cc2668eed0b9e12d41eb807d20b219b4264812f1669027603f8f13022a02740818e1d0c5a209c699409d828205740028225019a2ea40148131046a059c4478b1314ba0bac173803720021b9c18a86d5171e1b847e0823e80ff0454284815f0a82040c2ce8ba9007a04c458980ed09c63d9c1ea401380060004009850700a6039c01ecba9005204c47748b1280532ea409c8b4e8027141c73b80530002373472c88db1e0e0784190802300ce0f74313883c8007000400180530a0e39dc009900f00dd004e001802904562dfc0028507002500a6001800114b2189c283801500a601bc01484b907aa123441e40298282141c00a804f071e12c47f9803d015204342e2802880df2f7c09c813116b23ba458d403d990604aa014c141119631640e58b7102622c0a001c0011e26000a003c11f10b5000e0018005005200040038003019a00f45bf803b00be1b5437081151ece05740768d411636298c097817316b100f60a08001009e00145a081151ece0ba4013814b122d001e0018001000a001c037803d07ae2d0403f8db705d21aea03fc3dd0a020f5c5ea8b7f17c237042e086db0f26186430d85e30cda41645f1403d8006001c03780cd00020014353862706c62f545bf803d00be1b543708bdf022a04e40ae8b591a8208d4531406f800a00a6118822b17562dfc353801397520bb40988b12800f3c4c0004003854200040018103009a18b478c83dd07ae2d0408a8f13022e06043dc80ed1a6603bc34784cd0b6612d40bc80e11b2a054c736812f1ca62c6a001c00100060a84003801317c218740ad80290b9e01bc699873480df05040fe885a805301346e682031e0e0e940ee8d9d0231000e15082310006001c5f08013901618b47f681df002618ea003c1db201e173c69980290e69000e002800307ba2f841eb8501201e32fc32282e51cf6124405e8f22800718b4081400180de000c31387cf158e01fc56a80cd00de001c1248005000603dc13d8225013a1b4c36a86db0e461b8439b82af00022b3c0ec831d1999000631688db0c4e18bc3538cd903ba00041038e110c72066c47d83f9107a3c047e4409d8282003c02f802b11c6268c74c407f8282000c07b862f1cb625e403f406f828201bc001862f000e13740a080030c5e2b544bc80f700ff0354015406f800601bc55c80070492189c00280cd0076017c36a86db0d921cdc03f8ac706c60ba410d80d080ff033413d8d13106501be1158ab8800f0504001862d0c5e0b2456a82031572216c0a082a703e607d40f74003828201fc2618af100063d340038ad5046201bc0e5807b122d01be0a08af1000e2b5411880031e9a01fc2618aad119601ec04e40078282000c2958f4d003201bc03f84c315e2187400380d50ef62ab4040807b0ab203a2040c141034e232a034c0e1185e060c35a8081059d000e00c8003018a027456a819300d102760a08af10462245a001c00300de01fc2618af1000a02745728f490d520bb417582db158e2b7435d8a9f0bd2029477f8ad5159e08c438d40a58282064c3bd89750a5e05ec11488cc813b368c1df400380fe130c00286bd122a0b8c4c9800280df050403f8af1000a25e456a823100de115422986bd05d6000a044c141064a213203fcd4715e202241188ad5000e01fc577800f028200fc1188ad5013a2ab40db8a090c2a0064505409d82821c3203fc01902822bc4044823115aa001c03f8577013a2ab42bd8aed0a0206dc01f409d828208c44ba8ad480ff0274308861500fe284c50583bd0a020f6a04ec09d1f6e140450886130e9a283a04eca09141a184c03f40899a8e05040c2407f9f6e0272003c043000d01be150860d0d2205d45794069828225cc0744007828201a42d98af10c3a0b244bc8511000e25cc7bd80e880d305045788005059225e478c8645075e0ee42848ac712ea08a45568ed105d601bc48b40618282051a01cc22f122d004e2ea801310c500be111822f17c100ae09c8137155900160a085af000a2da409c81330faa303c56d85090a0e140407689c51c3a3c7c05d86fd180a2e8453a815d13062fd41159010800b05042d780a5033a00140298e790a021abc0928eab111e25d460786270e4e2fd409b8a7515b63c4c70e821f00562e82002c141014a06742d78ee902521bec56d802f026e303c2848eab111e25d45fa800518160f2c1df85fb182201a403f400595b604dc60780390d56039401686270c5a022410f8f0706d200144888ba104f6075403040a5828216bc59380a50262303c28485070a02072c44789751e2606340b98bf5168e29d4075803701b2302c35586270c5a022410f8369000a) (ReplayFast.packedGroup 6 0xdc03a86df0e461b8c656800f01aa02640c386b7031202740bb81d71d2a324c1178bdc813b001435389290cd601ba02bc019001e03540c986b301c203b402b8f1311ad025600282e917261aea02bc005001e006406180bd032603340148b9d02f60b8c2ad86b901fa118c4c9403d800a01f4353850707ae003c01e8019013a035405e8193019a031c7cf809501c2040c7838056813b001403e86a70a0e0f5c617800f016209ac266868f0206027413080768163003c01e86b301c2025446d8f07029e02ca04ac4a11cf6264a03ec0050a0e0194353800f00320374044807d022a01ec0338c2f103e02545468e1d020603cc266848304a639b204ac005022a01ec174802d0d7a00a4079851302423c8203ec00501120374007801900fa0ba40168f2b0d7a025403d851302f6036c23f80ab985e019a04ac005011201f417486bd005a0b9420180aa811300640c9804080fb001406e86a7001e141c0328865100a01f4044809501b1022600286a700ca2a3406e80891e56024c0bd8909005203847cf4093801e006406d804908fe30bc71d40898126001203ec69d0d42048c37d894a8053003c014406581e20222016c00505d21d8435d4029827e1af2005c2490161001e3168642800b001c00286ab0c4e1ab4283800b020e2a2c0168f1e80171aac31386ad0a02049c1a7862d0671001e00286ab0c4e1ab42808127069a0d3c007803f0e4d001635586270d5a140409383470032045c03780050d56189c3568501024e0d1c31685070c1a003c03e80a500ee0c7403280fa800b1ab428086ab0c4e049c1a380770d5a1aac1e98005001e006400380170013116c01440078d5a141c01c85010d56189c09383470c5a0064276831f0216002c00484a7000d045e35586270d5a1404093834f001e0f4c1e884231bb2000c35586270d5a140409383d1069a0d1c1a7814d00cd00c60b5842700623764045410f8d72112404541078d5625b414d4057829205ea016c02d07ee3e0c02b40ab862a01fa054c61f1d9d00ce0c98032806300c4016814f024204f4213406b8156029c054806b04e503fe12b8327007101e600a80790d5103de2ea8fec81130224444802281e301ec0414013864a004a064c141019103b60a0877e80ef050403b40eb8282203a073c1411cb503960a0888e81bb05040c840d9828206aa067c141019d023e0a0808e81ab05044ba40cd82821dea065c1410d85031e0a08980818705044bc40bd8282260a05dc14112cd02960a088b68143050426e409f8282210a04ec1410eed02560a088928107050448b407f828221f203ec1410ff101be0a0885280cf050420d40618282041a02fc1410881016e0a0879c809b05043db404382824032020c14111d500fe0a08eaa807b0504756403b82823a8201cc141028900d60a0898480670504166402f8282072a014c1411329008e0a08918803b05041644013828224aa005c14113a100260a089d6800f05044e94003973a022a000c001000e0024001800b0026007401187c71cee0452011c2650046040c7f6850710420f72011c0431cee3c640a08981106e25e44c189751f3e387407080f301e22e74776808a803b00bc5bf82291755004e0a0801d0005002e0a080030012001c00086a90a0e2d0408a801307ae1b1402d80f11a660bf414887010016007600c82c8801705041eb815d049230bc43080431d9e173c4bc82cd0ef6007445280c10076002c01140138032050400080070012000c3548507022a05745a085011e92260c4bc82c912ea1bf41df82490bc6004c01a804d008e007401180cb0185008e02f86d30daa329c370821500ea298a009c141000204541648b4112f20efc4ba8e5b0e82045c17e80ef01e621241488eed0ef6040c730808304e5000e00180091776001c60182290c3a00040028f490052057401182eb164604bc5b0835902ce37245378013168a00dc36986d5031e03ac38186e11b3100a60a081cb11962d82011cbbb17f60a1c0ae80231b9229bc00980370da61b5465386e11dea084403a8b9b03a63402011c17300462d8428381391801008e0238b411e3e1d0440c40139b9229bc01b805e8013000c000800500120bb41748b2300262fec097850716c2045425a817302ce057435a8dc914de2d140638beb00822e6c8078645197d00260a08007000200141728009004620841bb8eed18a2027c1ed82b70bc21f9c61782c880470014000800700120bb4172828f07ba0f5c2808507076e17fc6288d33029e05040008507022a038470e86b51dd6037403e8f2101fe00e400ecb13025e2d3a004c28f1d96087c4108f130a0e0f72003c00300020014353862f0c4e001c00482ed002605044bc828f1d96087c41080311e260f5402983be802730040988b228013050400286270c5a18bc3538bbb17be396c4bc800900de04c40298b1b16823c4c07682e7003a00ca004cbdf10420f541bd8b0b0e0204e45ac4007800600040038223028218b43178013014200143538009020601fc5cd89750051004e0a082c904062e6a004c141000a189c31686a700a6005401e84bb04d6236c7f683350f8e008c0338da708a20efc133895b1d56043a003c6270c5a18bc306800300aa001c0048e81028206d43d94009924a248c796872c800f00ec0ea80070e261b2465386d500be0254108400783aa)) (q (ReplayFast.packedGroup 6 0x13d407f40078012001c009400d8012020a003c00900c6001400c800f01aa0024000800b0006001c0528009001e13d4010400795ae089456440058022001c002800d0029001600380110002003c04f80090016000c4cd801b007205ec0028109002500560048013863e004a002c00505d61af41738014800f0014000800f0022027c0058003002e001c0db802313360bac173801b0d7a00e40bd8109002b012400f8125138220b4103400780120064003806e801b001400a80010016000c4cd82eb00361af401c820f003e138c006804307a9007e00282eb0d7a08ec00186a91f96173437d4015800a000400580030112266c10782eb0476006c79586bd02f6024c34e84df0df5001e0028001001e00440018019002a266c175801b1e56001c23f8c2f00bd0056002800f002e004400480010016000c354801f13360b9c00d83770072009422d8015004600d41078c2f1a6100561938015185e2532012c02b16e100567d48aa9074a00540be401f800a0004001899b07aa0bac1738da10d761d9435e401b800a242400482eb1f2603d470a86bc8023002403f400d89be2c2a004c00b00061aa400c82d3068e02d479586bb0d3a397c77f8e18800300040018aa9020631fc5a081151e26002c00c85bd100202d47b38f1f11ae0024617826d02da09cc06181930082009404580d107aa035c0ca40098016000c5548c7f00023c4c5a085bd016a019a000c00b00061aa4007805300021a84246882101a604ec00686b9026a320408783d48003000c00a86b500a60024007800318fe02e41a6801100f60434043814902020054354895f000212e400c801b02e203dc2418649004a007c02a8027063e005c22d891a804f03ec22d892c804b003c00c80d5019a398200fc00b000609b411a86ea8037000c00a807909710026001801500220434029800b00da002425d85808013001400180151cee1aa425c80f70022014c03d8101001e006417182eb06ee05c44af8045000236d404c84a300360024428801d88b601da00dc31f00e2116c4ab89d88013002401a4011800a0414328800f00060054029800b0d5200440888cf3009e011c3e9869d0d42034c05a813b0b02003446b86b9026a0f546dd826d00490046082865100061aa400d8d330022172c64085bc801b05440cb400b800a000c35482e90d7617dc14e80d0800f037c06d817a8007140400286a7001e019400680070a0e009c019801f05120e440018a8d05d2016401680290c423f6c0ab80a71cfe002a001c00f0032007406180bd0c42000a00fc0050d4e01940068007004e00cc0188507079a0064017801f16822084430802d010a00745464033800a003c00c80d513462a341748028803f00143538065001a001c2838027006200bc03d8019003e00a405e8909151a3ea4172837701560e92017c00f005e045401b4031800a0bac11d8028804f0014006800f0a0e001c03286a70032009c01880d50326033401d802d0da2024401e8115006603640b28325019100f6002803103260064066800f01aa00743538065001a001c2838027185e038442086c5030500ee00c80bd001e035400e869d10421bec0348037803200cc05b88e10c2a133a019c03d156208bc5504031800a1a9c032800d000e141c0078027079a006454682e905ca00b479586bb0d7a0ddc410829d023604840968031014202fc01d802f01c61fc402583a4806300140328007001a1a9c546800f0a0e00b4410803b0015009e002800f05120e7c0138a8d05d2016401686bd0c42208408d81211e12002a013c00f0032007406a80e7006618843228fa301f200b406580c511ae1b44035804d00c21934075401f800a003c00c82e905d62a3406a8072800f00140068007095212cc0468097100602b403682e30051001e002801f001a014435383cd0786010c34e8375004e001c3238f07040e053c0ac816b04d600c2013c005003e00341e18043004e20841ba86a700ba03e40ab8057006e00e6007801901aa064c066817a806f0014006800f0786010c00f80390d4e0dd402e802701f2026401b882100ca016c4d1802905d22014031c10b0149016e002800d0786010c00f80390d4e0dd402e80270d3a14447bd8821079a006426780e9120e19c40374057807201fa013c005001a2084353800f0032009c05180ad0c3a039c031809f0252336c2674043800a0144624802d040e02a42e783910d461da417180af01a100e603d8112806f007c006837500ba208434e8481079a0e142768037093e1df43cc80050d4e13b40078019017601bc03b851108b616247bd8ed0806f1f8c01c401f800a003403286a7001e006400e801f023a2ffc64784a9029e026c005400d800a1a9c283800f00ca003400c801d001601ec033400b805e045400580cf119e134a006c037018a0d1c60e83451d821aec014811b001900de01b807e807b003c00c80d9010222bc02d4037800a092403e800f0a0e0194353801902ba30bc1eb803d012a2a3405e8193006603340608091006e01d406a805712d6060c37186df0da21ad40bf810116821b5c656873d0e961a3c02180ef000220f40a485e3013a02c40598e95171a1fa45c540b3825e2c32058c1771d2a02c40c5828306060cda058c2d117a50276002807d0002057400c80650d4e0f5c04a8a8d006603040c980cd0122) (ReplayFast.packedGroup 2 0x318fe004400480010006003c00280e5007e268c393848f000a023c06f8019001e0354004800b0006001c00b800d0026005427a80a4802b003c00b801912ca00740374013802200140068019001e035400580030d5230bc00988ef0c5a080a009c007001e005c00186a90032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26997 : (runProg 6 (evenMask 217) (s26997,get4 s26997 0) p26997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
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
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h64 h68 h76 h84 h90 h91 h100 h117 h124 h127 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26997 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4128 u84 84) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5633,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1937,Z7723,Z1937,Z1937⟩,Z2658⟩,⟨⟨Z290,Z4411,Z290,Z290⟩,⟨(R u7 Z1141 7),Z7038,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2083,Z2914⟩,⟨⟨Z440,(R Z5038 u117 117),Z440,Z440⟩,⟨Z1447,Z7195,Z1447,Z1447⟩,(R u124 (R u100 Z2276 100) 124),Z3430⟩,⟨⟨(R Z703 u94 94),(R (R Z5336 u90 90) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1704 65),Z7497,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2475 u46 46) u64 64),Z3713⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4179 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,Z6890,Z971,Z971⟩,Z1971,(R u100 Z2695 100)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4579,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1182,Z7068,Z1182,Z1182⟩,(R (R Z2159 u46 46) u58 58),(R u121 Z2963 121)⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R (R Z5081 u84 84) u90 90),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z7234,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2330,Z3506⟩,⟨⟨(R u71 Z740 71),(R Z5376 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1756,(R Z7526 u28 28),Z1756,Z1756⟩,(R Z2504 u128 128),Z3775⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4260 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1072 u117 117),Z6911,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u7 Z1997 7),(R u126 Z2813 126)⟩,⟨⟨Z334,Z4699,Z334,Z334⟩,⟨Z1223,Z7096,Z1223,Z1223⟩,(R Z2188 u122 122),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z621,(R Z5121 u84 84),Z621,Z621⟩,⟨(R u127 Z1589 127),Z7337,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u126 Z2390 126),Z3609⟩,⟨⟨Z798,(R (R Z5404 u90 90) u117 117),Z798,Z798⟩,⟨(R u100 Z1845 100),(R Z7588 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2576,Z3821⟩⟩,⟨⟨⟨Z194,(R Z4295 u90 90),Z194,Z194⟩,⟨Z1109,(R Z6961 u28 28),Z1109,Z1109⟩,(R Z2055 u36 36),(R u127 Z2860 127)⟩,⟨⟨(R u71 Z370 71),(R Z4946 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z7146,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2230,Z3373⟩,⟨⟨Z654,Z5237,Z654,Z654⟩,⟨(R (R Z1654 u94 94) u128 128),Z7439,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u127 Z2433 127),Z3661⟩,⟨⟨(R u65 Z847 65),(R Z5562 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z7625,Z1879,Z1879⟩,(R Z2612 u122 122),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4147 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u90 90),Z5796,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1952,(R Z7747 u28 28),Z1952,Z1952⟩,(R Z2664 u123 123)⟩,⟨⟨Z295,Z4447,Z295,Z295⟩,⟨(R u7 Z1148 7),Z7042,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2112 121),Z2923⟩,⟨⟨(R u12 Z455 12),(R Z5060 u84 84),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R Z1473 u61 61),Z7200,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u124 (R u100 Z2285 100) 124),Z3446⟩,⟨⟨(R u7 Z710 7),(R Z5343 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1734 u36 36),Z7501,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R Z2480 u46 46) u64 64),Z3739⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4200,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z6894,(R u4 Z980 4),(R u4 Z980 4)⟩,Z1975,(R u124 Z2703 124)⟩,⟨⟨(R u71 Z321 71),Z4627,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1195,(R Z7072 u28 28),Z1195,Z1195⟩,Z2164,(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R Z541 u76 76),(R (R Z5085 u84 84) u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z7266,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2339,Z3524⟩,⟨⟨(R u71 Z748 71),(R Z5383 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1779,Z7557,Z1779,Z1779⟩,(R u57 Z2509 57),Z3783⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4271 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z6926,Z1076,Z1076⟩,(R u71 Z2013 71),(R Z2821 u117 117)⟩,⟨⟨(R u7 Z338 7),(R Z4908 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1230 u84 84),Z7103,(R Z1230 u84 84),(R Z1230 u84 84)⟩,Z2198,Z3321⟩,⟨⟨Z629,(R (R Z5179 u84 84) u117 117),Z629,Z629⟩,⟨(R u127 Z1594 127),Z7388,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2396,Z3619⟩,⟨⟨(R Z806 u76 76),Z5511,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1850 100),(R Z7592 u28 28),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R (R Z2586 u54 54) u58 58),Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4303 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,Z6976,Z1118,Z1118⟩,(R u100 Z2062 100),Z2878⟩,⟨⟨(R u1 Z392 1),(R Z4975 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1372 91),Z7159,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R Z2239 u123 123),Z3380⟩,⟨⟨Z680,Z5270,Z680,Z680⟩,⟨(R u1 Z1663 1),(R Z7448 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u127 Z2439 127),Z3671⟩,⟨⟨(R u65 Z854 65),Z5574,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,Z7637,Z1899,Z1899⟩,Z2623,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4162 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z938 u3 3) u27 27),Z5840,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1957,(R Z7761 u28 28),Z1957,Z1957⟩,Z2670⟩,⟨⟨(R u7 Z302 7),Z4530,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),Z7048,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2121 121),(R Z2929 u128 128)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5065 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1490,Z7204,Z1490,Z1490⟩,(R (R Z2318 u46 46) u61 61),Z3472⟩,⟨⟨(R u7 Z719 7),(R Z5347 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1741 100),Z7510,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2485,Z3753⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4223,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z989 4),Z6898,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u7 Z1984 7),Z2735⟩,⟨⟨(R u71 Z326 71),Z4650,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1205,Z7080,Z1205,Z1205⟩,Z2171,(R (R u124 (R Z3123 u122 122) 124) u128 128)⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R Z5109 u84 84),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1553,Z7283,Z1553,Z1553⟩,(R Z2346 u125 125),Z3546⟩,⟨⟨(R u12 Z770 12),(R Z5391 u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1790 u3 3) u36 36),Z7566,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,(R u57 Z2522 57),Z3800⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4278 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,Z6940,Z1082,Z1082⟩,(R u71 Z2021 71),Z2838⟩,⟨⟨(R u7 Z342 7),Z4924,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,Z7114,Z1235,Z1235⟩,Z2207,Z3335⟩,⟨⟨Z637,(R Z5198 u90 90),Z637,Z637⟩,⟨Z1606,Z7407,Z1606,Z1606⟩,Z2412,Z3635⟩,⟨⟨(R Z810 u76 76),Z5515,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1858 100),(R Z7596 u28 28),(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2598,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4380,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u94 94),Z6988,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2070,Z2897⟩,⟨⟨(R u65 Z421 65),Z4985,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1381 91),Z7165,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u12 Z2246 12),Z3386⟩,⟨⟨Z687,Z5286,Z687,Z687⟩,⟨(R u65 Z1689 65),Z7479,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u127 Z2444 127),Z3690⟩,⟨⟨Z877,Z5612,Z877,Z877⟩,⟨(R Z1920 u117 117),Z7674,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2642,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4170 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z943 u3 3) u27 27),Z6886,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1965,Z7826,Z1965,Z1965⟩,(R (R Z2690 u36 36) u60 60)⟩,⟨⟨(R u7 Z309 7),Z4543,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),Z7059,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2128 121),(R u57 Z2947 57)⟩,⟨⟨(R Z491 u90 90),(R (R Z5075 u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7217 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2322,Z3500⟩,⟨⟨(R u7 Z725 7),(R Z5366 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1751 100),Z7516,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2495,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4239 u117 117),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1049,Z6903,Z1049,Z1049⟩,(R u7 Z1992 7),(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u71 Z330 71),Z4675,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,Z7090,Z1210,Z1210⟩,(R Z2183 u122 122),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R Z5117 u84 84),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨(R u91 Z1580 91),Z7294,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u126 Z2382 126),Z3564⟩,⟨⟨Z782,(R Z5397 u90 90),Z782,Z782⟩,⟨(R u100 Z1796 100),(R Z7578 u28 28),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u121 Z2547 121),Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4286 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,Z6948,Z1103,Z1103⟩,Z2030,(R Z2850 u63 63)⟩,⟨⟨(R u71 Z363 71),(R Z4939 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),Z7126,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2222,Z3355⟩,⟨⟨Z649,(R Z5205 u90 90),Z649,Z649⟩,⟨Z1638,Z7418,Z1638,Z1638⟩,(R Z2427 u63 63),Z3645⟩,⟨⟨(R u1 Z823 1),Z5536,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 (R Z1868 u68 68) 100),Z7618,(R u100 (R Z1868 u68 68) 100),(R u100 (R Z1868 u68 68) 100)⟩,(R Z2607 u122 122),Z3854⟩⟩,⟨⟨⟨Z270,Z4399,Z270,Z270⟩,⟨(R u7 Z1132 7),Z7023,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u100 Z2074 100),Z2907⟩,⟨⟨(R u65 Z428 65),Z5015,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u91 Z1391 91) u123 123),Z7189,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R u100 Z2270 100),Z3424⟩,⟨⟨Z696,(R Z5330 u90 90),Z696,Z696⟩,⟨(R u65 Z1698 65),Z7483,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2459,Z3696⟩,⟨⟨Z887,Z5626,Z887,Z887⟩,⟨Z1924,(R Z7696 u28 28),Z1924,Z1924⟩,Z2649,(R Z4123 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4138 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5634 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7725,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R Z2660 u123 123)⟩,⟨⟨Z292,Z4432,Z292,Z292⟩,⟨(R u7 Z1143 7),Z7039,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2086 57),Z2916⟩,⟨⟨(R u12 Z444 12),Z5039,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u30 Z1449 30),Z7197,(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R u100 Z2279 100),Z3441⟩,⟨⟨(R Z704 u94 94),(R Z5337 u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1706,Z7498,Z1706,Z1706⟩,(R (R Z2477 u46 46) u64 64),Z3733⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4191 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R Z6891 u28 28),(R u4 Z973 4),(R u4 Z973 4)⟩,Z1972,(R u124 Z2697 124)⟩,⟨⟨(R u71 Z318 71),Z4594,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1183,Z7069,Z1183,Z1183⟩,(R Z2160 u58 58),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u91 Z531 91),(R (R Z5082 u84 84) u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z7243,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2332,Z3517⟩,⟨⟨(R u71 Z742 71),(R (R Z5378 u90 90) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,Z7541,Z1758,Z1758⟩,(R Z2505 u128 128),Z3776⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4262 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1073 u117 117),Z6912,(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R u71 Z2007 71),(R u126 Z2815 126)⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4711 u117 117),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1224,(R Z7097 u28 28),Z1224,Z1224⟩,Z2189,Z3317⟩,⟨⟨Z623,(R Z5122 u84 84),Z623,Z623⟩,⟨(R u91 Z1590 91),Z7338,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u126 Z2391 126),Z3610⟩,⟨⟨Z799,(R (R Z5408 u90 90) u117 117),Z799,Z799⟩,⟨(R u100 Z1846 100),(R Z7589 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R Z2581 u54 54) u58 58),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4298 u90 90) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,Z6966,Z1112,Z1112⟩,(R u100 Z2057 100),(R u127 Z2868 127)⟩,⟨⟨(R Z386 u68 68),(R (R Z4948 u90 90) u117 117),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 Z1368 91),Z7147,(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2233,Z3375⟩,⟨⟨Z657,Z5240,Z657,Z657⟩,⟨(R (R Z1655 u94 94) u128 128),Z7440,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u127 Z2435 127),Z3663⟩,⟨⟨(R u65 Z849 65),Z5566,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,Z7626,Z1893,Z1893⟩,Z2613,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4150 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5799,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1954,(R Z7749 u28 28),Z1954,Z1954⟩,(R Z2665 u123 123)⟩,⟨⟨Z296,Z4451,Z296,Z296⟩,⟨(R u7 Z1149 7),(R Z7043 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2115 121),(R Z2925 u128 128)⟩,⟨⟨(R u12 Z456 12),(R Z5062 u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1484,Z7201,Z1484,Z1484⟩,Z2295,Z3447⟩,⟨⟨(R u7 Z713 7),(R Z5344 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1735 u36 36),Z7504,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2481,Z3741⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4203,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),Z6895,(R u4 Z982 4),(R u4 Z982 4)⟩,Z1976,(R u100 Z2704 100)⟩,⟨⟨(R u71 Z322 71),Z4631,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,Z7073,Z1197,Z1197⟩,Z2166,(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u12 Z547 12),(R Z5102 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z7267,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R Z2342 u125 125),Z3525⟩,⟨⟨(R u71 Z749 71),(R Z5385 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1787 u3 3) u36 36),Z7559,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,(R u57 Z2512 57),Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4274 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z6927,Z1077,Z1077⟩,(R u71 Z2016 71),Z2825⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4914 u84 84),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R Z1231 u84 84),Z7105,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2200,Z3322⟩,⟨⟨Z631,(R Z5180 u84 84),Z631,Z631⟩,⟨(R u127 Z1595 127),Z7398,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2401,Z3620⟩,⟨⟨(R Z807 u76 76),Z5512,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1852 100),(R Z7593 u28 28),(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2589,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4370,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,Z6980,Z1121,Z1121⟩,(R u100 Z2067 100),Z2884⟩,⟨⟨(R u1 Z398 1),Z4981,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1373 91),Z7161,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R Z2241 u123 123),Z3382⟩,⟨⟨Z682,Z5271,Z682,Z682⟩,⟨(R u1 Z1666 1),Z7459,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2440,Z3675⟩,⟨⟨(R u65 Z856 65),Z5600,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,Z7638,Z1902,Z1902⟩,Z2632,(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4163 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u3 3),Z5844,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1959,(R Z7762 u28 28),Z1959,Z1959⟩,Z2673⟩,⟨⟨(R u7 Z304 7),Z4531,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),Z7049,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2123 121),(R Z2930 u128 128)⟩,⟨⟨(R Z488 u76 76),(R Z5067 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7210,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2319 u46 46) u61 61),Z3488⟩,⟨⟨(R u7 Z720 7),(R (R Z5348 u90 90) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R Z7512 u28 28),Z1746,Z1746⟩,Z2487,Z3754⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4227,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z6899,Z1023,Z1023⟩,(R u7 Z1986 7),Z2738⟩,⟨⟨(R u71 Z327 71),Z4651,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1206,Z7082,Z1206,Z1206⟩,Z2173,(R u126 Z3207 126)⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R Z5110 u84 84),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨(R Z1574 u27 27),Z7285,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R Z2347 u125 125),Z3547⟩,⟨⟨(R u12 Z771 12),(R Z5392 u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1791 u3 3),(R Z7568 u28 28),(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u121 Z2535 121),Z3801⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4279 u90 90),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u30 Z1087 30),Z6941,(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R u71 Z2022 71),(R Z2847 u63 63)⟩,⟨⟨(R u7 Z343 7),Z4927,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z7116,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2217,Z3351⟩,⟨⟨Z644,(R Z5200 u90 90),Z644,Z644⟩,⟨Z1614,Z7409,Z1614,Z1614⟩,Z2423,Z3641⟩,⟨⟨Z811,Z5516,Z811,Z811⟩,⟨(R u100 Z1861 100),Z7603,(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2599,Z3831⟩⟩,⟨⟨⟨Z247,Z4382,Z247,Z247⟩,⟨(R Z1127 u94 94),Z6990,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2071,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4986,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1384 91),Z7166,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u12 Z2249 12),Z3388⟩,⟨⟨Z689,Z5300,Z689,Z689⟩,⟨(R u65 Z1692 65),Z7480,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u127 Z2446 127),Z3691⟩,⟨⟨Z879,Z5617,Z879,Z879⟩,⟨(R Z1921 u117 117),Z7675,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z2643,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4172 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z954 91),Z6887,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1966,Z7848,Z1966,Z1966⟩,(R (R Z2692 u36 36) u60 60)⟩,⟨⟨(R u7 Z314 7),Z4554,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),Z7061,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2131,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5077 u84 84) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1499 u125 125),Z7222,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2323,Z3501⟩,⟨⟨(R u71 Z733 71),(R (R Z5369 u90 90) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1752 100),Z7517,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2498,Z3761⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4243,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1051,Z6905,Z1051,Z1051⟩,(R u7 Z1993 7),(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u71 Z331 71),Z4682,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1212,Z7091,Z1212,Z1212⟩,(R Z2185 u122 122),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z599,(R Z5118 u84 84),Z599,Z599⟩,⟨(R u127 Z1583 127),Z7302,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u126 Z2384 126),Z3596⟩,⟨⟨Z787,(R Z5398 u90 90),Z787,Z787⟩,⟨(R u100 Z1797 100),Z7583,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u121 Z2548 121),Z3808⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),(R Z4287 u90 90),(R u12 (R u4 Z155 4) 12),(R u12 (R u4 Z155 4) 12)⟩,⟨Z1105,Z6953,Z1105,Z1105⟩,Z2044,(R Z2851 u63 63)⟩,⟨⟨(R u71 Z364 71),(R Z4942 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),(R Z7132 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2224,Z3357⟩,⟨⟨Z651,Z5222,Z651,Z651⟩,⟨Z1640,Z7419,Z1640,Z1640⟩,Z2428,Z3647⟩,⟨⟨(R u65 Z840 65),Z5544,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 (R Z1869 u68 68) 100),Z7619,(R u100 (R Z1869 u68 68) 100),(R u100 (R Z1869 u68 68) 100)⟩,(R Z2608 u122 122),Z3861⟩⟩,⟨⟨⟨Z287,Z4403,Z287,Z287⟩,⟨(R u7 Z1135 7),Z7027,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u100 Z2075 100),Z2908⟩,⟨⟨(R u65 Z430 65),Z5018,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u91 Z1392 91) u123 123),Z7191,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,(R u124 Z2271 124),Z3425⟩,⟨⟨(R Z699 u94 94),(R Z5332 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1700 65),Z7490,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2461,Z3707⟩,⟨⟨Z888,(R Z5628 u117 117),Z888,Z888⟩,⟨Z1925,Z7700,Z1925,Z1925⟩,Z2651,(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4140 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),Z5635,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7736 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R Z2661 u123 123)⟩,⟨⟨Z293,Z4440,Z293,Z293⟩,⟨(R u7 Z1145 7),Z7040,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2089 57),Z2917⟩,⟨⟨(R u12 Z452 12),(R (R Z5057 u84 84) u90 90),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1458,Z7198,Z1458,Z1458⟩,(R u124 Z2280 124),Z3443⟩,⟨⟨Z705,(R Z5341 u90 90),Z705,Z705⟩,⟨Z1712,Z7499,Z1712,Z1712⟩,(R (R Z2478 u46 46) u64 64),Z3735⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4192 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),Z6892,(R u4 Z976 4),(R u4 Z976 4)⟩,Z1973,(R u100 Z2698 100)⟩,⟨⟨(R u71 Z319 71),Z4598,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1189,Z7070,Z1189,Z1189⟩,(R (R Z2161 u46 46) u58 58),(R u57 Z3032 57)⟩,⟨⟨(R u91 Z535 91),(R (R Z5083 u84 84) u90 90),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z7244,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2334,Z3519⟩,⟨⟨(R u71 Z745 71),(R Z5379 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,Z7547,Z1763,Z1763⟩,(R Z2506 u128 128),Z3778⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4263 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u117 117),Z6919,(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u71 Z2010 71),(R u126 Z2816 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z4905 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1228,Z7098,Z1228,Z1228⟩,Z2194,Z3318⟩,⟨⟨Z625,(R (R Z5123 u84 84) u117 117),Z625,Z625⟩,⟨(R u91 Z1591 91),Z7348,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u126 Z2393 126),Z3611⟩,⟨⟨Z800,(R (R Z5412 u90 90) u117 117),Z800,Z800⟩,⟨(R u100 Z1847 100),(R Z7590 u28 28),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R (R Z2582 u54 54) u58 58),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4299 u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,Z6967,Z1114,Z1114⟩,Z2058,(R u127 Z2869 127)⟩,⟨⟨Z387,(R Z4949 u90 90),Z387,Z387⟩,⟨(R u91 Z1369 91),Z7153,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R Z2236 u123 123),Z3376⟩,⟨⟨Z663,Z5241,Z663,Z663⟩,⟨(R (R Z1656 u94 94) u128 128),Z7442,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u127 Z2437 127),Z3666⟩,⟨⟨(R u65 Z851 65),Z5567,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,Z7630,Z1894,Z1894⟩,Z2619,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4154 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z5804,Z917,Z917⟩,⟨Z1955,(R Z7753 u28 28),Z1955,Z1955⟩,Z2666⟩,⟨⟨Z297,(R Z4455 u117 117),Z297,Z297⟩,⟨(R u71 Z1158 71),Z7044,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2117 121),(R Z2926 u128 128)⟩,⟨⟨Z473,(R Z5063 u84 84),Z473,Z473⟩,⟨Z1485,Z7202,Z1485,Z1485⟩,Z2310,Z3449⟩,⟨⟨(R u7 Z714 7),(R Z5345 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1739 100),Z7506,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2482,Z3750⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,Z6896,Z983,Z983⟩,Z1977,(R u124 (R u100 Z2706 100) 124)⟩,⟨⟨(R u71 Z324 71),(R Z4635 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1200,Z7077,Z1200,Z1200⟩,Z2167,(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z5104 u84 84),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z7278,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R Z2344 u125 125),Z3534⟩,⟨⟨(R u71 Z751 71),(R (R Z5386 u90 90) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1788 u3 3) u36 36),Z7560,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,(R u57 Z2518 57),Z3786⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4275 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1078 30),Z6929,(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R u71 Z2018 71),Z2826⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4916 u84 84),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1233 u84 84),Z7107,(R Z1233 u84 84),(R Z1233 u84 84)⟩,Z2204,Z3326⟩,⟨⟨Z632,(R Z5194 u90 90),Z632,Z632⟩,⟨(R u127 (R u91 Z1597 91) 127),Z7400,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,Z2402,Z3632⟩,⟨⟨Z808,Z5513,Z808,Z808⟩,⟨(R u100 Z1855 100),(R Z7594 u28 28),(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2590,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4371,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1123 u94 94),Z6986,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u100 Z2068 100),Z2885⟩,⟨⟨(R u65 Z415 65),Z4982,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1375 91),Z7163,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2242,Z3384⟩,⟨⟨Z683,Z5272,Z683,Z683⟩,⟨(R u1 Z1672 1),Z7470,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u127 Z2441 127),Z3677⟩,⟨⟨Z864,Z5609,Z864,Z864⟩,⟨Z1908,Z7641,Z1908,Z1908⟩,Z2635,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4166 u84 84),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z941 u3 3) u27 27),Z6884,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨Z1960,Z7808,Z1960,Z1960⟩,Z2679⟩,⟨⟨(R u7 Z305 7),Z4535,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),Z7051,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2125 121),(R u57 Z2945 57)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5069 u84 84) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7211,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2320 u46 46) u61 61),Z3489⟩,⟨⟨(R u7 Z722 7),(R Z5349 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1749 100),Z7513,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2489,Z3756⟩⟩,⟨⟨⟨Z35,Z4231,Z35,Z35⟩,⟨Z1044,Z6900,Z1044,Z1044⟩,(R u7 Z1987 7),(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u71 Z328 71),Z4655,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1207,Z7083,Z1207,Z1207⟩,Z2175,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u12 Z559 12),(R Z5112 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1578 u27 27) u63 63),Z7286,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,(R u126 Z2377 126),Z3548⟩,⟨⟨Z773,(R (R Z5393 u90 90) u117 117),Z773,Z773⟩,⟨(R u100 Z1792 100),Z7576,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u121 Z2541 121),Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z6946,Z1088,Z1088⟩,(R u71 Z2023 71),Z2848⟩,⟨⟨(R u7 Z344 7),Z4930,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z7123,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2219,Z3352⟩,⟨⟨Z646,(R Z5201 u90 90),Z646,Z646⟩,⟨(R (R Z1631 u28 28) u64 64),Z7412,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R Z2425 u63 63),Z3642⟩,⟨⟨(R u1 Z814 1),(R Z5517 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 (R Z1866 u68 68) 100),Z7607,(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,Z2602,Z3833⟩⟩,⟨⟨⟨Z268,Z4394,Z268,Z268⟩,⟨(R Z1128 u94 94),(R Z6996 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2072,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4987 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u91 Z1389 91) u123 123),Z7172,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R u12 Z2255 12),Z3390⟩,⟨⟨Z691,(R Z5327 u90 90),Z691,Z691⟩,⟨(R u65 Z1694 65),Z7481,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2449,Z3692⟩,⟨⟨Z882,Z5620,Z882,Z882⟩,⟨(R Z1922 u117 117),(R Z7692 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z2645,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4176 u84 84) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z958 91),Z6888,(R u91 Z958 91),(R u91 Z958 91)⟩,Z1968,Z2693⟩,⟨⟨(R u7 Z315 7),Z4566,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z7062,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2136,(R u121 Z2961 121)⟩,⟨⟨Z493,(R (R Z5079 u84 84) u90 90),Z493,Z493⟩,⟨(R u62 (R u30 Z1504 30) 62),Z7223,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2325,Z3503⟩,⟨⟨(R u71 Z736 71),(R Z5374 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1753 100),Z7518,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2501 u128 128),Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4258 u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1054,Z6906,Z1054,Z1054⟩,(R u7 Z1995 7),(R u126 Z2809 126)⟩,⟨⟨(R u71 Z332 71),Z4683,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1217,Z7093,Z1217,Z1217⟩,(R Z2186 u122 122),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z615,(R Z5119 u84 84),Z615,Z615⟩,⟨(R u127 (R u91 Z1586 91) 127),Z7309,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,(R u126 Z2386 126),Z3606⟩,⟨⟨Z788,(R (R Z5399 u90 90) u117 117),Z788,Z788⟩,⟨(R u100 Z1799 100),Z7584,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2556 u117 117),Z3809⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),(R Z4288 u90 90),(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨Z1106,Z6954,Z1106,Z1106⟩,(R Z2052 u36 36),(R u127 Z2856 127)⟩,⟨⟨(R u71 Z368 71),(R Z4944 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u30 Z1293 30),Z7140,(R u30 Z1293 30),(R u30 Z1293 30)⟩,Z2226,Z3359⟩,⟨⟨Z652,Z5225,Z652,Z652⟩,⟨Z1649,Z7421,Z1649,Z1649⟩,Z2429,Z3649⟩,⟨⟨(R u65 Z843 65),Z5551,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 (R Z1870 u68 68) 100),Z7621,(R u100 (R Z1870 u68 68) 100),(R u100 (R Z1870 u68 68) 100)⟩,(R Z2610 u122 122),Z3866⟩⟩,⟨⟨⟨Z288,(R Z4407 u117 117),Z288,Z288⟩,⟨(R u7 Z1137 7),Z7033,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2076,Z2910⟩,⟨⟨(R u65 Z431 65),Z5036,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z7192 u28 28),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,(R u100 Z2273 100),Z3427⟩,⟨⟨(R Z701 u94 94),(R Z5333 u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1701 65),(R Z7491 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2463,Z3708⟩,⟨⟨Z897,Z5629,Z897,Z897⟩,⟨Z1928,Z7718,Z1928,Z1928⟩,Z2652,(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4146 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5640,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1951,(R Z7743 u28 28),Z1951,Z1951⟩,(R Z2663 u123 123)⟩,⟨⟨Z294,Z4443,Z294,Z294⟩,⟨(R u7 Z1146 7),Z7041,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2095 57),Z2920⟩,⟨⟨(R u12 Z453 12),(R Z5059 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1461,Z7199,Z1461,Z1461⟩,(R u124 (R u100 Z2282 100) 124),Z3445⟩,⟨⟨(R u7 Z707 7),(R Z5342 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,Z7500,Z1729,Z1729⟩,(R Z2479 u64 64),Z3738⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4199,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z977,Z6893,Z977,Z977⟩,Z1974,(R u124 (R u100 Z2700 100) 124)⟩,⟨⟨(R u71 Z320 71),Z4603,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,Z7071,Z1193,Z1193⟩,(R (R Z2162 u46 46) u58 58),(R u124 Z3117 124)⟩,⟨⟨(R u91 Z538 91),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z7252 u28 28),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2336,Z3522⟩,⟨⟨(R u71 Z746 71),(R Z5382 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,Z7552,Z1765,Z1765⟩,Z2507,Z3782⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4264 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u117 117),Z6925,(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u71 Z2012 71),(R u126 Z2818 126)⟩,⟨⟨(R u7 Z337 7),(R Z4907 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),Z7102,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2196,Z3319⟩,⟨⟨Z628,(R Z5124 u84 84),Z628,Z628⟩,⟨(R u127 (R u91 Z1592 91) 127),(R Z7357 u28 28),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,(R u126 Z2394 126),Z3613⟩,⟨⟨(R Z805 u76 76),Z5510,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 Z1849 100),(R Z7591 u28 28),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R (R Z2585 u54 54) u58 58),Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4300 u90 90) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1115,Z6969,Z1115,Z1115⟩,(R u100 Z2061 100),(R Z2874 u117 117)⟩,⟨⟨(R u1 Z389 1),Z4966,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1370 91),Z7158,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R Z2238 u123 123),Z3378⟩,⟨⟨Z679,(R Z5243 u117 117),Z679,Z679⟩,⟨Z1659,Z7443,Z1659,Z1659⟩,Z2438,Z3670⟩,⟨⟨(R u65 Z853 65),Z5569,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z7632,Z1897,Z1897⟩,Z2620,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4159 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,Z5838,Z921,Z921⟩,⟨Z1956,(R Z7759 u28 28),Z1956,Z1956⟩,Z2667⟩,⟨⟨Z298,Z4459,Z298,Z298⟩,⟨(R u71 Z1161 71),Z7047,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2119 121),(R Z2928 u128 128)⟩,⟨⟨Z484,(R Z5064 u84 84),Z484,Z484⟩,⟨Z1487,Z7203,Z1487,Z1487⟩,(R (R Z2316 u46 46) u61 61),Z3469⟩,⟨⟨(R u7 Z716 7),(R Z5346 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1740 100),Z7507,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2484,Z3752⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4215,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),Z6897,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u7 Z1981 7),(R u124 (R u100 Z2709 100) 124)⟩,⟨⟨(R u71 Z325 71),Z4639,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1203,Z7078,Z1203,Z1203⟩,Z2169,(R u124 (R (R Z3121 u122 122) u123 123) 124)⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z5108 u84 84),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z7279,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R Z2345 u125 125),Z3545⟩,⟨⟨Z758,(R Z5390 u90 90),Z758,Z758⟩,⟨(R (R Z1789 u3 3) u36 36),Z7564,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,(R u57 Z2521 57),Z3799⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4276 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z6931,Z1079,Z1079⟩,(R u71 Z2019 71),Z2832⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4921 u90 90),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R Z1234 u84 84),Z7113,(R Z1234 u84 84),(R Z1234 u84 84)⟩,Z2206,Z3328⟩,⟨⟨Z635,(R Z5195 u90 90),Z635,Z635⟩,⟨(R u127 (R u91 Z1598 91) 127),Z7406,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,Z2408,Z3633⟩,⟨⟨(R Z809 u76 76),Z5514,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1856 100),(R Z7595 u28 28),(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2596,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4372,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u94 94),Z6987,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u100 Z2069 100),Z2888⟩,⟨⟨(R u65 Z418 65),Z4983,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1379 91),Z7164,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2243,Z3385⟩,⟨⟨Z685,Z5274,Z685,Z685⟩,⟨(R u1 Z1675 1),Z7474,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u127 Z2443 127),Z3689⟩,⟨⟨Z875,Z5610,Z875,Z875⟩,⟨Z1919,Z7673,Z1919,Z1919⟩,Z2640,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4167 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z942 u3 3) u27 27),Z6885,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨Z1963,Z7825,Z1963,Z1963⟩,(R Z2689 u36 36)⟩,⟨⟨(R u7 Z306 7),(R Z4539 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),Z7055,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2126 121),(R u57 Z2946 57)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5074 u84 84) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7213,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2321 u61 61),Z3498⟩,⟨⟨(R u7 Z723 7),(R Z5365 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1750 100),Z7515,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2493,Z3757⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4235,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1046,Z6901,Z1046,Z1046⟩,(R u7 Z1990 7),(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u71 Z329 71),(R Z4659 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1208,Z7084,Z1208,Z1208⟩,Z2177,(R u127 Z3257 127)⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z5116 u84 84),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨(R (R Z1579 u27 27) u63 63),Z7287,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,(R u126 Z2380 126),Z3550⟩,⟨⟨(R u12 Z777 12),(R Z5394 u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u100 Z1794 100),Z7577,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z2542 121),Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4284 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1099 u54 54),Z6947,(R Z1099 u54 54),(R Z1099 u54 54)⟩,Z2024,(R Z2849 u63 63)⟩,⟨⟨(R u71 Z362 71),(R Z4938 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z7124,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2220,Z3353⟩,⟨⟨Z647,(R (R Z5204 u90 90) u117 117),Z647,Z647⟩,⟨Z1637,(R Z7413 u28 28),Z1637,Z1637⟩,(R Z2426 u63 63),Z3644⟩,⟨⟨(R u1 Z817 1),Z5518,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 (R Z1867 u68 68) 100),Z7613,(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,Z2605,Z3835⟩⟩,⟨⟨⟨Z269,Z4395,Z269,Z269⟩,⟨Z1129,Z7018,Z1129,Z1129⟩,(R u100 Z2073 100),(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4988,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u91 Z1390 91) u123 123),Z7188,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,Z2269,Z3422⟩,⟨⟨Z693,(R Z5329 u90 90),Z693,Z693⟩,⟨(R u65 Z1695 65),Z7482,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2454,Z3694⟩,⟨⟨Z885,Z5625,Z885,Z885⟩,⟨(R Z1923 u117 117),(R Z7695 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z2646,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4178 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),Z6889,(R Z966 u84 84),(R Z966 u84 84)⟩,Z1969,(R u124 Z2694 124)⟩,⟨⟨(R u7 Z316 7),Z4571,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),Z7063,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2157 u46 46) u58 58),(R u121 Z2962 121)⟩,⟨⟨(R u12 Z500 12),(R (R Z5080 u84 84) u90 90),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z7227,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2326,Z3505⟩,⟨⟨(R u71 Z739 71),(R Z5375 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1754 100),Z7520,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2503 u128 128),Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4259 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,Z6909,Z1070,Z1070⟩,(R u7 Z1996 7),(R u126 Z2812 126)⟩,⟨⟨(R u71 Z333 71),(R Z4695 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,Z7095,Z1222,Z1222⟩,(R Z2187 u122 122),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z620,(R Z5120 u84 84),Z620,Z620⟩,⟨(R u127 Z1588 127),(R Z7322 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u126 Z2388 126),Z3608⟩,⟨⟨Z794,(R Z5400 u90 90),Z794,Z794⟩,⟨Z1817,Z7586,Z1817,Z1817⟩,Z2560,Z3818⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u36 36),(R Z4291 u90 90),(R (R u4 (R Z164 u3 3) 4) u36 36),(R (R u4 (R Z164 u3 3) 4) u36 36)⟩,⟨Z1108,Z6957,Z1108,Z1108⟩,(R Z2053 u36 36),(R u127 Z2859 127)⟩,⟨⟨(R u71 Z369 71),(R Z4945 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u30 Z1305 30),Z7143,(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2228,Z3372⟩,⟨⟨Z653,Z5228,Z653,Z653⟩,⟨(R Z1653 u94 94),Z7428,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u127 Z2430 127),Z3651⟩,⟨⟨(R u65 Z845 65),Z5552,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z7623,Z1871,Z1871⟩,(R Z2611 u122 122),Z3868⟩⟩,⟨⟨⟨Z289,(R Z4408 u117 117),Z289,Z289⟩,⟨(R u7 Z1139 7),Z7037,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2080,Z2911⟩,⟨⟨Z436,Z5037,Z436,Z436⟩,⟨(R u124 (R u91 Z1427 91) 124),Z7193,(R u124 (R u91 Z1427 91) 124),(R u124 (R u91 Z1427 91) 124)⟩,(R u124 Z2274 124),Z3428⟩,⟨⟨(R Z702 u94 94),(R Z5334 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1703 65),Z7496,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2472,Z3712⟩,⟨⟨Z909,Z5632,Z909,Z909⟩,⟨Z1931,Z7719,Z1931,Z1931⟩,Z2655,(R (R Z4127 u84 84) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26997 ok26997)
