import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s31964 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 126450683002920) (lf 15100813457) (lf 15100813457)) (node (lf 42336231399437) (lf 1103490769752735756) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485231) (lf 7969714100451206758426) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 352267) (lf 981884780365135879) (lf 352267) (lf 352267)) (node (lf 15906250893) (lf 136347495612468) (lf 15906250893) (lf 15906250893)) (node (lf 9003002017000365523092) (lf 6124985639985762959368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161176) (lf 828759099599880230) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3422724115) (lf 1117019159478976523) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 8855491097756464660534) (lf 101717107859607) (lf 101717107859607)) (node (lf 1144037465621479630) (lf 8191237149027105013768) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162395) (lf 1071971072872398928) (lf 3162395) (lf 3162395))) (node (node (lf 120407194837147) (lf 1026906483659030556) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 1117018059967332438) (lf 15235326147) (lf 15235326147)) (node (lf 16577781959) (lf 7969885229540465754124) (lf 16577781959) (lf 16577781959)) (lf 3211601))) (node (node (node (lf 1204359) (lf 85767678558219) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 1080989262411497512) (lf 15235080355) (lf 15235080355)) (node (lf 7449731143) (lf 1103473179177041956) (lf 7449731143) (lf 7449731143)) (node (lf 132507191877809) (lf 828753601639006240) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 253969) (lf 123159530078215) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 1053967664244621364) (lf 7449468967) (lf 7449468967)) (node (lf 8120901719) (lf 7231799291609604079624) (lf 8120901719) (lf 8120901719)) (node (lf 140203773386943) (lf 7674728331454972461094) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10182836931262867980292) (lf 1053928081825529884) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 2039993) (lf 125359358771276) (lf 2039993) (lf 2039993)) (node (lf 1013431976714764496) (lf 6051198665889813790732) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260711) (lf 7674755369545411149892) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397525) (lf 1080987066341130268) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182341) (lf 9371972930014716657754) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076801099) (lf 7969714097152671875092) (lf 61030076801099) (lf 61030076801099)) (lf 3211615))) (node (node (node (lf 2483134469) (lf 116557292929064) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 123157516566580) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 132506252353743) (lf 1103503966308384816) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007219) (lf 8191237162221244547104) (lf 2007219) (lf 2007219))) (node (node (lf 1695883) (lf 126452897726550) (lf 1695883) (lf 1695883)) (node (lf 11216124826914795094032) (lf 123157516746806) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610379350171) (lf 7674566185375712411656) (lf 122610379350171) (lf 122610379350171)) (node (lf 3482023) (lf 7674737340853250474026) (lf 3482023) (lf 3482023))) (node (node (lf 100615985488019) (lf 819740899189112860) (lf 100615985488019) (lf 100615985488019)) (node (lf 11732696719070564040734) (lf 1035944469373567060) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15369789603) (lf 828747003226963980) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 8191327260602071187536) (lf 3359031) (lf 3359031))) (node (node (lf 6375612447) (lf 9372062967922403770396) (lf 6375612447) (lf 6375612447)) (node (lf 126457663250566) (lf 1144042963245973610) (lf 126457663250566) (lf 126457663250566)) (node (lf 16175177963) (lf 7674728321559367811092) (lf 16175177963) (lf 16175177963)) (lf 3391851))) (node (node (node (lf 73735) (lf 15033491508) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 139646433067060) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 1103500669920936016) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 7969786163542802956324) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436088337) (lf 131956428636171) (lf 5436088337) (lf 5436088337)) (node (lf 3557187605) (lf 1144014369366655030) (lf 3557187605) (lf 3557187605)) (node (lf 15101305045) (lf 7305703361494888349704) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 7969930285327948841008) (lf 3211535) (lf 3211535))) (node (node (lf 14564139157) (lf 1035913683047907356) (lf 14564139157) (lf 14564139157)) (node (lf 12819308705) (lf 9371981933915436531796) (lf 12819308705) (lf 12819308705)) (node (lf 130307497435301) (lf 7969741114352389636108) (lf 130307497435301) (lf 130307497435301)) (lf 3293511)) (node (node (lf 14966841503) (lf 15033008168) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 1103463281693196296) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332567638062) (lf 936849887629803542) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3391859)))) (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 139646433148968) (lf 2617548835) (lf 2617548835)) (node (lf 1495239061920104460) (lf 1103472078725873686) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9372026984762366017710) (lf 7231871359099246788634) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1400971) (lf 1080963975456096310) (lf 1400971) (lf 1400971)) (node (lf 129754184630412) (lf 1035947767908483124) (lf 129754184630412) (lf 129754184630412)) (node (lf 48934106488855) (lf 7231790284410349322248) (lf 48934106488855) (lf 48934106488855)) (node (lf 1121531563521802424) (lf 7969786164642314584102) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013707411) (lf 1144042956669141003) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 9372026953419035902006) (lf 100617327796375) (lf 100617327796375)) (node (lf 1144037465621381278) (lf 7969885227341442498568) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293467) (lf 7305793463174249873470) (lf 3293467) (lf 3293467))) (node (node (lf 14698143899) (lf 1116978477548617756) (lf 14698143899) (lf 14698143899)) (node (lf 14161633475) (lf 1117021358502264918) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 6051225691885624573972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424597))) (node (node (node (lf 1335435) (lf 1026906483658555403) (lf 1335435) (lf 1335435)) (node (lf 55528894275619) (lf 1080990361923141672) (lf 55528894275619) (lf 55528894275619)) (node (lf 14966989007) (lf 1103490771363348516) (lf 14966989007) (lf 14966989007)) (node (lf 16174948529) (lf 7305676353091263610912) (lf 16174948529) (lf 16174948529))) (node (node (lf 385031) (lf 1026937272333533268) (lf 385031) (lf 385031)) (node (lf 12819243183) (lf 1053968763756265524) (lf 12819243183) (lf 12819243183)) (node (lf 16711885013) (lf 8191029983444245594120) (lf 16711885013) (lf 16711885013)) (node (lf 140203706269886) (lf 7674737338654227218470) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14295408787) (lf 819740897712701468) (lf 14295408787) (lf 14295408787)) (node (lf 12013887643) (lf 139653010145356) (lf 12013887643) (lf 12013887643)) (node (lf 1013430876934635680) (lf 828743704692031500) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162411) (lf 8781623064364780814404) (lf 3162411) (lf 3162411))) (node (node (lf 121506572230797) (lf 8634103132980131954716) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 9371999951612480929882) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1630363545428901930) (lf 828753600833699860) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 15033491496) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 1080963973643681844) (lf 127005875298467) (lf 127005875298467)) (node (lf 131955422773392) (lf 134704671424600) (lf 131955422773392) (lf 131955422773392)) (node (lf 1859795) (lf 7969885240535582031904) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 123159932780555) (lf 1695903) (lf 1695903)) (node (lf 16174686383) (lf 954863182332723254) (lf 16174686383) (lf 16174686383)) (node (lf 122610245066955) (lf 7969732104954111623176) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 936849889374634032) (lf 3178761) (lf 3178761))) (node (node (lf 12416376981) (lf 1008906382558543900) (lf 12416376981) (lf 12416376981)) (node (lf 2089151) (lf 1008926177526235220) (lf 2089151) (lf 2089151)) (node (lf 15772442787) (lf 6051252709085342334988) (lf 15772442787) (lf 15772442787)) (lf 3244351)) (node (node (lf 4228112407) (lf 119852807651368) (lf 4228112407) (lf 4228112407)) (node (lf 4765294601) (lf 9150621013826612281444) (lf 4765294601) (lf 4765294601)) (node (lf 1974509) (lf 7969885233938512265236) (lf 1974509) (lf 1974509)) (lf 3162479))) (node (node (node (lf 1122439) (lf 126450682724363) (lf 1122439) (lf 1122439)) (node (lf 1433771) (lf 1026937269984591924) (lf 1433771) (lf 1433771)) (node (lf 48933972254741) (lf 5682227753418909384712) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 972878685588357156) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 1035953267681312868) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 1035951071812173878) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 891813890416492552) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 936856486981271620) (lf 3326223) (lf 3326223))) (node (node (lf 14564139145) (lf 1144000075715411996) (lf 14564139145) (lf 14564139145)) (node (lf 12752191664) (lf 123159932780630) (lf 12752191664) (lf 12752191664)) (node (lf 65428391780423) (lf 828759097855049740) (lf 65428391780423) (lf 65428391780423)) (lf 3490121)) (node (node (lf 158331889238032) (lf 136347495530536) (lf 158331889238032) (lf 158331889238032)) (node (lf 99740291179273090748661770) (lf 1103473177297993736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203907735787) (lf 7305793441184017317910) (lf 140203907735787) (lf 140203907735787)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 100064618266635) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 1117012562409111592) (lf 3422871587) (lf 3422871587)) (node (lf 5436465227) (lf 1103475377529241626) (lf 5436465227) (lf 5436465227)) (node (lf 9372022478413690945710) (lf 7453376403172240179226) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 81000833945388945089052676) (lf 15033491532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 1144034160575987764) (lf 3288719403) (lf 3288719403)) (node (lf 65427317907479) (lf 8191020976244990836744) (lf 65427317907479) (lf 65427317907479)) (node (lf 16376496348) (lf 909828290939273254) (lf 16376496348) (lf 16376496348))) (node (node (lf 14161207443) (lf 85765396955164) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1144030862041055308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025212065) (lf 7969930263337716285448) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244321) (lf 7674737351848366751806) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236565) (lf 8486484144393913319452) (lf 18143888236565) (lf 18143888236565)) (node (lf 5704818755) (lf 1035951074228093018) (lf 5704818755) (lf 5704818755)) (node (lf 16712081637) (lf 7231817312605183361044) (lf 16712081637) (lf 16712081637)) (lf 3408215))) (node (node (node (lf 1597603) (lf 1116978478555529244) (lf 1597603) (lf 1597603)) (node (lf 15369281669) (lf 1144042956669141032) (lf 15369281669) (lf 15369281669)) (node (lf 16040714443) (lf 1103490771497566246) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 7674638256163890004000) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 1053958868151468043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1080992560946430004) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 7674539163777948139528) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 7969903258232626429990) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 981870486713958428) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11946770586) (lf 1080992560946430028) (lf 11946770586) (lf 11946770586)) (node (lf 6778806339) (lf 7453151215494289850380) (lf 6778806339) (lf 6778806339)) (node (lf 3178801) (lf 8781560015069509140550) (lf 3178801) (lf 3178801))) (node (node (lf 720662262378037388) (lf 8634112140179386712092) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5839052867) (lf 1035953273654001764) (lf 5839052867) (lf 5839052867)) (node (lf 131407546245291) (lf 8781397857995132813332) (lf 131407546245291) (lf 131407546245291)) (lf 3457381))) (node (node (node (lf 13221568645) (lf 126453166161960) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 5771984948) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5839167571) (lf 1103496271069052996) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 828753601907441700) (lf 2040053) (lf 2040053))) (node (node (lf 1140957193) (lf 1144034160575987723) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 8634031089679745056822) (lf 1466419) (lf 1466419)) (node (lf 999920078253867210) (lf 7453232278088559411208) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293449) (lf 7674728336952530599984) (lf 3293449) (lf 3293449))) (node (node (lf 14563942551) (lf 8855256896282189807644) (lf 14563942551) (lf 14563942551)) (node (lf 17114325151) (lf 1026943874570682452) (lf 17114325151) (lf 17114325151)) (node (lf 1603336999258325028) (lf 7305631306099873546252) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3547567)) (node (node (lf 10805829783) (lf 128649974415400) (lf 10805829783) (lf 10805829783)) (node (lf 5973352517) (lf 9372026978707803340900) (lf 5973352517) (lf 5973352517)) (node (lf 69826572574827) (lf 7305631311597431685142) (lf 69826572574827) (lf 69826572574827)) (lf 3342703))) (node (node (node (lf 1122313) (lf 131948911951883) (lf 1122313) (lf 1122313)) (node (lf 1925291) (lf 1117009263874179124) (lf 1925291) (lf 1925291)) (node (lf 1531272257522401300) (lf 7231754255613330292744) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16712130743) (lf 7453376408669798318116) (lf 16712130743) (lf 16712130743))) (node (node (lf 14026940553) (lf 1117018060974129252) (lf 14026940553) (lf 14026940553)) (node (lf 65424633159703) (lf 1144037462869262390) (lf 65424633159703) (lf 65424633159703)) (node (lf 12913288357382309134366) (lf 1071957875511640072) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3277077) (lf 909835988728627270) (lf 3277077) (lf 3277077))) (node (node (lf 972878684649324680) (lf 8412670146501176623132) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1597507) (lf 1144034160575987798) (lf 1597507) (lf 1597507)) (node (lf 13208400238163494748198) (lf 909828289194442764) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3293515)) (node (node (lf 15100813471) (lf 123159530078248) (lf 15100813471) (lf 15100813471)) (node (lf 129207314768067) (lf 1103490769484300296) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192058063) (lf 8191246163922941165590) (lf 132507192058063) (lf 132507192058063)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 85764591550471) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 128657893703720) (lf 12013838499) (lf 12013838499)) (node (lf 5302214727) (lf 1103473178908606496) (lf 5302214727) (lf 5302214727)) (node (lf 202317723713584) (lf 7305649331493499338784) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10537279629) (lf 128649974611979) (lf 10537279629) (lf 10537279629)) (node (lf 3154468903) (lf 131956428636212) (lf 3154468903) (lf 3154468903)) (node (lf 103367511405016791359471638) (lf 6051207670890045292552) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884563640382) (lf 1071957877524906022) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1220629) (lf 85767678656540) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 139646433149004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890961617) (lf 8781623031379431981064) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309861) (lf 7674737355146901635140) (lf 3309861) (lf 3309861))) (node (node (lf 1946378261) (lf 9371927859933582409756) (lf 1946378261) (lf 1946378261)) (node (lf 6778691653) (lf 1144037465285181530) (lf 6778691653) (lf 6778691653)) (node (lf 16644882660) (lf 6125039689778361270292) (lf 16644882660) (lf 16644882660)) (lf 3391835))) (node (node (node (lf 1409359877) (lf 3489988615) (lf 1409359877) (lf 1409359877)) (node (lf 56628003282983) (lf 100060658843700) (lf 56628003282983) (lf 56628003282983)) (node (lf 1712209) (lf 1103489672657010736) (lf 1712209) (lf 1712209)) (node (lf 1666396739890462770) (lf 7231979448788838760480) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433745) (lf 15033491542) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1144046255204073524) (lf 1450033) (lf 1450033)) (node (lf 1558297154224209946) (lf 6493974564656153624584) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293443) (lf 8781650069469870669862) (lf 3293443) (lf 3293443))) (node (node (lf 10256777044239291965446) (lf 1053928081825628188) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 69823216672815) (lf 1144046255204073548) (lf 69823216672815) (lf 69823216672815)) (node (lf 7181459491) (lf 8781316788803793485836) (lf 7181459491) (lf 7181459491)) (node (lf 3391797) (lf 8191327255104513048646) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 9150638988642703196188) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 1080990369439416422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071986469458690218) (lf 972878684514615316) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3408231))) (node (node (node (lf 11074183301) (lf 136347495235595) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 126450682921012) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698586323) (lf 1103496271203270726) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 7969741127546529169444) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731785) (lf 126458870415371) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 123157516828726) (lf 12282388643) (lf 12282388643)) (node (lf 999919527894007962) (lf 7305676339897124077576) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260685) (lf 7674737344151785357360) (lf 3260685) (lf 3260685))) (node (node (lf 10805747849) (lf 85767678951452) (lf 10805747849) (lf 10805747849)) (node (lf 17114325151) (lf 1117015867118256212) (lf 17114325151) (lf 17114325151)) (node (lf 15369789605) (lf 828753600296828940) (lf 15369789605) (lf 15369789605)) (lf 3293509)) (node (node (lf 12819095707) (lf 100061329932328) (lf 12819095707) (lf 12819095707)) (node (lf 1477229061658427460) (lf 9372063008604333998182) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 69826438324327) (lf 7674593214670058078230) (lf 69826438324327) (lf 69826438324327)) (lf 3457393))) (node (node (node (lf 79174032212100) (lf 139646432870411) (lf 79174032212100) (lf 79174032212100)) (node (lf 11476967565) (lf 125351037157428) (lf 11476967565) (lf 11476967565)) (node (lf 121510330671253) (lf 7969624018563054534664) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144050661371723958) (lf 8781541981979301953572) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 7674638256168252833928) (lf 1144039659006836836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107957927) (lf 9371972910223507357750) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202833862863) (lf 7969849198544423469064) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227927) (lf 1071965575314260038) (lf 3227927) (lf 3227927))) (node (node (lf 10404098780955983101962) (lf 9150539909450900865052) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 97322144410151951708749891) (lf 131956428636246) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15504007335) (lf 7305793435686459179020) (lf 15504007335) (lf 15504007335)) (lf 3440973)) (node (node (lf 10805813393) (lf 1117009263874179112) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173196812426) (lf 1103512759717183496) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140203773485287) (lf 6125039693076896153626) (lf 140203773485287) (lf 140203773485287)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 1843361) (lf 128649974693928) (lf 1843361) (lf 1843361)) (node (lf 44535388872717) (lf 1103492968776024076) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452495) (lf 7231862351899992031258) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 614411) (lf 123157517230134) (lf 614411) (lf 614411)) (node (lf 15906152589) (lf 139646433148980) (lf 15906152589) (lf 15906152589)) (node (lf 9003002018649834291348) (lf 6493920521460625080328) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 25233924184) (lf 7305703377987562766374) (lf 25233924184) (lf 25233924184))) (node (node (lf 1812127763) (lf 1144040757645852683) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 9150639002936354357302) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008928926708908190) (lf 8781532959386884407304) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195163) (lf 999917876880851032) (lf 3195163) (lf 3195163))) (node (node (lf 10537361555) (lf 1035913683047989276) (lf 10537361555) (lf 10537361555)) (node (lf 13624729795) (lf 1144039658134208598) (lf 13624729795) (lf 13624729795)) (node (lf 16577781927) (lf 7969930265536739541004) (lf 16577781927) (lf 16577781927)) (lf 3244369))) (node (node (node (lf 1335431) (lf 123155771523079) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1117018059967332392) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 1103478676735262756) (lf 7449862223) (lf 7449862223)) (node (lf 16175177937) (lf 7231871362397781671968) (lf 16175177937) (lf 16175177937))) (node (node (lf 385041) (lf 123159530496084) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 1080989262411497524) (lf 7449600047) (lf 7449600047)) (node (lf 8120901717) (lf 7305586267904576503816) (lf 8120901717) (lf 8120901717)) (node (lf 140204243271902) (lf 7969876236634862157862) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10182981046450943836164) (lf 1080949679992406044) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819259563) (lf 128657893703756) (lf 12819259563) (lf 12819259563)) (node (lf 1013431976714764448) (lf 6124985642184786214924) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309863) (lf 7969930296323065118788) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397517) (lf 1117015863360159772) (lf 88521223397517) (lf 88521223397517)) (node (lf 125358554259650) (lf 8855473103149164445786) (lf 125358554259650) (lf 125358554259650)) (node (lf 61030076604459) (lf 7305649324896429572116) (lf 61030076604459) (lf 61030076604459)) (lf 3277151))) (node (node (node (lf 4630618117) (lf 9060401192) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1026920777309929524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132506252353681) (lf 1103512762401538096) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023651) (lf 8781532972581023940640) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 126450683002891) (lf 1302663) (lf 1302663)) (node (lf 1369155862660497424) (lf 1080963973643862070) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 121510733439179) (lf 828752500516749320) (lf 121510733439179) (lf 121510733439179)) (node (lf 3514795) (lf 8781541985277836836906) (lf 3514795) (lf 3514795))) (node (node (lf 819742003734659206) (lf 7822239228152575868956) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564855) (lf 1053958868151484500) (lf 1564855) (lf 1564855)) (node (lf 15772475619) (lf 7231817308207136849932) (lf 15772475619) (lf 15772475619)) (lf 3408183)) (node (node (lf 2080595991) (lf 100059182432296) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 1117024664016584816) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726117) (lf 7969876226739257507860) (lf 15906726117) (lf 15906726117)) (lf 3441003))) (node (node (node (lf 188423) (lf 15032811531) (lf 188423) (lf 188423)) (node (lf 1342097980609806346) (lf 116554004594740) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 981901281160872082) (lf 1103503968455868496) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523800663) (lf 882806693040783396) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436219409) (lf 136354475335800) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 1008926175512969270) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101304989) (lf 7674638242969750470664) (lf 15101304989) (lf 15101304989)) (node (lf 3244303) (lf 891817192172601406) (lf 3244303) (lf 3244303))) (node (node (lf 12416458889) (lf 1053928081825824796) (lf 12416458889) (lf 12416458889)) (node (lf 12819243169) (lf 9150639019429028773972) (lf 12819243169) (lf 12819243169)) (node (lf 9003074083391570215076) (lf 7305676342096147333132) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342663)) (node (node (lf 1318945) (lf 125351037075496) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 1103464381204840456) (lf 58829979623499) (lf 58829979623499)) (node (lf 110621361578709332299202606) (lf 972878684648833046) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3424627)))) (node (node (node (node (lf 286731) (lf 85771235328007) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 123159932780584) (lf 2885984291) (lf 2885984291)) (node (lf 1495237412451287052) (lf 1103489670912180246) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8855513644349823500462) (lf 936849887898239002) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1663115) (lf 1116992771199516683) (lf 1663115) (lf 1663115)) (node (lf 129753781928076) (lf 1053962166686400564) (lf 129753781928076) (lf 129753781928076)) (node (lf 52232641470487) (lf 7305577260705321746440) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007277) (lf 855785095410728998) (lf 2007277) (lf 2007277))) (node (node (lf 14161191059) (lf 1117024657037197323) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 9372062982216054931510) (lf 105015642742935) (lf 105015642742935)) (node (lf 1144036915530023070) (lf 8191246156226359771144) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326235) (lf 7674728344649111994430) (lf 3326235) (lf 3326235))) (node (node (lf 14698111123) (lf 1144000075715493916) (lf 14698111123) (lf 14698111123)) (node (lf 15235375299) (lf 1117024657037197398) (lf 15235375299) (lf 15235375299)) (node (lf 16175128805) (lf 6125012668180596998164) (lf 16175128805) (lf 16175128805)) (lf 3473749))) (node (node (node (lf 1597579) (lf 1035913683047514123) (lf 1597579) (lf 1597579)) (node (lf 55528894308389) (lf 1117019159478976552) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040730831) (lf 1103478676869480486) (lf 16040730831) (lf 16040730831)) (node (lf 1085498367919390896) (lf 828759099197227040) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 385055) (lf 1026937269984591883) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 1080990361923141684) (lf 16040468655) (lf 16040468655)) (node (lf 16711950553) (lf 5903651732698609958920) (lf 16711950553) (lf 16711950553)) (node (lf 1148553160883421374) (lf 7969885243834116915238) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10537312389) (lf 85767007666204) (lf 10537312389) (lf 10537312389)) (node (lf 12752142506) (lf 1117018059967332428) (lf 12752142506) (lf 12752142506)) (node (lf 1859683) (lf 7010429357724455305228) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 7674755370644922777670) (lf 3195179) (lf 3195179))) (node (node (lf 88521223348365) (lf 8855464061865049227292) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276495052932) (lf 9150666044325327929434) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1630361895557480490) (lf 7305658332095684329492) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3375461))) (node (node (node (lf 9463472261) (lf 125353386082344) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 1116992771199516724) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1080987069898670224) (lf 1103490773108179006) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1859763) (lf 8191246169420499304480) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 1026940568519524363) (lf 1695919) (lf 1695919)) (node (lf 1450129) (lf 1008922876978036790) (lf 1450129) (lf 1450129)) (node (lf 122610245066907) (lf 828753600028393480) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 972878686393663536) (lf 3211529) (lf 3211529))) (node (node (lf 14563860629) (lf 8412535038512355262492) (lf 14563860629) (lf 14563860629)) (node (lf 12819292319) (lf 8634058127770183745620) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 6125039685380314759180) (lf 1876069) (lf 1876069)) (lf 3277119)) (node (node (lf 6375596055) (lf 15032811560) (lf 6375596055) (lf 6375596055)) (node (lf 5973352519) (lf 9150639028225121796196) (lf 5973352519) (lf 5973352519)) (node (lf 1941733) (lf 8191246162823429537812) (lf 1941733) (lf 1941733)) (lf 3244399))) (node (node (node (lf 1237127) (lf 128651921014836) (lf 1237127) (lf 1237127)) (node (lf 15772016811) (lf 1035944469373550644) (lf 15772016811) (lf 15772016811)) (node (lf 1531272257522516036) (lf 5903588682303826657288) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986667575) (lf 999900283352629284) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940557) (lf 1035953265466703883) (lf 14026940557) (lf 14026940557)) (node (lf 34638307680279) (lf 1053965470321688630) (lf 34638307680279) (lf 34638307680279)) (node (lf 69825364451415) (lf 936849886690279432) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178773) (lf 972885284000301124) (lf 3178773) (lf 3178773))) (node (node (lf 828750302433935496) (lf 954848888681562140) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12752191648) (lf 1035947767908483158) (lf 12752191648) (lf 12752191648)) (node (lf 61029808136231) (lf 7305703363693911605260) (lf 61029808136231) (lf 61029808136231)) (lf 3162443)) (node (node (lf 10805829789) (lf 139646433067048) (lf 10805829789) (lf 10805829789)) (node (lf 99740291233317385855918090) (lf 1103478674856214536) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192090831) (lf 7674728322658879438870) (lf 132507192090831) (lf 132507192090831)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 15033491467) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 1144034160575987752) (lf 6644097059) (lf 6644097059)) (node (lf 5436465223) (lf 1103486372645683226) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 7674737332057157451802) (lf 1974385) (lf 1974385))) (node (node (lf 9887797105876965343236) (lf 125353386082380) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288719399) (lf 125359358771252) (lf 3288719399) (lf 3288719399)) (node (lf 65426780905495) (lf 8781316786604770230280) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 936849888703545382) (lf 2089087) (lf 2089087))) (node (node (lf 12013756563) (lf 819740897712603164) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 119852807929932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025179345) (lf 8191291192222633558024) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277089) (lf 7969885257028256448574) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236557) (lf 8634058096983858167836) (lf 18143888236557) (lf 18143888236557)) (node (lf 6778560579) (lf 1053965472737607770) (lf 6778560579) (lf 6778560579)) (node (lf 136355549855972) (lf 7305604288900155785236) (lf 136355549855972) (lf 136355549855972)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 1116978477548142603) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 1117024657037197352) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972615) (lf 1103500667102363686) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 882806692772347936) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 1144030862041055243) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 1117021358502264884) (lf 12819226791) (lf 12819226791)) (node (lf 50033349713947) (lf 7969687068957837836296) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227907) (lf 7969930279830390702118) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 123155771719708) (lf 1237015) (lf 1237015)) (node (lf 104465551409306) (lf 1117021358502264908) (lf 104465551409306) (lf 104465551409306)) (node (lf 6778806307) (lf 7674512144379207122956) (lf 6778806307) (lf 6778806307)) (node (lf 3244337) (lf 7969930297422576746566) (lf 3244337) (lf 3244337))) (node (node (lf 990879889489084564) (lf 9150620974244193681436) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6912794691) (lf 1117018066946818148) (lf 6912794691) (lf 6912794691)) (node (lf 131407411765419) (lf 7305703368091958116372) (lf 131407411765419) (lf 131407411765419)) (lf 3506533))) (node (node (node (lf 10000375941) (lf 128651921014824) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 119852807847988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107603027) (lf 1103500669115629636) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 7305658340891777351716) (lf 2007269) (lf 2007269))) (node (node (lf 2214731789) (lf 125359359058020) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 9150539923744552026166) (lf 3691421747) (lf 3691421747)) (node (lf 999920078253867162) (lf 7674593206973476683784) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178765) (lf 7969876242132420296752) (lf 3178765) (lf 3178765))) (node (node (lf 12416376969) (lf 9150404801462079504412) (lf 12416376969) (lf 12416376969)) (node (lf 12819292319) (lf 1035951073825439828) (lf 12819292319) (lf 12819292319)) (node (lf 1603336999258325028) (lf 7674566187574735667212) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457347)) (node (node (lf 12819112095) (lf 131948911951912) (lf 12819112095) (lf 12819112095)) (node (lf 5436383241) (lf 9372063007504822370404) (lf 5436383241) (lf 5436383241)) (node (lf 62129856929871) (lf 7674584207470803320854) (lf 62129856929871) (lf 62129856929871)) (lf 3375473))) (node (node (node (lf 2751537157) (lf 131950724382772) (lf 2751537157) (lf 2751537157)) (node (lf 11879669925) (lf 1144030862041055284) (lf 11879669925) (lf 11879669925)) (node (lf 119311307530437) (lf 7305541231908302716936) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783975) (lf 7674737337554715590692) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879587985) (lf 1117018059967332363) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578662) (lf 8634103147273783115830) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025195727) (lf 7231979435594699227144) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293461) (lf 936857586492899398) (lf 3293461) (lf 3293461))) (node (node (lf 972878685320429704) (lf 8486457122796149047324) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 4765294659) (lf 125359358771286) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012120989734) (lf 936849886958714892) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3342667)) (node (node (lf 15100813471) (lf 1026937269984591912) (lf 15100813471) (lf 15100813471)) (node (lf 981897982089117834) (lf 1103496267042521096) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192058031) (lf 7969930271034297679894) (lf 132507192058031) (lf 132507192058031)) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 85767007469579) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 131956428636200) (lf 15235063971) (lf 15235063971)) (node (lf 6375989323) (lf 1103478676466827296) (lf 6375989323) (lf 6375989323)) (node (lf 202317723467824) (lf 7674584212968361459744) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10537246853) (lf 136348502523980) (lf 10537246853) (lf 10537246853)) (node (lf 4228243499) (lf 136354475212852) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 6124994647185017716744) (lf 1777753) (lf 1777753)) (node (lf 1720444884563509310) (lf 7305766428382346068006) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 46732801122323) (lf 981870486713860124) (lf 46732801122323) (lf 46732801122323)) (node (lf 1515703) (lf 123159932780620) (lf 1515703) (lf 1515703)) (node (lf 123709890961569) (lf 5534689831825006821388) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162407) (lf 7969885260326791331908) (lf 3162407) (lf 3162407))) (node (node (lf 18143888187405) (lf 1026943870812586012) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 8634103167064992415834) (lf 55531042086981) (lf 55531042086981)) (node (lf 16644964582) (lf 828750302298767380) (lf 16644964582) (lf 16644964582)) (lf 3440987))) (node (node (node (lf 2483101701) (lf 100059182333963) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 954863182198259764) (lf 56628540153895) (lf 56628540153895)) (node (lf 7583965263) (lf 1103490772168654896) (lf 7583965263) (lf 7583965263)) (node (lf 2023669) (lf 7305766425083811184672) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 15033090059) (lf 1695889) (lf 1695889)) (node (lf 62125695688745) (lf 1144050653250650164) (lf 62125695688745) (lf 62125695688745)) (node (lf 1558295504352788506) (lf 828750301493461000) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3318163) (lf 7305703380186586021930) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 1080949679992504348) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216672799) (lf 1144050653250650188) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504023779) (lf 7305586270103599759372) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 8781623065464292442182) (lf 3473717) (lf 3473717))) (node (node (lf 2214846491) (lf 9371999917527620468764) (lf 2214846491) (lf 2214846491)) (node (lf 113263053914246) (lf 1117019166458445926) (lf 113263053914246) (lf 113263053914246)) (node (lf 1071986469458493610) (lf 999900282278887444) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3424615))) (node (node (node (lf 13221666949) (lf 139647037456424) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 128649974612020) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295916739) (lf 1103500669249847366) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 828759099465662500) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 126458870718566) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 1026920777310191670) (lf 12282388627) (lf 12282388627)) (node (lf 15101305051) (lf 7674611221371986198536) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 7969885249331675054128) (lf 3293453) (lf 3293453))) (node (node (lf 12416458901) (lf 981870486714155036) (lf 12416458901) (lf 12416458901)) (node (lf 140200551833775) (lf 1144037464882528340) (lf 140200551833775) (lf 140200551833775)) (node (lf 15906676933) (lf 7231871351402665394188) (lf 15906676933) (lf 15906676933)) (lf 3211591)) (node (node (lf 14966579355) (lf 123157516566568) (lf 14966579355) (lf 14966579355)) (node (lf 1477229060987322376) (lf 9150666053121420951658) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 61030076833839) (lf 7305703369191469744150) (lf 61030076833839) (lf 61030076833839)) (lf 3482023))) (node (node (node (lf 1138699) (lf 100060658843655) (lf 1138699) (lf 1138699)) (node (lf 15906201765) (lf 126450683002932) (lf 15906201765) (lf 15906201765)) (node (lf 9003002018649834406084) (lf 5534689829625983565832) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 7969930278730879074340) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 1053968763756265483) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 8855473083357955145782) (lf 101717107957911) (lf 101717107957911)) (node (lf 140202833862815) (lf 7305793433487435923464) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277079) (lf 936859785516154954) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 9371900838335818137628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 136354475212886) (lf 13356277955) (lf 13356277955)) (node (lf 16577847527) (lf 7674728317161321299980) (lf 16577847527) (lf 16577847527)) (lf 3457357)) (node (node (lf 123705863938193) (lf 1144030862041055272) (lf 123705863938193) (lf 123705863938193)) (node (lf 8634058124478159274122) (lf 1103463281961631756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994831) (lf 828750302701420570) (lf 131407411994831) (lf 131407411994831)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 286725) (lf 286725)) (node (lf 15100813457) (lf 131948912230440) (lf 15100813457) (lf 15100813457)) (node (lf 1495239061920104516) (lf 1103489670777962516) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203773452463) (lf 7969732114849716273178) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155211) (lf 123157516566539) (lf 1155211) (lf 1155211)) (node (lf 96768433094796) (lf 123159932780596) (lf 96768433094796) (lf 96768433094796)) (node (lf 52232775721031) (lf 828743704423596040) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130777) (lf 7453277330577507614758) (lf 16712130777) (lf 16712130777))) (node (node (lf 10134659219) (lf 1080992560946429963) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 9371999931821271629878) (lf 135802102669463) (lf 135802102669463)) (node (lf 1144037465621479582) (lf 7453376393276635529224) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244315) (lf 1071975470918910040) (lf 3244315) (lf 3244315))) (node (node (lf 120407060603027) (lf 1053928081825906716) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 1053968763756265558) (lf 14161600707) (lf 14161600707)) (node (lf 15503777959) (lf 8191291194421656813580) (lf 15503777959) (lf 15503777959)) (lf 3342673))) (node (node (node (lf 1597575) (lf 123155772399644) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 1144039658134208552) (lf 29139809902627) (lf 29139809902627)) (node (lf 14027448523) (lf 134702523777060) (lf 14027448523) (lf 14027448523)) (node (lf 16175177905) (lf 7305658338692754096160) (lf 16175177905) (lf 16175177905))) (node (node (lf 647185) (lf 123159530078219) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 1117018059967332404) (lf 11879702699) (lf 11879702699)) (node (lf 136904298930389) (lf 7674521149379438624776) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204243271870) (lf 8191237165519779430438) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10182981059645083369476) (lf 1116978477548240924) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819259547) (lf 131956428636236) (lf 12819259547) (lf 12819259547)) (node (lf 1013431976714698912) (lf 6272559594774731063308) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326247) (lf 8191291225207982391364) (lf 3326247) (lf 3326247))) (node (node (lf 121506840682651) (lf 1144037461124431900) (lf 121506840682651) (lf 121506840682651)) (node (lf 116561454579844) (lf 8855491117547673960538) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630363545429098570) (lf 7674584206371291693076) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 119855827861544) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360931) (lf 1035927976698888244) (lf 100617059360931) (lf 100617059360931)) (node (lf 131956429430990) (lf 134703329247300) (lf 131956429430990) (lf 131956429430990)) (node (lf 2023635) (lf 7453376406470775062560) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 128649974693899) (lf 1695879) (lf 1695879)) (node (lf 11216124826914795094032) (lf 1116992771199696950) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510733439131) (lf 7305649318299359805448) (lf 121510733439131) (lf 121510733439131)) (node (lf 3547567) (lf 882806693846089776) (lf 3547567) (lf 3547567))) (node (node (lf 10805764245) (lf 819740899860201500) (lf 10805764245) (lf 10805764245)) (node (lf 1564847) (lf 1117009263874195540) (lf 1564847) (lf 1564847)) (node (lf 15504007363) (lf 7305604284502109274124) (lf 15504007363) (lf 15504007363)) (lf 3424567)) (node (node (lf 4228112411) (lf 5100699688) (lf 4228112411) (lf 4228112411)) (node (lf 5436399685) (lf 1144046261780856944) (lf 5436399685) (lf 5436399685)) (node (lf 1941739) (lf 8191237155624174780436) (lf 1941739) (lf 1941739)) (lf 3457387))) (node (node (node (lf 319495) (lf 15033524276) (lf 319495) (lf 319495)) (node (lf 10994736874783047434250) (lf 981901273039798324) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1744981) (lf 1103512765488545886) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 891813892295540772) (lf 8523800631) (lf 8523800631))) (node (node (lf 9731940489) (lf 136354475212811) (lf 9731940489) (lf 9731940489)) (node (lf 3557072917) (lf 8855419040162426601526) (lf 3557072917) (lf 3557072917)) (node (lf 14832803997) (lf 7969786148149640167432) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 891820490707484740) (lf 3260687) (lf 3260687))) (node (node (lf 14563942537) (lf 1080949679992700956) (lf 14563942537) (lf 14563942537)) (node (lf 12416589985) (lf 9371999948313946046548) (lf 12416589985) (lf 12416589985)) (node (lf 1892455) (lf 7453250294686092181516) (lf 1892455) (lf 1892455)) (lf 3408201)) (node (node (lf 1297054836638056464) (lf 128649974612008) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 58829174300739) (lf 1103469878763061256) (lf 58829174300739) (lf 58829174300739)) (node (lf 110621361574202983892762670) (lf 999900282413105174) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3473779)))) (node (node (node (node (lf 548875) (lf 85770966892555) (lf 548875) (lf 548875)) (node (lf 3422855203) (lf 1035947767908483112) (lf 3422855203) (lf 3422855203)) (node (lf 1495239061920055308) (lf 1103490770423824406) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9372026984762365821102) (lf 7305793443383040573466) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1155085) (lf 116557292929100) (lf 1155085) (lf 1155085)) (node (lf 129754184581260) (lf 1080983764853276724) (lf 129754184581260) (lf 129754184581260)) (node (lf 47834326425623) (lf 7674512142180183867400) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007261) (lf 882806693175001126) (lf 2007261) (lf 2007261))) (node (node (lf 10403111059) (lf 1117024658312331376) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 123159530078284) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025212121) (lf 8781541966586139164680) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178785) (lf 7969876249829001691198) (lf 3178785) (lf 3178785))) (node (node (lf 8043492070650799079562) (lf 1008926173768138780) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8338874188302428700867) (lf 1144046255204073558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16711999717) (lf 6493947549655459119124) (lf 16711999717) (lf 16711999717)) (lf 3490133))) (node (node (node (lf 1335443) (lf 1053928081825431563) (lf 1335443) (lf 1335443)) (node (lf 10773348921001831055364) (lf 1080992560946429992) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893198023) (lf 134702523793446) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 7231916398394055458848) (lf 974947) (lf 974947))) (node (node (lf 647199) (lf 1035944471588290644) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 1117019159478976564) (lf 11745452199) (lf 11745452199)) (node (lf 136354476007636) (lf 7231817306008113594376) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162371) (lf 8191246172719034187814) (lf 3162371) (lf 3162371))) (node (node (lf 14295474325) (lf 954848888547082268) (lf 14295474325) (lf 14295474325)) (node (lf 12752142490) (lf 1144039658134208588) (lf 12752142490) (lf 12752142490)) (node (lf 6913040483) (lf 7231790286609372577804) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 7969903275824812474438) (lf 3244331) (lf 3244331))) (node (node (lf 121506840682637) (lf 9150611967044938924060) (lf 121506840682637) (lf 121506840682637)) (node (lf 125358554259588) (lf 9372026973210245202010) (lf 125358554259588) (lf 125358554259588)) (node (lf 13355938164155175485482) (lf 7674593213570546450452) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3391845))) (node (node (node (lf 10000343173) (lf 125353654517800) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 1144014369366392884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131956429430928) (lf 1103490773510832196) (lf 131956429430928) (lf 131956429430928)) (node (lf 1728691) (lf 8781541979780278698016) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581133446) (lf 1035947767908483083) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1974449) (lf 8412670160794827784246) (lf 1974449) (lf 1974449)) (node (lf 122610245001371) (lf 7231871349203642138632) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 7305766433879904206896) (lf 3227913) (lf 3227913))) (node (node (lf 10805764233) (lf 8486322014807327686684) (lf 10805764233) (lf 10805764233)) (node (lf 17114325175) (lf 9150566961834990714964) (lf 17114325175) (lf 17114325175)) (node (lf 195719848542276) (lf 828750301761896460) (lf 195719848542276) (lf 195719848542276)) (lf 3309887)) (node (node (lf 6375858207) (lf 125351036878888) (lf 6375858207) (lf 6375858207)) (node (lf 5436399625) (lf 9371999957110039068772) (lf 5436399625) (lf 5436399625)) (node (lf 1957999) (lf 7969930269934786052116) (lf 1957999) (lf 1957999)) (lf 3285391))) (node (node (node (lf 1368199) (lf 128649974415371) (lf 1368199) (lf 1368199)) (node (lf 1400995) (lf 1053958868151468084) (lf 1400995) (lf 1400995)) (node (lf 1531272257522515988) (lf 6272523563778688778248) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114800375) (lf 7305766427282834440228) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715081) (lf 1053967664244621323) (lf 10805715081) (lf 10805715081)) (node (lf 30239992635415) (lf 1080987068085960758) (lf 30239992635415) (lf 30239992635415)) (node (lf 12913148743045081579550) (lf 972878683709308936) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195157) (lf 999906881764573252) (lf 3195157) (lf 3195157))) (node (node (lf 972865490509791368) (lf 8043735265026314502172) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12752126112) (lf 1080983764853276758) (lf 12752126112) (lf 12752126112)) (node (lf 13208400242012121219142) (lf 882806691430170636) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3195211)) (node (node (lf 123705863954589) (lf 116554004594728) (lf 123705863954589) (lf 123705863954589)) (node (lf 99740291233317385788735498) (lf 134702523547656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090799) (lf 7674737329858134196246) (lf 132507192090799) (lf 132507192090799)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726475) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 125359358771240) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 1103492969715548186) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 6125057710773940551712) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9887797112474035109892) (lf 125351037075467) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4228259887) (lf 126458870415412) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 5682272789415183171592) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826438225983) (lf 972878685722574886) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 85767007567900) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 15033090124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025179297) (lf 8781587002582412951560) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326241) (lf 8191246185913173721150) (lf 3326241) (lf 3326241))) (node (node (lf 2214830107) (lf 8855419025868775440412) (lf 2214830107) (lf 2214830107)) (node (lf 5704884293) (lf 1080987070501879898) (lf 5704884293) (lf 5704884293)) (node (lf 136355549855972) (lf 7969687075554907602964) (lf 136355549855972) (lf 136355549855972)) (lf 3490135))) (node (node (node (lf 1089541) (lf 1116978478823964700) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 1144046255204073512) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040714439) (lf 1103503965637296166) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 891813892027105312) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 119855827861590) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 1144042956669141044) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224275530) (lf 6051252706886319079432) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260675) (lf 8191327237512327004198) (lf 3260675) (lf 3260675))) (node (node (lf 10256632915856606773254) (lf 1026906483658752028) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 434205) (lf 1144042956669141068) (lf 434205) (lf 434205)) (node (lf 7181492323) (lf 7969660049559096819724) (lf 7181492323) (lf 7181492323)) (node (lf 3260721) (lf 8191291226307494019142) (lf 3260721) (lf 3260721))) (node (node (lf 990879889489084556) (lf 9371981903129110954012) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5839118407) (lf 1144039664711090276) (lf 5839118407) (lf 5839118407)) (node (lf 129207851638955) (lf 7969786154746709934100) (lf 129207851638955) (lf 129207851638955)) (lf 3539301))) (node (node (node (lf 11074117765) (lf 128652189450280) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 15033008180) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107619411) (lf 1103503967650562116) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 7453232293481722200100) (lf 2007253) (lf 2007253))) (node (node (lf 3288473613) (lf 125359358771211) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 9371900852629469298742) (lf 3557187619) (lf 3557187619)) (node (lf 999920078253801626) (lf 7969741112153366380552) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 8191237171017337569328) (lf 3195149) (lf 3195149))) (node (node (lf 14563860617) (lf 9371765730346996776988) (lf 14563860617) (lf 14563860617)) (node (lf 17114325175) (lf 1053965472334954580) (lf 17114325175) (lf 17114325175)) (node (lf 195719848296484) (lf 7969714092754625363980) (lf 195719848296484) (lf 195719848296484)) (lf 3178821)) (node (node (lf 14966595743) (lf 136347495333928) (lf 14966595743) (lf 14966595743)) (node (lf 5973254153) (lf 9150639029324633423974) (lf 5973254153) (lf 5973254153)) (node (lf 62129856929839) (lf 828753600967917590) (lf 62129856929839) (lf 62129856929839)) (lf 3408241))) (node (node (node (lf 2751602697) (lf 136347495333899) (lf 2751602697) (lf 2751602697)) (node (lf 11879669901) (lf 119852807929908) (lf 11879669901) (lf 11879669901)) (node (lf 121510599237829) (lf 7453115184498247565320) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783927) (lf 7969885242734605287460) (lf 17114783927) (lf 17114783927))) (node (node (lf 14027071633) (lf 1117018061242564708) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578646) (lf 8855464076158700388406) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202833862875) (lf 7305766411889671651336) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162391) (lf 972886383511928902) (lf 3162391) (lf 3162391))) (node (node (lf 972878685320413320) (lf 8634031075386093895708) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 5033730115) (lf 126458870415446) (lf 5033730115) (lf 5033730115)) (node (lf 16040911075) (lf 7305766414088694906892) (lf 16040911075) (lf 16040911075)) (lf 3375437)) (node (node (lf 1319069) (lf 1053958868151468072) (lf 1319069) (lf 1319069)) (node (lf 1053955576127045770) (lf 1103500665089097736) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140203907735759) (lf 8781623039076013375510) (lf 140203907735759) (lf 140203907735759)) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 954848891969896476) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 136354475212840) (lf 11476983971) (lf 11476983971)) (node (lf 7449731147) (lf 1103489671583268896) (lf 7449731147) (lf 7449731147)) (node (lf 16175194321) (lf 7969732118148251156512) (lf 16175194321) (lf 16175194321))) (node (node (lf 702640716170477700) (lf 116557292945492) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468971) (lf 139653010145332) (lf 7449468971) (lf 7449468971)) (node (lf 5973401685) (lf 6493929528659879837704) (lf 5973401685) (lf 5973401685)) (node (lf 140204310388927) (lf 7305793449980110340134) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 46732801187861) (lf 123155771621404) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 1053962166686400588) (lf 16711622839) (lf 16711622839)) (node (lf 123709890896033) (lf 5682263784414951669772) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211559) (lf 8191246189211708604484) (lf 3211559) (lf 3211559))) (node (node (lf 2214830101) (lf 1035951070067343388) (lf 2214830101) (lf 2214830101)) (node (lf 97926681115943859833552900) (lf 8855464095949909688410) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16644964580) (lf 7231844334202947633172) (lf 16644964580) (lf 16644964580)) (lf 3473755))) (node (node (node (lf 4630585349) (lf 9060319272) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 100061329932340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7583965261) (lf 1103496269726875696) (lf 7583965261) (lf 7583965261)) (node (lf 2007267) (lf 7305793446681575456800) (lf 2007267) (lf 2007267))) (node (node (lf 1302667) (lf 15033524310) (lf 1302667) (lf 1302667)) (node (lf 62125695639569) (lf 954863182198439990) (lf 62125695639569) (lf 62125695639569)) (node (lf 12765570287405265141786) (lf 7231844327605877866504) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326211) (lf 936849888971980842) (lf 3326211) (lf 3326211))) (node (node (lf 12282159251) (lf 1116978477548339228) (lf 12282159251) (lf 12282159251)) (node (lf 1432179319744348190) (lf 123159530094676) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15772459235) (lf 6051225687487578062860) (lf 15772459235) (lf 15772459235)) (node (lf 3506485) (lf 8781650087062056714310) (lf 3506485) (lf 3506485))) (node (node (lf 2214846487) (lf 9150666010240467468316) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177349128326) (lf 1144040764222718054) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1062978719843958954) (lf 1071957876316946452) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3457383))) (node (node (node (lf 13221798021) (lf 5100699659) (lf 13221798021) (lf 13221798021)) (node (lf 1333088032240467976) (lf 131948912148532) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14295916691) (lf 1103503967784779846) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 7305703376888051138596) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 128657893703691) (lf 5435957257) (lf 5435957257)) (node (lf 1466531) (lf 1080963973643943990) (lf 1466531) (lf 1466531)) (node (lf 14832853205) (lf 828759097586614280) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 8191246178216592326704) (lf 3326221) (lf 3326221))) (node (node (lf 12416360585) (lf 123155771916316) (lf 12416360585) (lf 12416360585)) (node (lf 140200551833759) (lf 9150611997831264501844) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906676901) (lf 7305658327697637818380) (lf 15906676901) (lf 15906676901)) (lf 3227975)) (node (node (lf 12819095703) (lf 1080963973643681832) (lf 12819095703) (lf 12819095703)) (node (lf 1477229061658427400) (lf 9372026982006338224234) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 69826438291535) (lf 882806692101259286) (lf 69826438291535) (lf 69826438291535)) (lf 3506545))) (node (node (node (lf 106507) (lf 100064618528822) (lf 106507) (lf 106507)) (node (lf 11879620749) (lf 128649974693940) (lf 11879620749) (lf 11879620749)) (node (lf 9003002018649834406036) (lf 5682263782215928414216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 206716307161176) (lf 828755801064947750) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1543675923) (lf 1080990361923141643) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 9150620988537844842550) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202699612367) (lf 7674728314962298044424) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293463) (lf 972891881070067792) (lf 3293463) (lf 3293463))) (node (node (lf 10404368998033136959498) (lf 981870486714236956) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624713411) (lf 139653010145366) (lf 13624713411) (lf 13624713411)) (node (lf 16040911047) (lf 7453376395475658784780) (lf 16040911047) (lf 16040911047)) (lf 3490125)) (node (node (lf 15100813469) (lf 15033090088) (lf 15100813469) (lf 15100813469)) (node (lf 44535388921925) (lf 1103466580496564236) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994799) (lf 7231844337501482516506) (lf 131407411994799) (lf 131407411994799)) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (node (lf 1335331) (lf 136347495612456) (lf 1335331) (lf 1335331)) (node (lf 12248998395249496195084) (lf 1103490770289606676) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9372026984762366017742) (lf 828753601236353050) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269899) (lf 1026920777309929483) (lf 1269899) (lf 1269899)) (node (lf 129754184630436) (lf 1026940568519524404) (lf 129754184630436) (lf 129754184630436)) (node (lf 52232775720983) (lf 7010429355525432049672) (lf 52232775720983) (lf 52232775720983)) (node (lf 16711884985) (lf 7674638259462424887334) (lf 16711884985) (lf 16711884985))) (node (node (lf 10403094675) (lf 1117021358502264843) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 9150666024534118629430) (lf 105015642841239) (lf 105015642841239)) (node (lf 9371954918371161129118) (lf 7674737322161552801800) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277083) (lf 1071978769453793374) (lf 3277083) (lf 3277083))) (node (node (lf 14698127515) (lf 1080949679992782876) (lf 14698127515) (lf 14698127515)) (node (lf 15235342531) (lf 1117019159478976598) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 8781587004781436207116) (lf 131407143297191) (lf 131407143297191)) (lf 3391829))) (node (node (node (lf 1204363) (lf 123155771523083) (lf 1204363) (lf 1204363)) (node (lf 55528088969251) (lf 1053968763756265512) (lf 55528088969251) (lf 55528088969251)) (node (lf 14027448519) (lf 1103489671851704356) (lf 14027448519) (lf 14027448519)) (node (lf 132507057660081) (lf 7674593220167616217120) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 385035) (lf 123159530528852) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 1144039658134208564) (lf 11879702695) (lf 11879702695)) (node (lf 15101272277) (lf 7969669054559328321544) (lf 15101272277) (lf 15101272277)) (node (lf 140204243140798) (lf 7453376409769309945894) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10537312403) (lf 1144000075715117084) (lf 10537312403) (lf 10537312403)) (node (lf 12819194011) (lf 136354475212876) (lf 12819194011) (lf 12819194011)) (node (lf 1013431976446263456) (lf 6493920523659648335884) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3457321) (lf 8191327254005001420868) (lf 3457321) (lf 3457321))) (node (node (lf 86322065875085) (lf 8486529180390187106332) (lf 86322065875085) (lf 86322065875085)) (node (lf 125357547602052) (lf 9150639022727563657306) (lf 125357547602052) (lf 125357547602052)) (node (lf 1630363545429098538) (lf 7969732111551181389844) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3342687))) (node (node (node (lf 4630683653) (lf 15032713223) (lf 4630683653) (lf 4630683653)) (node (lf 127005338427555) (lf 1053942375476805684) (lf 127005338427555) (lf 127005338427555)) (node (lf 123159329751184) (lf 134703463465030) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023603) (lf 7674737335355692335136) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 139646433148939) (lf 1433759) (lf 1433759)) (node (lf 1450159) (lf 1144014369366573110) (lf 1450159) (lf 1450159)) (node (lf 121510733373595) (lf 7674584199774221926408) (lf 121510733373595) (lf 121510733373595)) (node (lf 3383707) (lf 891813893100847152) (lf 3383707) (lf 3383707))) (node (node (lf 10134659209) (lf 8043600157037493141532) (lf 10134659209) (lf 10134659209)) (node (lf 1564831) (lf 1144030862041071700) (lf 1564831) (lf 1564831)) (node (lf 15772442819) (lf 7969687071156861091852) (lf 15772442819) (lf 15772442819)) (lf 3522871)) (node (node (lf 6375596059) (lf 116553870114856) (lf 6375596059) (lf 6375596059)) (node (lf 5973270597) (lf 1144050659827368056) (lf 5973270597) (lf 5973270597)) (node (lf 16175177957) (lf 7674737328758622568468) (lf 16175177957) (lf 16175177957)) (lf 3506539))) (node (node (node (lf 581639) (lf 125351036878859) (lf 581639) (lf 581639)) (node (lf 10994736874783047434250) (lf 123159530078260) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 46734814781461) (lf 5460866824533992112136) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 936849888569327652) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715085) (lf 139653010145291) (lf 10805715085) (lf 10805715085)) (node (lf 1387137825643986964) (lf 1026943872557416502) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008927827197329564) (lf 882806691161735176) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293455) (lf 909834889216999492) (lf 3293455) (lf 3293455))) (node (node (lf 14564139169) (lf 1116978477548535836) (lf 14564139169) (lf 14564139169)) (node (lf 104465954111648) (lf 9150666041026793046100) (lf 104465954111648) (lf 104465954111648)) (node (lf 61029808365639) (lf 7674611223571009454092) (lf 61029808365639) (lf 61029808365639)) (lf 3457353)) (node (node (lf 1297054836638056464) (lf 131948912148520) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 99739700883462732043010058) (lf 1103472077786349576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192090855) (lf 1071957876451164182) (lf 132507192090855) (lf 132507192090855)) (lf 3506547)))) (node (node (node (node (lf 286739) (lf 9060024331) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 1080983764853276712) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 1103496267982045206) (lf 1695823) (lf 1695823)) (node (lf 9372026984762097385646) (lf 7674728324857902694426) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9887580933094851559428) (lf 15033008135) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1433647) (lf 1117012562409111604) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 7969660047360073564168) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941725) (lf 891813892429758502) (lf 1941725) (lf 1941725))) (node (node (lf 12013723795) (lf 1144050653250650123) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1117009263874179148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025212113) (lf 7674755336560062316552) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211553) (lf 8191237178713918963774) (lf 3211553) (lf 3211553))) (node (node (lf 1286173) (lf 8412697168098940895260) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1026943874973335642) (lf 1613893) (lf 1613893)) (node (lf 16712081639) (lf 828747003763834900) (lf 16712081639) (lf 16712081639)) (lf 3359063))) (node (node (node (lf 1597587) (lf 1080949679992307723) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 1117021358502264872) (lf 15369281699) (lf 15369281699)) (node (lf 14966972619) (lf 1103489671985922086) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 7305703374689027883040) (lf 974931) (lf 974931))) (node (node (lf 647215) (lf 1035944469373550603) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 1144040757645852724) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 7305604282303086018568) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 8781541983078813581350) (lf 3187075) (lf 3187075))) (node (node (lf 14295408773) (lf 85767678754844) (lf 14295408773) (lf 14295408773)) (node (lf 12752076954) (lf 1144040757645852748) (lf 12752076954) (lf 12752076954)) (node (lf 7181475939) (lf 7305577262904345001996) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 8191264204709729747014) (lf 3309867) (lf 3309867))) (node (node (lf 121506572181645) (lf 9371972895929856196636) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 9372063002007264231514) (lf 1630279) (lf 1630279)) (node (lf 131407546245323) (lf 7969741118750436147220) (lf 131407546245323) (lf 131407546245323)) (lf 3424613))) (node (node (node (lf 11074084997) (lf 126452897726504) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 116553870311476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 1103492972534120516) (lf 1728595) (lf 1728595)) (node (lf 1108019663920054450) (lf 7969930276531855818784) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187857) (lf 1053962166686400523) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 8486457137089800208438) (lf 16174686353) (lf 16174686353)) (node (lf 120410684874907) (lf 7305658325498614562824) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 7305793455477668479024) (lf 3260681) (lf 3260681))) (node (node (lf 12416458903) (lf 8633895967397272535068) (lf 12416458903) (lf 12416458903)) (node (lf 17114325167) (lf 9371927890719907987540) (lf 17114325167) (lf 17114325167)) (node (lf 195719848542244) (lf 7231844329804901122060) (lf 195719848542244) (lf 195719848542244)) (lf 3350935)) (node (node (lf 10805829787) (lf 126450682724392) (lf 10805829787) (lf 10805829787)) (node (lf 5973270537) (lf 9150666049822886068324) (lf 5973270537) (lf 5973270537)) (node (lf 62129856929895) (lf 8191327227616722354196) (lf 62129856929895) (lf 62129856929895)) (lf 3309935))) (node (node (node (lf 1630343) (lf 128652189450292) (lf 1630343) (lf 1630343)) (node (lf 15771984035) (lf 1080980466318344244) (lf 15771984035) (lf 15771984035)) (node (lf 1531270608053633044) (lf 828739306377019400) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130791) (lf 7674728330355460833316) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456905) (lf 1080989262411497483) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 1117015865104990262) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913288357382577569822) (lf 999900281473581064) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227925) (lf 1071964475802632260) (lf 3227925) (lf 3227925))) (node (node (lf 972878685320429716) (lf 1008922875233206300) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12349472928) (lf 1117012562409111638) (lf 12349472928) (lf 12349472928)) (node (lf 13208400242012121219110) (lf 891813890684928012) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244363)) (node (node (lf 1319071) (lf 981901273039798312) (lf 1319071) (lf 1319071)) (node (lf 120410416439491) (lf 1103489669972656136) (lf 120410416439491) (lf 120410416439491)) (node (lf 140203907735783) (lf 7969885235038023893014) (lf 140203907735783) (lf 140203907735783)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 136348502523915) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 126458870415400) (lf 11476967587) (lf 11476967587)) (node (lf 7449747535) (lf 1103472079396962336) (lf 7449747535) (lf 7449747535)) (node (lf 202317723713616) (lf 6493992592248802672672) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 9731940485) (lf 126450682920971) (lf 9731940485) (lf 9731940485)) (node (lf 7449485359) (lf 128657893703732) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 5903633718300100444168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563640414) (lf 999900283486847014) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7748434236364146507923) (lf 954848888546983964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 136347495612492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025113761) (lf 8191327221019652587528) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195173) (lf 7453376426261984362564) (lf 3195173) (lf 3195173))) (node (node (lf 15944730714125) (lf 9150566931048665137180) (lf 15944730714125) (lf 15944730714125)) (node (lf 6778626117) (lf 1117015867520909402) (lf 6778626117) (lf 6778626117)) (node (lf 16108011748) (lf 6051252713483388846100) (lf 16108011748) (lf 16108011748)) (lf 3359067))) (node (node (node (lf 872488965) (lf 1144000075715018763) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 1144050653250650152) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040845519) (lf 1103478677137915946) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 936849888300892192) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 119856096297046) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 1117024657037197364) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224275482) (lf 6125039683181291503624) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3285391) (lf 8781623047872106397734) (lf 3285391) (lf 3285391))) (node (node (lf 10256777031044682629126) (lf 1035913683047710748) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 1117024657037197388) (lf 1564735) (lf 1564735)) (node (lf 7181459523) (lf 8191020978444014092300) (lf 7181459523) (lf 7181459523)) (node (lf 3309873) (lf 8781587036667273412678) (lf 3309873) (lf 3309873))) (node (node (lf 990879889489035404) (lf 8855491083462813499420) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6912925767) (lf 1053968771675144294) (lf 6912925767) (lf 6912925767)) (node (lf 1071986469458690250) (lf 891813891221798932) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3359079))) (node (node (node (lf 13221601413) (lf 136348502523944) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 125351037075508) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839151171) (lf 1103512763743715396) (lf 5839151171) (lf 5839151171)) (node (lf 2023543) (lf 7674593222366639472676) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 126458870685798) (lf 5435957261) (lf 5435957261)) (node (lf 1499315) (lf 981884780365398070) (lf 1499315) (lf 1499315)) (node (lf 990912328639266970) (lf 7231889363602151653384) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244301) (lf 7453376415266868084784) (lf 3244301) (lf 3244301))) (node (node (lf 14564139159) (lf 954848888547278876) (lf 14564139159) (lf 14564139159)) (node (lf 17114325167) (lf 1080987070099226708) (lf 17114325167) (lf 17114325167)) (node (lf 15369789637) (lf 7674584201973245181964) (lf 15369789637) (lf 15369789637)) (lf 3260741)) (node (node (lf 10671579287) (lf 139646432870440) (lf 10671579287) (lf 10671579287)) (node (lf 5973352457) (lf 9150666050922397696102) (lf 5973352457) (lf 5973352457)) (node (lf 69826572574823) (lf 7305658333195195957270) (lf 69826572574823) (lf 69826572574823)) (lf 3441009))) (node (node (node (lf 9740061023700435124228) (lf 136348770959412) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15906250923) (lf 15033090100) (lf 15906250923) (lf 15906250923)) (node (lf 119311307415701) (lf 7674476113383164837896) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 8191246171619522560036) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027202705) (lf 1144039658134208523) (lf 14027202705) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 9150611981338590085174) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025195679) (lf 7674701293364533772296) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211543) (lf 999907981276201030) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 8855392004271011168284) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 128657893703766) (lf 5033746499) (lf 5033746499)) (node (lf 15504007367) (lf 7674701295563557027852) (lf 15504007367) (lf 15504007367)) (lf 3391821)) (node (node (lf 15100813469) (lf 1080980466318344232) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173398212746) (lf 1103503963624030216) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140203907735727) (lf 6051252716781923729434) (lf 140203907735727) (lf 140203907735727)) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 85770967367708) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 139653010145320) (lf 12013854883) (lf 12013854883)) (node (lf 6375989319) (lf 1103490771094913056) (lf 6375989319) (lf 6375989319)) (node (lf 16175194289) (lf 6494001599448057430048) (lf 16175194289) (lf 16175194289))) (node (node (lf 139275) (lf 116557561380948) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 1035953265466703924) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882133) (lf 828744803935240200) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310257855) (lf 7453367402570055188518) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 46732801122309) (lf 1026906483658653724) (lf 46732801122309) (lf 46732801122309)) (node (lf 16711622839) (lf 1117012562409111628) (lf 16711622839) (lf 16711622839)) (node (lf 123709622460577) (lf 5903624713299868942348) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227943) (lf 8781541999571487998020) (lf 3227943) (lf 3227943))) (node (node (lf 1946329101) (lf 1053965468576858140) (lf 1946329101) (lf 1946329101)) (node (lf 125908377182403) (lf 9150612001129799385178) (lf 125908377182403) (lf 125908377182403)) (node (lf 1925227) (lf 7305631310497920057364) (lf 1925227) (lf 1925227)) (lf 3490139))) (node (node (node (lf 1409392645) (lf 5100601355) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 981884780365135924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396716465226540220432) (lf 1103500667773452336) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007251) (lf 7674728328156437577760) (lf 2007251) (lf 2007251))) (node (node (lf 1433739) (lf 125351037157387) (lf 1433739) (lf 1433739)) (node (lf 1369121227842846736) (lf 100061330112566) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610379350219) (lf 7305631303900850290696) (lf 122610379350219) (lf 122610379350219)) (node (lf 3350935) (lf 7453376411968333201450) (lf 3350935) (lf 3350935))) (node (node (lf 12282224791) (lf 1144000075715215388) (lf 12282224791) (lf 12282224791)) (node (lf 1432213954964602910) (lf 1026937269984608340) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15369789635) (lf 6125012663782550487052) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 8191291228506517274698) (lf 3522869) (lf 3522869))) (node (node (lf 4228128799) (lf 9372026939125384740892) (lf 4228128799) (lf 4228128799)) (node (lf 126457193447558) (lf 1117021365481701482) (lf 126457193447558) (lf 126457193447558)) (node (lf 1071985919098699946) (lf 7305793440084505690132) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3359083))) (node (node (node (lf 1105927) (lf 15032811527) (lf 1105927) (lf 1105927)) (node (lf 1333091880732491784) (lf 136347495530548) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14698569923) (lf 1103512763877933126) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 7674638258362913259556) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 131956428824688) (lf 3288604689) (lf 3288604689)) (node (lf 1466515) (lf 1116992771199778870) (lf 1466515) (lf 1466515)) (node (lf 14832853149) (lf 7231916385199915925512) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 8781541988576371720240) (lf 3162383) (lf 3162383))) (node (node (lf 14563844233) (lf 1026906483658948636) (lf 14563844233) (lf 14563844233)) (node (lf 12819308721) (lf 9371972926716181774420) (lf 12819308721) (lf 12819308721)) (node (lf 15369543845) (lf 7674593209172499939340) (lf 15369543845) (lf 15369543845)) (lf 3260743)) (node (node (lf 14966579351) (lf 116553870311464) (lf 14966579351) (lf 14966579351)) (node (lf 1477229061658411016) (lf 9372063014101892137072) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 110620845065368920025317422) (lf 891813891356016662) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3359091))) (node (node (node (lf 221195) (lf 100061329932299) (lf 221195) (lf 221195)) (node (lf 15906250917) (lf 131948912230452) (lf 15906250917) (lf 15906250917)) (node (lf 9002984002601856041108) (lf 5903624711100845686792) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 25233924214) (lf 7305676356389798494246) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812111379) (lf 1117019160485757030) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 9371981917422762115126) (lf 105015777091735) (lf 105015777091735)) (node (lf 140202699612319) (lf 7969876220142187741192) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326231) (lf 999913478834339920) (lf 3326231) (lf 3326231))) (node (node (lf 10671595675) (lf 123155771998236) (lf 10671595675) (lf 10671595675)) (node (lf 14161584323) (lf 1035953265466703958) (lf 14161584323) (lf 14161584323)) (node (lf 16040911015) (lf 7674737324360576057356) (lf 16040911015) (lf 16040911015)) (lf 3178833)) (node (node (lf 1319057) (lf 125351037157416) (lf 1319057) (lf 1319057)) (node (lf 44535388921869) (lf 1103472078054785036) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485263) (lf 7305631313796454940698) (lf 140203773485263) (lf 140203773485263)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p31964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f343d147138f9a1c4a358c7fb0d611c5e3fd87168c731f9c31c47538fca18e235ec7df0c710de63a98378802b1af400a46b98d72005235ac6b500291ace35980148d631ac400a46ad8d5a0052836c0d920c70184831506b838a0a6c19e506980c206ec06d8259007206448314fc380ca3f0a7eec10300c63f72830c1bb20c140ce2139032a01f01b48074f5b80de3d6a7b9c0f51ee50fce04583f2849701b412543f581160fd21fcc08b07f1094e0368252849f01b4127424d80da0932128c06d04a111f632a847c828701ac0a1409d810a02722b1c6530ac5120e32a848288ff195423f447b8caa11ea240c65509011a2632886889e9b021c7a6418d810e06321dfc06f077d0f0603783c0877701bc1dd4f7f87063dfa833c04f1ed941960788fe49e8f01b47a34729856e4022132c72904c9418e8008076a0c301fc07f819102f1417e2a380329ff7036c7fd505d852a037c15f501b838a0194177901a9ef7145c7bd505b8abe0e9a82cc51f08950f0e03783c29ffb1714144474d8f4a1d323b9c74f0ee53f1636987018ff21c0236fcfc50485010603e80d50082023a357c0df01063ff435786dea0af03f409a5055805e0eaa829c08703b64132828c22b1ead412610a82b50dcb01b482440b18dca02c27fec4111ff901e6011801d00f1413e07b84270199413607b904b885203327f7cfef01251bc63e686f0a09315fc1264a358b9e28d2823c0811ffd4116381875aa06701b481950438fc21ee280ad01503d140b61bb902c8e6f1cdc0584fc385323f0a820c0f7207940fe3ad876d8ff61db281ec089054a03321fbc08b07ed3f7e0588fdf026d0fee04583fa945328a451685d9146940ee03682a7019940de0e2807f206d40e6214850a8e470bbc3915037820640d61778ffe8e5b1b3439650338b0a0f02374c6e9016140c60308136a05f162c119502d8b460fb2815c6df016140a6314844aa04f3f1411f47e18ffa1f8431c502580c2095c01d80768e671b34399502381b2096414987229fa706e4810472380c23f9c3d28723047a003c0028fd29fcf018436886fd1fcd1cde39b8240a0431a541a0474b8f9a1d2a80fc6f90e093f6600a80b11fb21ac2397c7a50e5d407610b82888ec71d3c3b14fef9fde02c2370c6e10161400680081e48e0f0854383501b820604d27dcc06d1f714066229846a84c70204131501780c203640de81e5026a405637c8710a0271e143a786dc8db71cbc3d286daa023080c29446bf8d7e1e12807c2a704951c9e3ed87268d871b0c3c64fb9854e3ee2806c8030f331ff43cc47ef8fe21fba373c6e701613e2e3ca87a910111e1e3fe87868e531ca47c582bea01707f41b647ff90021ffc7d5500988560332803c4370a0d177603286e50e4202c42ee8242a00b1fe43945003841e15ac121471f8fd21c7a800c7110d9b1fa43664ffb80ca09647fd4fff80c602c47ef813a9ffb038c0584ffb807201da36ac7fb0da93efe7df82c09ff33d3c3d54fcb8c723f2c3d54feb810201941078feb04ca3fde38e872b8ff61caa39bc7370e3d3fd60fe836e9fe701947f54ff18376064c05880911fdf1b7c3fc86d29fdb035416046bf81621afc37446e38dc602c23aec7e90eb93fae107823e9fd30ddc24783b89fcf01dc00181349fcb013c7b54fe3811610940664fe19fbe02c235bc6b701611be63f486f89fbf1be439bc7e90dc51ade35b86e48d771aec39b46f58ff21bd27e7c063007603647dec07701623ef43644707856601b417e824a8df71f3438346b78d6e1bec09a471b9f9e1c6a7eec1c302693f6e3fc871a8e071fec3814fd98ff61b82357c6af1faf1c340f34fd58df61f343904fd3826a01dc7e8c6f51f9f1fe43644fcd8e1e1bb63fd86ec9f9720043ef4fc98d761c8a7e3c8030f831ff43e04fc58e4602c435d86e69f87083c11e4fc1857e3efe05887311f7b1fe436f4fbb80da0acc7dcc21504951f6603682b3042a0932360c6c10fb13ede32c8fa70d313ed60288f5e9ea319647a84fb38cb219fa363c7ff0d8e1fac33f47478bde1a92362c6c50e8d3ec610f82210c9d3ebe3c686810d871b0c3fa4fa79f4e1ffa7d6c65b0cf93eae32c869a9f531fb439cc7fd0e713e9e36387eb0d013e963388651063a1a227d1c6590d011d0640087409f43114c2364f9f85a63e7611d82f28fc71f8c31c47898fe21e227cdc66d0d491e5e40087969f33081406647d383fa14a23c7c8010f1d0b3e16782c90199113634b86170ffe20043e94445888a02ec2264f97893a3e56228846a9f27006c01783a49f23086410b83309f1f0d241964f6787063d9a7c6c2c10e363e2e3fc87309f131d7c7c3c7cd0df50ef61de8f858aee16043274f83818203140194f818432086c3274f7f80de10b41dd4f7d886e03327bdc4291ef307542814f77882210fa7bac6510cda1a227b9c5171ee310a42254f6f8b3a165c33786889edb01a407780789ed701a403c4f698556183a7b3c08b085a0fca7b2c51d0d213d8e28786909ebb022c1be8f5c9ec3109c282c06f06f60ef2280c505019214027afc06901e201e27aec42507e53d6e21383ba9eb30f8c2d44f578cfe153c7aac7ed0f5b1ff43d64f5387c612ea7a8c67f0d321fac7a7c8010ffd3d3608a818c9e97197c3404f4988b611740194f47843a0ab41294f4588aa12d27a1c43d164d) (ReplayFast.packedGroup 6 0x12f2481c4510f0e11aa0fdc8690fda1f0489a81fb1206020c04085c70b8644ec47e513590d21fb43cc88d9224e304e329869090d307ec7d989029057136c40a807b00fe01f44348335105644d40c38c1309a62ff41a3834509e60264066513d84e20cc289dc8fb227317442d451378a7a16da89ac33709b6061c196912d8c821a4288ec1fd06d5445e3df8774a22b1fd434051118fda1a02886c4df030e134a466c45909a107ee0fd879d0f8a2334886911d0d2223ec3299110a21b07ec3ce87c50b96443447548cd91b222be27191168b63020c04085a88b5f18ec34841fb80fe020c0fd844f0b5e12ec46645af8b5e23642d881fb0c8a1a8c2f485f5224e205403d808300fa020422f88af07ea1352457c6450d4617d42fb86a7099e07640668443064e149487a8d6483f701fc04181fb115e43ec4669115105616bc46c85b1224e205403d84d3030244d4351863b225944d62fb85f5019a07b42218524a26317dc06641fb8caa44b20f6c1fb03da0332896c5af11b2449c894c5c90d21230e096847c8b6301fc04184e909ea23344618455097916be47e88d9224e020c03e80812252233427a88970b5e135426886450d4e1a8c2e685b111f616a4895c7c70efa44b22d8c1d9056e236440a807b010601f404085ff019a44742d88d6501d643d429245af912e44ac45788d909ea44c489a86a30b5e447289ac08300fa18ec32b866d1186240424f86810fda1ddc205839b11d644ce2e18690a263020c04088fb2262173421885a90c161f0c15b87ef0d4e195c33688c31202127c340513186921aa2895c8fd2256195c33689010cfe1fb43bb8897225f020c03e912d887a1022895c8d909ea116426886550d4e1a8c15b84310c1616bc348512980fe020c25d84551185449e03f808309b61384892c8cd21f622ba891c2cd06d9448613885b8a23f05840d9511d86921a4488dc641223309c419551179056445619a8868a2270b343155111a21623aa887c5cd2205443688585c511f5442e041808121f944261a486a70d4a0cac15884370c15441e3f787c2a20b1a7c196510386921a92880c4290886033287fc0830102171c2e088eb11f643f629785aaa1f7114c25d476180ca1d843ae8fc921f31b8c005823ea1ef020c20e87a8a1eb021407380cca1e70dec1dd5043a08615ba878c0eb21df015c04e50ed80b208ca825c1d501ea412a875c063091e1f8c7c4813aa1d3066c04750e7852a0cf2872c6530465438e2a185b6a1c30a5486fc6e721bb1d3419e50db81aa10040218092a1b3035420080430ff9435e27181b6a1ab3b4c76d83d51d9d3b4e1e483cf1da5434e025809c8c430aac310842b0c153d362658f4ca1a3023c849d09303cd433e07790cd80a23daa865c1c905de04d2864c37b2129426e2e1909aa18f1464348505f8a92417a79fcf3f082a107c7954f3f9e7e104c79750c58d26142a861c6550d2143062728690870f0e1c1c2864ea17f06b404e44f18f4613c285ec381074942ee21383c2a173157c02e8f9104651c6e10490250e3608f285bc06b03ba03327ebc6f51fad42d631484488c4f189c34850b38196111a858c2d7066142be381870f03c942b61a380cca1570aa40f0904ca15307847be50a78c1e18342a185bca14b17ac06650a38b8a0a2a850c10502851ca60ee806b0e51427e0f3809121271b543874753886e424a1bcc3790ea53df615b8f7ca13b10cc1e0509b8a7a16f284cc6ef0dad425e2e085bca12b10cc1dd50938d4241d2813c6ef0df2409a815c0df033600fc815509188060242847c03700ed423609b8fd5048542268439088a117109c223508981ce1122843c6230d21421607581af0139420e1bd83a4a10300c41d35057841e0a4482b507f8ca21a4283ec1370dea1baa83dc04b01ca3daa83cc48f027541de3d48fd6a0eb0adc307507388d2048a838c137203e05ea837c2830d21415e7fd86c9200a099a827c55f075140de3819060a0630dec1d3502d86f60ea2815c08f0db6099a132c08104160992813c123093a04da811c1ad0d210e061c0837f0c9d400e03b8fd11fb93fc627281b49fdf03d42234feb88a63fa61ca846a9f9f1a1c2cd48018e3a1cac133430f861e191c18b4265852209923fec07d1fdd1fee03290268e6f019439b45dd854217723fcc0d31fe10ef603783bc8fe306f47e747e9810640b23f3c29f206d1f9603390028fc7106c7f447df837a415a3edc06f209d1f460de90308f9f06f481147cd85323faa03bc06100ed05e603f8178847b019411e409380fa024a04ac07d012905ee03f817a82fb01fc0be408f80fa023a1f4c08307d10ee603383b884870194121423f80ca08fa120c065048104ee031813a826f018c09b413980c604e209ac06302690f9e04183e687d7020c1f5409180fa0242133c08104cd0fb604183ec8f931fc43f147bb8fe21eea3c9c7f10f251d163f887448f5f1fc43d747778ffa1dda359c7e90d651bbe3f486ee8f531fe481546ad8ff21ab23b5c7f90f911d463fc876a8e7f1d4439f479f8f521e7a3cac7a90f291e363d4878c8efb1ea43be47698f521da21bcc7db06f11f163ed87c48f7b1f6c3de477b8fb61dea3b3c7db0ecd1ec63ed87b08d7b200435e47bf90021efa3dbc8010f6d1d3e3a787d08f4f1d3c3d347858e9e1e123d2c7a50f9d1c663d287188f47)) (q (ReplayFast.packedGroup 6 0x95c6724f0380de01a468c856b1a113796296913f0cd23f2a460c8830476235a18bc321062d21f644188d70476212218bc3171e0e01ac037806d1e063bdc6f28e9709121a243378671118221f411d88429e0f031406186890cda1422474c0c5115b02d422343178d0e0c5c06280c300da142474b8317115a030c06285090d0e01bc77f91d31dee15ac78348ad8d0e0c5c06280c30952142406280b5004a005c77f844b0b1e164445688e907520e64776524d89be492e0c381b2a48f1e1c238524389ca0e92920c34906d93af626f86909cb701b40348ccb1d02096c728484184b2095c72d43178cda12a43439241018a030c2818651016a01bc0128017248e0c5c2258ef310823af41d49243076e210a75ec06919d601bc732cef31c170f24774484180d233ac0378ef300d6378402f8025002e096412b8ec91cce09cc13e827f1d7a35cc3488299006e034425f84c1074a3bec7058ee9083210040e187fc862f491c336858f0b2221049228025002e0ea4034884b062e22b4474839919ce095c7314317804a005c1d4823b062d212e037806919d2095c73243178ad601bc036806b00d2478c1db86a1062e21f2420c025002e0ea403788431082213c42583b707323b92924c06f00d233a412c8ec6a48f031405a806f00da01a401280171d1e3a4c665844b0b220ea41e48e8ca48b005c0118232a487163442752418d463bfc8e9c0c5016a474a91fc06d00d60d34187523d898e0fca91dc01d0495439e0df90e6a4730a4c3fd522985ae0cb27e2c0d7038e065c25890911f8a48a291bc209246b0a8411f52339f060f0a918c435078548be2c29194a45b02ec05c86a10c2148ae1be83f2a45303fc0cb817aa44f19d43525225852e035437152239f62092a910c4b102f9487e0e181030275487603181cb0dcd486e1c5864ea43302d4059837d00b600ca90bc299048541c60e18103032241c20f6c1ed23f548567ac92138f8a1e72908c31b06d5483e0358069040605b2906c06d049a00a4066520b8fda1eb42a652098bde481e33986a2a40b11f4241920388b60e9a900c63505cd47fe1cc91fd8a5e15328fdc4e30a4947e633a834d0d4d47de1cb854c9f5347dc3d8854f0c5a18d433f8fa905cd47de39d87f305ce18c433f51f583a6457a8f9c22b05ce1cec39e87b10f1a153c319846ca3e30e6489a44678c66119c2a951ef8efa1eca434c52f10d216928f6c52f0f561efc2d251eb8b9e14d42d25055803641528f4c4a70b25479e1b491e5857218628f1ceef19e20f2477c51e199963a348efc3c91d1d477673e8e910b463a628edc7af0fad47662548688a3af080c1b551c7818202fc04580890c8619bc33691c68e8f19cc3a351d5887a185a8e9c61d08954746014824aa39f080c0b751cd84060dba8e5c39b239318e43c6846aa38f16f42df85c10c1d366e2e686989b1f366c6c781931a5136366c682551b1147162e686a4a387021400c8089005208cc14551c1810a022414482850b9646a28d5c08501120b348d551bf8d1e0a228dec65f0cfd46ee2f187a50dcd46e66cb81931a4146de297854ea36b0f8c25a51b18116021c26e91b0a3670f8c2d551b188b2135a8d7c68f036915d62ba864ea35b1b0430b51ab8b920a228d4c019005208ca362c6c50cfd1fde32f87f6a34f1b1417a47f785ea1a04362c6c50fed4696833836ea34707d41b551a1810a021c27181f70369467e3e48804a33b17a43154d55832e35528cdc2ad043a09327e8cfd102694666153919493e727cc1cb89dea32f020414886e6a32b0854126503f88320ddc1dc903f07d9464e28a8508a323019410486aca31f10741bb856b077146360818fdea317020c20d87a8a313198434c518781e6075406651859dd60f4c77e5183886a0f028c0c62922ff109c22447ff8ffe1faa8bec52f1ead45ee2aa91799eaa19fa8bbc52f0aa545d68af80cd010e0cc2449c3950732224a883d1070b4d45ce30c91718d821fca806d00d096d45be1f985bea2db03d40738d329b630a4c14b8db0a2d700dc1ff8090a2d312c41f346db841e023c36d826282f3070c0818178a2cf03742088fdea2cb083c8b1c5a304cd41ce0239072a2c3168c2f0515f81120abc066515d81fa040c68e515b8d621b2a7efc0631fbd407e0e18179203e04da396c72d04c545661078262a2af01742af8232a2ab017401951538a8a454633b864ea29f02ec05c86a10c194536148820b04cd452e06580bb00f209328a4c1d7021a050a457c42d115d3f860de8fe10271451e2d3833704c20caa8a2c79f10121e743e285d10b4a18b434b514386860b5c1955141a2820dba203c20309c2101a8a0d0ab0a5144fe296854e9d7308ec2eb8eb8a27715bc3db87aaa24f1384348512589c211ea87fc5d10d312406271907e91fb116423d48fb894a164a475c5c10d2123661908688915f0e0c1e141fb83f62362203c5290a460dbc855836a83f722bc0fd89010ca2101c47588978b961a42203c8af03f62404328808300fa1a442e485c5112e23f447d8397080d21a62a687af0f85101e21e8406875b171434843a38746007c1d64407880e445c885482b80ae0df41d2459389ba116423e41fb83f61fb443441fb8f8207ec87f879900fe020c46c91270d2218fc32a882b224907ee0fd867b0b2544d63c387ad0a9a18cc23544bd89d6) (ReplayFast.packedGroup 6 0x212c36f806f00d2343c929927f1a12341c1e8927b19f549fe929806924fe34441e2927b19fd49fe929806907960f1c93d8cfca4fb1ffc7d9527b9b5649ce0ad8528a4a701bc0348ce919da0f2c6754d0f90961b7c4518d0f016a0314224850f248e49148945247816a03142248f0f22514916037806917ea2fc41e38beea473095491c4f0f804a005c32a86530751343e03780691a2e342c1e38d011a1e36ae012801708f20e92687c06900de342c68b83cb1a262fdc78148dfa10e1122451c84b0dbe01a445188df0a26343a46fc8a30dbe01a446f8d0f82c233ba46fc6df1096228c46f80690a1a343c1e28161094e2fb49398ce69a1f228c034928f0dbd22a6687840118ed224e0c39228911b224c44683971151237e4518dab0dbd228e42586df11be228a781c6911ddb031405a8dcf8c46112246fc3c907a60e3c03788df0a26373a46fc06f11bd228e42586df00de009400b88a30a2614340b084a71dda0ea492c8c129ddb496c7744ed59c6e0f3471a4ed39c7a0f3471f4dcf82c23bda451c4a71145324e787835f1da9228e93681611dd9218677485131dd9212e425886111ae0edc45c486190c20c5c36f927b0dbe212c43088a3018a02d403680691926332c67383c519d6112c314858b19ba212412a92451985324e36f816110c1228e1e680c5016a01b401280171146058423b83a9209e162c22588491d26095c73348a387920f3406280b500de228c22588df82c23992451c06f00da21240b08e651d1a18a493f486190c2228a448c8df087a2242451c84b062e238c06280b500da01a445184a31b9e33546498cff078a0e646888ed311a5324e18b88e31146128c1c78c930d053b4e22591d30b163c0c46b4dcf862e238c45184a310960f346e780c5016a01b48278ed308963acc6e2cdc51cf53b4e03692469b9f0f241e680c5016a01b47918ea3089618a46d68ed290970c5c47186df018a02d4037806d00d2212c43088a30946373c6848eab1e360f4c799844b0c5236b476d4dcf80de01a40b08ce924b649f26d5c06f00d20584674484b8dbe373c4308439062e238c03780690046228c251884b1b56368a425c06f00da0584747904f109621226e7c31711c61b7c43088a30946373c0b0927c9b9f031405a8dcf089601bc0348d0900da008c9429247a5062122430c6df025a209419a88609b9f01bc036806900463bcc7548d0702c236926e5c2ef1e2136ae6848da5a50a37146484da380de01b475592531d51324673a83d71ce51b7e037806d00d2009400b86df1b56322c6488dc724be36941d3855f1b8a368a6d2c6df00de01a46458c911b8e0f5c6e4925f180e373c6e54c93a48e1fb2648c06900de1b7c6e5806b19221b7c034806f191601b46d580c5016a112c3148dad1b651b7e36f8c9311d236926d6c259109136961e483cd1b8236b493c8da49b5b01b46d68dc584ae2122649c6df07924a041e783cd1b8a324c6e08dcd1b9f143425392729b8b373c6e28db1804a005c25383a4992701a40358c918a26145c0b642118426084435e4c878cfa1af43f54c81991e0f2c64646df80d232440358c7b190a1b7c63f8167191e0f2c2448c8d0a2e22e236fc069192201ac5f081e302da1b7c2868513094e3234939925e8dbf126c035806918f606f40368c8119222f8406280c300de017c18b88131172142428188e3095a0edc2468493076a116426e88d7090219cc4748c8d01c219f43f687ad1926193c2c482d10d421f846438213053e0bbc36f4c93871e14ac2ab854d11a5320e035806918f606f406280b5089601b4640806f1916017c31491d31906324c6d880df084215ac94983b9001a00447ef52938ebe1d747c386e3001204da12ec73b0e4e0972948c7690fe94a3e0b08ceaa51b1894348528b8b3a166c29d85628c4b18942e5859c8ff301fc3fc52898eda1c72943c29f0e454a162af90eca5074a0c12b825b1d6618a474452839cb239ec12c86291cc14a0601280170caa194c1d48c04a4ff0964762504f804a005c8274e5b9082396a93ec0c5016a01bc2238ef2a4f711dc25652798abe491293bc0b5002e027293ac18f013942660cd90989a8b35146ff81971aa135160cd81911a8949ce92c86908d871a0c3618f96a4e31bd409a526f8ab61a42936c025002e0e92935c6590d2d49a6177829f1fc1499e23984aca4c70ddc1f3518d8ad6178a63ec1c3231931ae26e869098d331a463f8c67032631f2634cc6918d6065c6554c6983360644634523f804a005c2ad83a6a133024484c81229e0f496c674431786423c1c254831691830b341b74317a4c6499c18b806f11820f3477b48c1818a030c0378025002e142491f88c10752496a933c31700de01b41e68e8ea4cb06f43d45263818a030c0368069004a005c9318ccb19de339c28483a9247e2302931c31700de01a41e28ce8a4bf01bc92f9261879a0f4c6df525f80de01a492ecc8b078a322292dc3cd07a63b92460c8c11091496601280170ab60ea2783cf0724b20c5c03780691a2e0f3479c5259a4b22122783c3211e0d49667d29259062e01bc0348025002e23041e583d707a20e9c67d48c18b1a230292cd253062d37961698de4a4af01bc036806924ab333c729ce5304b63a0a929c06f00da01a41e583d7199d395e036806919a6395c12d8e86a4a3127445c524f84aa))) (q (q (ReplayFast.packedGroup 6 0x426218bc6df00d201bc00a8bf10232373418b806900d605b218bc06900de01ac65185170a3e342c2438d08802b031405a8447002908e63248480802b01a40378ce900d6328c4568d090d0e01a40378d070dbe33a40358ca3115a34240b38cbf062e1054245849101c206f407e806d199e238c63d80470cfa1fac10888911026017c309801511a6162c46b887d10920ba411c86b6802b0e5c1c9843f0f0a005218bc06f00d201ac65188ad1a121b7c08c80c50186342c18b8503095a238c22c84dd0cba12041c78c7b8cfa4a441ed48ad890e212e250831711c51b7e03780690dbe212c45692471b4a321463d8161191531ee035806902ce058463d8c7f091e320a642c0c5248e02d46d2844b115a372436f806f00da01ac034805f002e2fb46428ce91996327c673841f0396123c1b991d30c52478c66e856b07721d8c9408c6f210a421a6d2c8ad1b9201bc0348da519d2339c1e28cea9b4b37244568da524914a160378069197b32f466083c5197d49ee1e28cd2a4e731dc1e28c70a4bf337c1e28ce2a48f22b46e4884b0dbe497c939851f24f6491c34884e91dd94a0603e829301aa1ba292fd25f115a3724425806f00d233a46738cbb078a147c675525f915a3724425806f00d2497c5f68ce919ce0f146df8ceaa4bf1b7c27481e310963724456927b1dda497a93dc51924e70584924525f909622b49238690a4a701ac0348ca124a30f14652524980d2497c646524780d205845f04eed8d1e3bb42924e7ba2e2185a6f1c06b00d22f8c65083c5194a36fe28c8f02915b378c425806f1cf636fc4568519248e311c34852478a3201bc0b08c070d2122b606288ad1b7f36fc1e98de3109601bc77981611b8d3b8617787ce9cf736fc1e98de31cf636940378eed1b8d39ee6df83d31b92031405a806f1b9e39926dfcde31b92212c0378ee502c236fa724c7f30d05378e4258dc907920f346f18161079a0f246e486df018a02d4037806d00d639946ee8e8d089249cc3148ec49bc7031405a92811b8223a42248dcd8a3244a26e4c84b11bf005c01283a70ab60e9423a88de8d7f1afc21f4db7841208f26d2c1611095343e4748519248d320694883d891bf3c3c34848a3914633a41ea8ee491470f3c1e38ce69097228c0128021002e212c27184e1074a320409888de991319743404c818042005c098806f00d2320464583d51b7d32061e783c71911212e474884a91bf01bc0348c8f1b920f246e1484b91461b7c274806f004640a464088df1a1e212c6d18db71e660f4c6d28f1a9b6f01bc035925107aa0f5c78c8ded08f2121c44e4d0f89d2237c0348d0f24a20f3c1e58485078e227423c8cfc9a1f01b403580231a1e0f241e68f231d6637cc942848f1cf6095c42148df82b6149a451c6df09d2228c46f8c811b6e378c6e685211a1d37366f184e9090a37326f1c06f00d213a40358d091946121c6e6c521117136de814806f00d636dc6d18dcd07ae37b476c848724a537360378da309d201ac0118f331db637bc1e9841504b20a4c78d9285192214840ad8e4910261fc26dbc06d00d60f3c1e68eb31be649cc77048df818a02d46db8dcd07920f3c93d88de9b9b36dc037806d1b9a3aac1ea92471d39373606280b500de01ac6e68c0d11bd3736451806f1b9a30ec7814dcd9b6e096436f88a31bc64924274924500de37346e45249818a02d4037844b24924a7462d9086a53b492406280b508960f2493d9086a537036c12c82930f523f7c364800300ed4a663648076a49322e41e7806f00da01ac2438ddb1b5a375a6f1cdb700de228c36f806d00d6492477a8de31d2a3b2c939c48f24a70964421524980de1b7c036806b079e377c7479249248b121c4214db780de01ac0348db719d233b45f683c719ce48fc92288e89b6f23a436f8db709d237360ad85229b6f01a46e648a380d2228c6408db71b9b2f847814db7914632046db83c925023c0a6dbc06f00d601a46db836502d932060378c811b9a37241eb8dc69b9b0f3c1e68dcc990301bc0348c811915228e06280b500de01ac03488a3205249cc6748ced17da0f1c3138ce724a6112a939d029018a02d4037806b00d218a422592731dea311c1ea92531dc949ce814806b00d20f241e7927b1dd6494e91f92459eca05ca814c06f24a640a41e78efd879a3bf2814cef51b570f5c77948a38dbe13a406280b500de228c787815b248a148c8148daa9ceb316c1ea8c4c9b5736ac1e683c9079e3c8a6d5cc5907a63132451c8a30d21343e0358069194e123c45c48a386421892425c06f00d601a46848ca3090e22e236fc6df1096228c6878e75079a0f241e78dab24e54a5e91f8690a52b031405a90b49b5736ac793850f1e4549ce6878e750dbe212c4519272a4ff083c3fd527387920f3c93d8f0324e549ee7878c52a4e70f3c1e692731df939d636f884b1146343c0378e7524fe0f541eb8f1924f63bca93fc06f1dea3ccc1e9927b1e353fce14c8ff29ceb343c451806f252a212c36f927f0a2e392406c8c5b00da3aac2878023252e409473a889721d94a5e035806f1bde145c72481bd01b21b3c38981e88e37095c38d52959a1e0f5442586df114649fc287928f00de4a546269086a52b3c3c843528f818a02d422452838572096492b527f818a02d40378f3918ba0f541eb8f1d1e6a36ac46f4d0f9146) (ReplayFast.packedGroup 6 0x1b6c0bc81010dbe1f3c00a481d8d961bb41bcc0b5004a005c04e83a5031e0de2406cf5d0fef164c1d247cf86ca00e403787cf1b4609647fd86cb0e2e49e46488209004a005c116854b074d1f3e08c80c5016a01bc0128017247e11241d283a70c3a16442c9855f0aae3d7418b85b7108620f442b884510a612841f18f2c8e5b3c3c06280b5002e42fc84446db82ce0402108c1cb026905e6080801500de08440b381788423031405a8dcf00de059c73a80c5016a3d94223417982f20f5c1ea8f1882f33c6c1e98f3282031b7c03781011c6a05e41088e2e88af11941d242ed9c7a0f4c723421180de01ac6e880fd00da38941af8e3b03920a7c17790cb21ba1bf20bcc6df002a0404037806d1c4a3fec36886bb0526096406d82be82031b7c00a803900de01b4035821105da05e422b80ab037a06fc6ef8dd71bda376c1e983d71ff609646f48def0d921b2c3438fdb0dda49b42328123001e040411e87f7094e238a22bc0150dbe036401c806f00da115c7548ed904b2418a22bc0150dbe036401c806f00da01ac1e981e70e221b343778077062e1b6c7fd8dd708ae3a7236dc06f00d63b3c6ed8457a09e03f41bcc465024505e624c835f042205e400a837907a61b6c36f83d70e5a03f417684568db701bc0368025002e368c61886db1d391cb6037806b004a005c6068de91bde1b6e34392432519115e06c803900de06f480b81e520da0bbc38882571e121bbc736812308ca413a1bcc2ed0422005436f806f00da01ac7798ea91bda03f41af8dcb202d05e61768211002a1b7c08c806f00d601a40b5816d06f2115c6f68e1302f206f406c90ae88af126c00a83d3104a129c255881d103e1b0c4184379901a005436f80d900be0de41e984570db6209445681c1082a41da22bc06f00da30c422b8e9c8db70a7c1af806f18963c2422bcc830d0e4a321bcc06f00da3aa41bc829f05323c441f2c3271d810de6035806f1bda01b475480d900720bc48128e7304fa09cc6bf86db1d810bc60de80d920010bb610880150dbe0364037806d00d6066c0c882ed1d5237b46bf8e13037a0bc413e82751ce63b04812820905321cb2178c06b00de37b40368ea91db231ec7fd82590e461b247889005064e456476042ed8dbe066c0c7806f016a01ac00b82ed013a34ea176c18f0dbe066c03780b500da005c176809d1ab90bb60de86df01fa063c00a83d311a60f5c0cd80d9007201bc02f92771ade35e46008d810d0e320c9468d6b18f63fec12c87cf0e461b2436582f105da35d437a83270fa2358c0409057113a1ea422b83e50a6e0de2641c025002e31fe23a83a498f701bc149829f05323b341938eba91a7063c03780b5002e02746a248ad8936129c255881d103e20c4228865d102712543ca911489331b7c08c806b00d205aa108c211037a01ac03781c11be21b7c034811911d2144c0b64211818a02d4108844689231be407e87df046a1aca1c8c2a105323b0a18bd28300de495c109c2571cb9084600a86df09221c4410882130d9a00e4037806d00d60c5c6eb8c3101fa409c6df8eaa862f0364034811900d6409418b8dbf02d90c5e0378017004643946144211802a1b7c01c870f0daa10e408c806f00da01ac034805f21ae0c5c406816d0936129c255881d103e20c4228865d0cfa1fcc3f587670f1e0f6424c8395072203f443e86b104223572248c01501b2079c18bc0c3031e008403786df002a084c6a2818d09b6066c18b923f1af20f546c085131dd90c5e0378c010d21084e0c79276802b01bc03486df19d200541098d09062e32fc40984911a0e1464034806f17e23c0a248c06900de01ac65181bd01fa04dc37c8711016a005c070849103cd204e034806f00d6328c36f8ce9002a0c5c65f81bd01fa04dc37c871111d2341c07081e7033631cc070806900de01ac65181bd01fa04dc37e86bb1f0e01b4667805f11a6336445682750876338440982930161234e034806f00d6328c0de80fd026e1bdc395806d199e0a648ac48ad80da01bc0348ccf04f209d46628ce104aa0a4c06f82c090fb066c43e489d8102083c358487d81a6024218bc06f00d2084c0b38d08842701a40378025002e084c2328469074a33ea109c06900de01ac24d811901860084109831718e621f4657818d034605b243ec06900de0464109831718e602d400b809d00d201bc0358ca301fa070c09b86f70dda0c5c639849b0232063c0918045198a05b4141806900de2fc4811431780d201bc0358ca301fa0c5c65781c320fa22b218bc03f00d201bc0358ca301fa030c010818d031e048c37586ef0dea1b5c09b80a1011d084e24d85931139005636f806900de005418b8d07042634241e8887d19f522b601f819702452246377870490fb205c037806917e2046400b869124b2156c9024817804a005c27083a48427126c034806f062e341c00a8ce90dbe031406180b5004a008400b84a70956059c109850d09b6138c685818d074a0fcc04e8caf19f6341463980471f89084e36f806900de005465f831717e202d400b85250d2213a492c8cfb042612460c7819b013a31ca109c6df008e01a403783171a0e03840358ca3037a03f40368ccf00be079c38886ef0df2048c3ef845107220bb417884950f221e543f087f504261a0c40b86b28917066c84f4317862e4a3a1c9c03f01a6)) (q (ReplayFast.packedGroup 6 0x1f466b827518e10ec6150806900be1adc177835f19e5097e00a8069011e1b7c080849906f2187c1d98421075215ac309868702ce4a1415c80fd078a0dcc5f9928d0762162c248825f091e0c5c7c483b884bf00541e2808f093201a4689850d04be2122248c069010201f466d827518ed097e36f8015011e017c12f88f1072e226a1d9cd15078a340a1d8c015011e1b7c080849906f20ea43438167250a06f403482b901fa017c210856b0542205442788ff04be33f40708fdf11ae123c2868d0084bf0a842b5842101fa0dcc02384910f96178c7d987f30e4e097c10486b51f0e0c5c865927c875301b4034927b19990de606280b50d0e18a4312844b0b3a146460942f18a26111a047c2f1011e00541e484990202059c03683791a1e388a1bcc2f1011e00541e484990202059c06280b506f2343c60e86870c52189441e4379811e126468782f1011e00541e486df093204040b380fd018a02d471686871ff6096414986c90dea1dac42b8317219649f47208e3910b6144c350844b1c86184c210918c85e3023c24c80c5016a0bc428c844685e3023c00a83c90dbe126408080c5016a017c17883b10752112c31480c5016a0de42258c39210d0ea606c8025002e144c25383a5037a03f480a83172196324a1bccf0f0e310bc60de80d9011e00541e486df093203f403688e90a26129c1788379062e30d438c8ea486f3036405a80170df21c4493a81e685e3126428981bd0dbe03f400a806d24da356c752819b1fae0c5a047c015079a0f2436f8039093204040b3806d10620ea440b837901b2023c1788ea10d0e0ecc03b928d24f2395a1d9c3cd079201b41d98ea085e303641e483cd1062017c1d882f10d0e1f441d9928d1da11f46812881e876700e407e881c876306f406c80fd1ff6096414986c90d9a1bd47ed87d1076e0ed487c42f1837a03641e483cd106203f402f868724f24a347688ffb04b20a4c36486cd101e1b8c37a83b50fa1023e1e483cd0766023c93c8d7a811f0f341e4806d011e49e4750408f833601f406c803900be0bc403b83b10dee1b5404743b1837a036401c80fd0fbe1f4411b823507620ed47ec43b381fa0ecc06c83cd018a030c0368d5f1aae095c81286c90dea3f6c18b87d1219636141db8d770a1248dc3508d8687671a1c06c83c9079a20c401c80fd03360ecc41280770d961bb40918465095920969468e5687671a1c06c83c9079a20c401c80fd00be0ecc1788ffb103f4a3472f42f183360bc21d9c07d07650de61e483cd007203f4037806d00be3b4c71383791aa601f406892791c360ece10483b3204a0ec48ad437986f249e470d437980da389c01c825704120de21d9c20904ae01f406890250d921bd47ed9191026e0ecc055823e902f1b7c00a810109320ea41e4816700de009400b881718fe3b4a40bc499190612640808687102e13942564817802a0f241e686df016a005c04e8d7b033620921d4c3cd0792059c06280c3004a00841d484db102e138c286818d07e638fc7928e0f1e42123c2589070875312ac25383c9079a20c40b3881f251a00e40368025002e38c47688e8701b20ea4827854b1cbe214e12b902504121b2c38b822c90633c3c628481f894e0f341e4881f057201b412c8e57209e3a8240fc0db007201dc36484a7079a0f240b3806d00be207c93c880f10863a8471f83b50526499240fc0db007201dc3648fdb0dea03f4036926d079a0f247508e3f1cde0a4c3e88209076e08fa408c4630c9d126636f8119241e12623e7c19b0322351a24cc0c5016a111c00a8499079a0f3c1e48f2300da3acc36f8119018a030c45c848f1e82140c2c9904f1b89126600a8499091222e4396c6df0232483a24cc6df023201ac034816d0202005424c86df01fa01a4688841300da01a466a805f06ca0d846728cf90526038c17781c90d6e0c6c4084499802a1b7c06280b5088e03f406180b500d2008400b85171a2e072c20f848f062e1bfc0fb87a7103e13b4257818d1966065c04e8c78820301a40808499205233ac00a83c519ce2fb43e74719a47e031405a8447102e1a42080c10101b2036c0688015079a0f2438c8ec91d8a35a43968e2a8e33031405a90b500de00541e6810101a235cc06c88311da90de60128017074e0de42a586f30e3208b2418c0b5002e07d404e4101802a0f34037806d020220c47328e93204a49e473348318dbe040400a83c9079e031405a806d10623bac6228e8d204a3fec7318ec50c52211613f883da18e112a418c6df0072040403b929524f2396a080c1010932237c81447cf804a005c36dc3a5074e11d493744998932031405a86db00d21b7c08c806b02e10c5e0e58179891e04da080c6c90dea00541e683c9079e1b7c0358eeb1dd2377407e81010a3e2184719848f0fa1040600a83c900da3a341e68ee90da21aec06280b500de01a422591d30c2618a48f18ec5052e09641604015818a02d40378015020205e418b87cf24b61b6c77947cf82f201bc08083170f9e146c62392968f9f05e4037810100d6377c0368e8f0f9e20c419b82ef061e220a418c06f1d8e0d8c77147cf802a01bc0bc806d1b5a3a3a36dc51f088d0c5e36f806b02f201a408c817082f3040400a80c5016a01bc0358025002e0d940bc86db0f9e3b6c6ed83d71db2111c1d385170abe3b7418b92448f9f) (ReplayFast.packedGroup 6 0xcd44bb4e2d82ee38ae1a192289c4f10c43064e23866a26f270dc3351371383e3f6867e9c0344e46f9c65911c537c63f786829bdf1fb43414de3866e05dc1964ddf8faa185a6ecc6610bae1a5a6ebc335135d374e29788d29b9708ac89f4dc9a27e186412a856e86a70d4c1894dc5864207bc1b54bb98ba217645dc4dbf8bb23d426d8c4eb16e936b6196833724f9369689a87ec9b4746146764d87803e08ca6c2c4310c5536063398594909321240b94d5585960a322d6cd550b591ffe3ff86808adb0edc2b645ad8a6a17642d644998ba212626bdc3991f2d35de3c687f51f4535d6269863f0d2135ae2e88fb69ad344e42e88d5f8f8a201c34c4d5d8462158a6adc7ef1f65355e4de811d16cd35563e487c29aa7175c8c44d47839e033269dc5af0d4d345619a896e9a1f018c7f04d03866a2622672c33512e9336e32c8f5699af44443c387c108d618cc2d54cc78d521a9c3398842996719b43534ca98c560ac42c58610994f0ac43064ca58cb2197c5264c9d80ba416a396c4310e59326e06f90e88917034c2454c9980fa4892649c1cb21d53246148902a902b021440a47278b8a1c9a642c1c72441320e06b909098ff03dc8c04c7783aa464a625c103203d23fe01f90e8897b115425e42638536098a3f4c4190fd11f9614e87e48fc7019c3f14853843e214a3b5c4110ed5097e0ed825e90fb00fc43e48ad8642476244ec0e7217d20fe2e191368db715e436d45a983b63d32204c5c5115a10242d4883f010601f42e585c9113a23ba474c437117f0ac4066479d825a12022d4c5c912091026456807f010616a445f84e90b8a1e7425c88cf08121dd47a78c77030e23a4274868f09ea07f448488c5036a198c140869b066e402a204c5a9010620fc347807d08111e762d4883f0d1e020c03e879d0ef6102620488e9087223fc29481fd18ed23fe2d4883f11fe312c45848bf915a16a445f88e898f7191c1954c7985720db263bc3350b8a20b245fc8ad0d1e22fc623c2030a45311619a882c917f16a441f88ff188a311c45f85c31897020c03e843d072a10243bc87891f2e231245fc08300fa10f41ca84090ef21e247cb88be988f126c41f808300fa0e6c20587790f5e1e24238846b05ca119a622c5c5116123fe24d85a9107e12942e2808300fa241c21e84090d061fbc3bc48f18b96171447648e98b8a23722d4c5a90b9623a40418081221644e447b48e9907e020c03e912a8b53172c2d448e38f86235e3f7867e8b5320fc041807d010216a489585aa8f3f07f48fd45a980fe020c04086330a6a14bc0fd867306921a9435385cd0b521f1c3cf84bb11ae235246fc215049520fe2e5883f1129235e27a88ca907f171444c910b0a5e1f0c3d788d3107d0c4616b831091a708ac2a748ad810601f42e585c5115922e63228688915b21b442e8867113b442c3e3877d072e102a3eec77d0fb9226e29791f6911b19cc88148838b9a21861a6922690b70a9c1284857805a006c119485385f2093a427c215049d212e30d91710d0521268508174908710c415885b30c15141e21b81e10d42141a41ec20f242d20c602c8130904b0e6c8bb47cf8f9e3554700481f8cce19743318bd8903b03dc0798526902f09cc198481580d203947be480f84120a7c11e47fd81ca434a3efc0d7082e1ff224cc65909311f461bd8f5a8ed70dd41fe83e68e8b15f4918472d8b660fd213dc27b218e1112109ce5304b2084a304c4e32251181e30380cb0c111c9e13882868e2f175c34c88050e8a1eec17986350add1b7e296913f0bae44ea36dc6430c7a19247d88101854e093205ac7170e39017e32d852d241619fa00bc56b2469005606280b500d6005402f801702020f3c1e68df3088e005c396410180d601a40368ca719360f2c1e38ca5194248fc94a8c9d02021b6c654848524f2326412a88428db701ac0348be31ec5040645c84851095005e035806900be040400a876b0dbe005c0b38c96802f031405a8025002e0f243ef84470db61c9a36fc76b00be005436f87d101b20f3401c806b018a02d40368025002e111c3938dd9074e152c2af88531ba51f46034805f00d62f8c3b58101002a23a43938c830d0e4a3464e806900d601b464d8025002e0e9c2af8c9904aa21223b5c05f002a1dac3e883c91b7e1f7e0358f0f18151f463b5806b00d2017c00a8be3218e48fc6f1476b802a017c6d8872780d6494c1e483cd1bd51c661e28d128c4b068c04e44999f4e1a5a245c03f09150ed6104923880bf126446f805e8753144c1bcc4af0a05097e266818c811f06f406f8fde80bf1264047805f018a02d42238519094e3c0c0348653111a2fba02fc015011e0ea4034825f24be0a4c24c810102ce4a1406f81bd0dbe03f402f862519fa0dcc0238719076a0de40f2889d0d62066c66d820924e609e4663471980d2020403f8cdb19620c9c1b643798dee0de43704625802a023c1d4806904be497c24c810102ce4a1436f80fd078a0a4c06f81bd00d2017c0f48711076a1be4040807f2196335c656832719e5124637e874d21cd0ed6388870d0df21ea41bcc3b5026d097e04784990202059c00a86df00d20de494281bd0d0e189412f928b04fa49cc01f83b383360ec606990d084bf0054034808f0dbe040424c83790c3e0ecc21083a902ce4a140de80fd04be33f407083b10102)))) (q (q (q (ReplayFast.packedGroup 6 0x186a942c5350cd2173c2b7c23b0add4a0e7cd8437196505260a4814f0365484e90985a4a5030f8c202527b870e0f0a93cce5d0aa949de21e8404a4eb02ec28448e38cb6238c8f5527381960ac4937c5030d5145c68b8861aa4db0e3c94552658ba242fa72fc3e11cbd497e1ca91c8a4b30f8c8f5511f82ce447a92bc5cf1779494e2e886650d2d1b1e32c86c721d5492621783f4a48f0e547cb52458fe61ef42b75211868648428b3c4b522ce12ea921d24308d546361f1918d1ea5490e3bd878aa473128c1ca865f247148fe251839524733ebc80c523586360d0c8d1522988a63d4a912c01d00620e928a8c6530a764542910c3951651441e883867ea437197c32d8ace8e2f199438b521785a6197c179520f972e114c5ac520b953648162518a66a3c7128c56551d3978e2efc5bd8bbb076e176479d5193a2a60caa8c8d193094646428c9cb3d09422d628c8c49d16f52bfe32c865f0cb62bfa8c6c4b522cf05dc8b351858a6a173c2d351818cbe197451e5179885e142273dc43d1cf542461f19090a2ef0cb4197808922a5459e2748e74a2b7021c044832ea2b310dc7bc515385ba0b7c01951478106459a73ace75222544ee1a4836aa26f0ac4352512b8a06445621b86a49f9b048c7e681e6a2270d2435350f986fa0fd2875c5d124d543a629a85d9228e462286ec5d10c2d434e0fc836c9ff704b47fd431186860c6c18850d182ee3d4a865c5d107c610f420287dd0c2d235e46b87d6a17f45cc7d950a18b8e304a84cc49b1cf61a02848c45509d6451425a508989d61a5a736c4551cd93d061be83f89e4b12543c9879a998f331c7a04b058cb2197c5824d139e4a3cd41e48d12a10b0cd44d9504f89d62dea3cec4e50f390e2e1c5904ea0fb13ac5b950718c960caa1c5cfab0715418e7aa867ca0b70e5c8114fab8caa17246354de39bc63eaa7e3c5d91ab63f1c8c450578b8e3df2827c3f7084a10c4817c5c9222540ae32c88e31ab540a616b8332a04f0b7c1955023a2f247f27d3cd5b1f8e3e9a760c3991d81407e0c68330a02f11445b7500183520a2a1c5c5c907153fee0fa81b69fc3191c7ebc24b0b113f1621283f69f4f17643308696990f0b4c6434f8f873644d2760cec10f1611aa7c4c46707ed0e2e1c58f7d87ee109421891129e9b34bc2478d36871717241c54f41869231ea796c68f0956311a790c26122853c3e00e900e8ae715cc11d89d09e071edc3f54eed8a5a196c7ab4ee385a619a435e4edb8a6a17642b64ed5899e193a766c5d915293b1633686a29d831ec48fe4df38cb619fa6c2c3892435356e29a85d90b4934ee31f84d28f8f0e942b144c380aa02721c5cd3b0715102e2128524871735d41c582cd08ce0a1c14483f500aa00c404e80b901d6444c8178610871734ec20586530f5e35d42c887c70d22130c1c58ce599ca29b21c5c591071629c4654c33512f10e2e2c5865304c20f84166846707ea32a41c5844701ea0db4191864f0cae19fc3f687c10b5614d453589a7866a25ca3e3c40b134e356c32987af1aea1f1a6adc6530f5e2a5a4d3c40b0ca61ebc6ba83e1134e1a442618dcb066a162c166846707ea32a41c58439088e03d41b683370646193c32b8d5b0fda200c33f89c11b0a26ca6e5c33512b9269e20586530f5e0f844d382cd0d22119c26183f519520e2c21c858b088e03d41b683370646193c32b8d5b0fda200c33f8abb155a36162ec86989ab71ddc1ca8404934f102c3298a550f5f136c3484467884a3612205c2611aea0f8469d8df3134e102c233907f09b6163c5aa90fd066a1f0c4b989170f5e372a233cd750816269c69d8df319ca34ec1308d7507c243f419a87c312f6356c4bc440b934e34ec6f982cd04c235d41f0846720fe136c2638e2b0b1e102c3e3c335133d102e87e83350f861f1c3d7877d081625a44a0896105a616b4228895888cf269c69d8df3059a09846ba83e11d823b141cd8ecd137226ec32c8ed50d021fb43c3847105ca119a76ac49f1309119e34087ed0f5a1e1c233846a9d9b34ec19a8df29d8b0cd44b14ec1a1fa0cd43e187c70f5e1df420587ef12ce3ecc4b44cd786360da24d3cd3b1be635d44d383351351269e69d8df31aea269c19a8970934f34ec6f982611aea0f8466b907f098e38ac2c78335135e252c4d382d30b5a11444c04cd79a7637cc1308d7507c23b0419a89ad135e196466b849f13013b0619a895e9a770d2469d86a7098e39d63238f8e9be73b0473a8a731be629c483f84db14cd37ce1f082611be629b273acd751d8a24e455a8a5b1cea2acc83f84db152d3b2621283f49ceb0e6c32c8e75093e29f273ac3e122221ddc3c38e749d8b0b3413083e121fa1f0c3e387af0efa3b14205c39b104a102c111808d05193b161308a611d8a297c83f84db14a93b161f08df39be643f2760ca5714d23b04552907f09b62a4a760caa7154209841f086590946335e1ca8cd69d4b19d43534e8787363e5273ac471033e102a739c2d722a539be1c1842d07e9273e4e789d713a217648c44d7589be061c6ba4c7b98f61a9a622c32b03b20632436cc4510d939b627584b49ccf1f0c3d791fc9ccb07d41b64e6385a60b9a72fc17721f516b629a86610b5939763c687b29cb719cc2c44e579bb2394e6ad88049c870c4c720c1d7021a063271fc63708d9331e1a48cc69c73) (ReplayFast.packedGroup 6 0x1eb43c3855505ca11ba024c37500921ad2999cfb1049d4cc62c2850490a7214c1e1927b00620c0c127532f8396121c415532d81120ab4066532b81fe06ec0bd5079839641e2994c0f1264f144c9804ca78b66329a992c53d0b711d963c38764a647150c890524b89be07d492551058c8e19140c3910522194c8626f8187223d4c7e1f085b69187139446148d78e960cfa30cc8d70c314c76747848f1d2d4c6e947822304c20a1a481cfa312061fb26e4c52d1006201440387ad0f761b046e442398b9608e42b15319a24209c483851218b8a448236fc6610dbd326e01f8c9a903f13a440f4da78b82369a968c4df25a14a562729294902b078440a48ff81a623fa0c2c4df030923f626e88fca61719c418f930a9fa70a8c7e9526980ca49a235bc0630d6d43860df90e0a527018c9495317837a20aa390c7210d9e01dc002823ea62b0b2c16380cca6270d24165836ca6231eb42aa530f8ce618143525171a2e219fa986c6210d514c2e2558688a61313ec29246c3872a1b0a983c0f520114c0e35282b1226e0cbc089818ca26317d489852f586d2461e1559186a5cb0d441a780cca59b0d3c35282ab20154b26102836ca4bf129c623520f89462d528f4d143068609cc1b64d55813235528e9c0c701921832834c6450c8e045a80bc7030d953ca60fe90d69e4f10942234aefa3c62bba789d04f172d3b362a087c69c3b00cc0c191769c0b33e41e48f129b87299c80c8a84959f17b4567862a9b6b04b48f44daf8b8e4ba26d3c5e70b713376043808906611f1e2e387c695ab2b547864c838116369a5b7c1e106592bfe214850895ab3c9c34a8f28830b06149724acf854a0aac2dc49cf866e3d42171c5c70ca64b542e3865321820b8a2d6c04319050b8e2e386530d2207d417185c7059a0a241b68327036204648c88343066e337401282230b5a2f1c2c58aff0cfa1fb43c389cf0c6e11b453982d315a916b617185c7059a0a241a1833704c2137c0128cdd04462b3c2c58a9b177e2bbc16985ac95a32dbc9648b88959f19647d187ed0fd61e1c7a786990b163b344e7863705a611b456785d915a1369e1be80328a7f0fe429f837d0ac533762e382e306fd1f1e00e80310f8d323e4f8823b16a520ae07e813686ff0b3414642e38b8e194c34881ad1182171c966858b0ca61a440d48e2b035a448c27282e30a7a158c02b882b074a16f41bf832325e9207e20d8f3e85c7171c3298691035238ac0d692cd22460d7c2c584e501360a1c19182e3074a19e41c045ada41e2c9c5dd8b9707c616b2171c6530b8e1a440d681a9259a448c96a858b035e139426f907b0ac614ac29f84ad1c560d7c1a28251066e05b40999191077e369c40f82e31c3a2f1a171d19123a6063c93e8aff1d9a3e8c59e87eb191e0b8c66e86bd08a6114456b4c8f9b8636bc6d08db5191e01240e0825520d9207e8c883370b9a405c5e3881f16b22bbc9078b2715360b4c92f4da79c0a369a80bcf511c3b2bfc33e87ed0f0e405a702ccc91cc2396470e90691c094b362e386530d2206a471581ad035e139496a907b04f20cc4197834725d60b7c0a152c387120fca7cec64d0c964b324e7c68315fe1fb43f587391e9e1d0417389cf1d9a29347ce8aae9d9b3b347a84ecb99da3b2c12c8e94970f02dc961481f903e2e1a8d3c2b70c213b462478c7c99c7338c76883c91db1405e5cc8b5b244240625a6d2bd202e2d32766cecd152d06060c084d299bb19648d38fa285b319dc16c864e998706f47ef484199ba330c4208e5085b30b64981530583be05ca97dc0b90176184266ed2fb19b94c0e16d8032a60310a422352ff856a093294dc06525354bf6317846aa5f7096c12a8ccaa5f32f1c97bc4a316b52d260af81b0967b2cf42758b4899bb3a044208cdca5eb19e432752f38212042c32752f18b8a41fa962c65925894bbe00a8032a5db137c26852eb895a05b2974c65325a94b9e04c81b4a5cb118426951ada35a1cea729ce5324d54b8e802870ca5c3026414452df9dea3bac1e48cec804b171496e82710a7a17142de85b9086237ac04583f3004a42b4197817f019a17b42fe82c7051206a483f859aa5bb194c75e52db8cf6166a856c34521594b660bf832ea5af171496ac4e30d2137ae04c82cb051111362e8844c9bd3128453f4ca19bd632841e68de8a5a7196432f8b08a5a3061c26b52cf8c2a1afa5c3c661170d4b361c69152a5970dec1df51758882110c8ba52c987c62c5a5b6c45308a22db2963c1fd2421283680c8a0c8adb173c2b65013a02610fa6efc7ad1bbd3e2e3318f8b0d2d4b16331866515bd403633184eb08aa403434b52c38176142a960c4ab11b14afe1ac817f0659472e22891caa57b114c22a8b44a26f0d5c89b832aa577139423e52b9830e0cb295bc453256b13ac6f152b3894229da7c5cf8b092d378e3f687eb0f323d3c6f184b68fff19643ff4e499c92153a957c455255d4ac632e865f15ad4abe16986650f910c4633b8310a55b37c43cd52ab8ea21b4a724c7b11c91399e733928e9eab3d5434152a981c6185414b8fbe990f197c64352a78b9a169a952c67d1eab3d548db52a3a1a60332950c0b10f4613b292bc3e31cd92ee65dc925717894a7e169866b0f914a760bb81b2a52f3fe48db51a38642468a94ac12d095211f26afcd5f251f14bc2d3528da3b6)) (q (ReplayFast.packedGroup 6 0xa4c14b8d251a464d9469c428582aa34d2123c21f043a0854142832b06c6087410a828b0b8a1a3c10f8331050a349412382490aca00c4016802900da06dc0c684af27b234cc07b904d1d92474469b8d310856050c69c8d1b0b46123c81f53d9843a085414585cb078a420469653d786be34a29eac1431a354f4e1b28d28a7a30f341e58c6702ca34d2421c4310b66210c1fb84c722514f3e1808d289e1f3c3c7b54389885e0e229e6d34f276f0bf4694527f9fba34727c0c08124fd1a7e69284cb864e3472035c05d17f606e40e081bf037a06ec69b8d2b1a363474214851300d6021c08685090a06452434f84cb060e3e049db473784821cdc7ed800125314f2e0b18d28a793095412c8d2118ce4f1e9e290651a654f161e68c671a5205a49e1c3cb1a694f0669a81691a514efe14980651f7d07160e681c51a6e133468e47238e46346a9decbfb0d214eee12d8d2082a734a40a9815718ce0f3c69a53b9a76a06ec8a48d1ca76f0e0401953b5829e347a9d9c1531a514ec62b5837308420ee22bac57b0ae9363e2e5928a99ff363c67f83cd1e45363e1e283c91a2135066a08d8e8303137c0c04df788aa37da3e3c03104421f1c1d553af837a122409c5383809a3daa9b3c0fd0d6d365e0408d9698c34e0c630521380b604c28b0c29d22c1470e19881d9065546e60759300a14f0c7c18744bf897e4d9a6cac5c923851f3e3e78d949fe302140438ff09bef0f8c90984b49b2f0a6c35b4d93a14e16ea6c4d1b91b1135266a48df7032e365a6a5c1971a9535166a28d92a75b142426d84d6a163022404390b0a757064c0f350458fc64114642425d84ba0b9a9d4c5c920fd4e9e32e9063a0c647f28bbd17704da464a8bbc033031645da9d2c53d005e09c416f912121360cc4218818b07e54e8e044808b213535762e583a11ab94e8614580e90139225e3298896a73f0ca4327539d873647f29cdc15106254e0e1e68c5aa6eb13347bc4c3d81ba036c61e414982922ffa60cca63066a25aa44fc6530ca216720a4c2030292227c32884a31501305e1b6832705111bb612c8c188293126c08c86ed02da305c0a4914926e930961e78c4c968b194c32a83a28293305c0a4889f023a11a448c8b452706197c115917a982f046424d86ed063605d2604c40d23de15520a4c89f023a126c08c86ed02da05d434691490292251244fc89f17ff194432a9190913f126c376868d0ca614a42918bff113e3d6c8648031003e08cc5f383d5184d227e24d81190dda05b434685230caa227c29481df00d6194c31e863b0ca216742cc91010c5218742c482b306d91bb6376849b02321a3432986510d1641ec7b6859d036e302429486290519302632886552416047425189a28ddb1bb45ffc6530caa27b459f822b14c51bb660b8f6d184a054c60480fd262e1bdc376907b17fe00fc0cd81229edb194c7b64c178ca6305c7b6c04f0466085c3458f6d20f60a229ccc6530caa2d444f893978456299a9cac1871c554a8e98a92a2a72703ac9c8c42508914e3e0fe8522a71b09c48a14fcb9f9615329c5c3d507ae31429c4c2a10526310a9c3c6d510f94e160e4882a968b19445a253838ca64e0c53c4b459502194432a8b45023a26229c1c11d13014a5e94b90fea5eb1714953c5430b7115be334856ea20f14d42e79106a50707540e78e7499670d249418cb31f364bd489d50c18a564a9a264c65521810e261c484c907f54e061368330a1030074840537f8bf221829bec43d0c35461e21b9186a51b4a342aa4b6f83b62dba660c0db01be038c6604c97838606ec64b4e3181ba0364718537b80c2036c14880b0857f4d6c12d82be98d719546355379894e120a7e6c0fd037a3f329b9c4db09c606328ffc659204546d68ff84a320c511ee02d847a9dab11548da4dfb9daa0cc212fc5c504e20cbc195864b0226097c2de460d886e18326d3c5431b4d35069b98dfb1a814dde2f390e2a6eb1a340d953738336350269fc19b032234fa9b8c6070c1610dc3534dfd884e0f026a7d2e50d4d350e6a181970322353a6a1cd43033637f26c9cd931a5d36666cc8d229b433d6c00f8f6a9b2b34d46ca81931b414dbe6c881931b39364e6cf81931b2536666c581931b314db66968d4d878e34ba6a0cd4d032235026fdc1971bf547468e880cca6b700ec9ad460d856e183239ac7130e691c8612c8720a6d7094412683031f614da601583a68207040c09b50c389c2430a9b3c42f24554d9610e86e4a6c713b407d9361895e063215fc733057d4d7e33d859ca6bb0bbc09c535b84b601da9acc0f708914d5e05b80c908914d5627084a702ea148c0b6847d0636077c0888142a1f3109487c535380364d4a132cd271a4209946925353805e0e9a954c41725514d464a4891d047626729a7c21d055a092a009c00d00261fea36dc6db2332158a9a6c37d24914c962e19324a697108c2f2534980c6019417b53478b920a1a9a2cb5f094e2ed28cfc2b504a135de228849f1aee11b234dd19f0d354d0e21783f2a68313b40bd87030f41479e2eb913f26721eb419b87d523cd4cfe21e83970c2e476c2a6533d88ce17ac2db533b8f7a201a640cc810cf94ce66a98ff9227d4cde19b9336a6370c6c0fa83669f83038c20a8fc08f8b14bc3d887c52636153a4e7c5d1139e4cde1b682b9217d240e24f8902a66b) (ReplayFast.packedGroup 6 0x446918fc31a4e0a4c06f880e9f8718a49ab480f8022348c7e18d371b8a3f4c03f80091a3a075c0ec8d1b1a563f74177880e9f873f0c0ef8d1a9f87076c68e81e11a56004469182ef2036203e7ea880e9b8b107c7e18d2e901f34ac0088d230046319c8328d210412203c12182550aca349c3148dc50b353f4e0118c670022348c03281b901623e1c9d98d1b1fa634dc0f081db1a56406c68e4fd38046319c9e58d1f0022348c7ee915d03b234ac7e992689fbb008c63381b9026e3f4e24393c090a705a469a40238022348c03281b9004634ac0e981d903c2347c68e8d3701b201fc4298d2f1f8634a41af87d11a4e34b414982591fa300f47de4fc38846106c2eecd390bba34c2429c0231a56076468e807f03a6347c06c81e11a6e077468d915d0022348c0dc841f091e0c5c94d8ed11f0e349c14c86cf1a4a4094422c2731a41008e0088d2303720a7c0118d1b03ae077c0e88d1d1a6e347c03f80d9108a1c340f448458022348c03281b923161ea46988423083e34e469785dd87061d12011c0111a460bbc14f81b9019202dc5fd85dd2036008c09c8d1d1a3e076c06c8ee11a6e1c6c69384871a4218a44228d348bbb004469182ef053e06e406486fd1f0e1d347e4885304ae09646908d271a5218a41b282731a3e34941a080d90102083c41e86930bba15947b48d3890a7004469182ef03724a1c4078fc301b63484692830984e6349a124c2ef1a5505e606f80db0283347c9e58c66818706e40ee81d903c2346c8ae81791a6d01e606d935a804707440e7927f1a350046011801118ce4f3c03c40118186008c0e88d1f01b207746958011018e01dc364900504924f3c01140c38046031c06180bd17f600ec01e8d211a5a0854126824b0cee0c240a0915480474f3401147f1a76e34aa199c5850499008e68d80231a3e074c69581d51a6e073c68e80c70666092c91882e91a723f7437e874d1fa50cce68f81d3039e087c10e83328047319c00880d90fe234e491882151a4200ec03b86c90da21bd435d80231a564174851402383720764011915d026d1fc663388530fe200eca0c8d208fe300443f880d903724f6403b80091fa14f660308011037203643f890031f7a347415181d91a554f361318079818e092c05b80788023098c063824b003a02dc7b5801084c70c6c6944221884234e2008c0c718ce00448ca82511a424f649e68d1a8023319c03081b9018e15fc2c285831a7234bc21080111a3607740eb81d11a56347468f82a300fe03641e486e11a5a1cac110824984964d3c10382631a49088606180bd17f609249ec83090282455469040118afe34e42c28d2f0842319c9f080111a6e07840ea8220a7c3031c12582151a424f366338d2904b6349c1b2835f0443088468f40119a5e123c69c856503720ba409c86ff0ec60ee403a800d00221adc151829d279a34aa918c0c70dc9428e8518d2690a7108420e93e08fe30ba49a78d25053a0204063824b042a348400e8251016e3dac63387f1084248c2110cc67018e2fec42982e90496094400e80310442087c2c285830c9e34bc1e48d2d079e34d423983a490a7319c06c8d2b01922feca0c8d2104b6349c69490a31a72507c697858510a5428e06480c70c3e15fc305919b2145507e0dc82a3084250742478d3703b634748ae807f0d6d50769498d0f0102506e0068d25077215948cd541998ce031c10a922f1a5e0f248ab8d2ca82f4d6c6905415a69e0204692541385d2092a9fec7fb25331ea40029298a463161469740238afe085469080310052008c9188d2f091e122469b8d35086e42a435081e127fa31dc9f180f8a8230a7469c82911a4e15fc9fe540f83ba050a9e6d3cd1a49503614a82a31a4e34e407b842b2075502e9a78d24a81310441ba83e8a32f1594a048d33055a349404082a71a4e0ad469c8063051e032c05c91970f521e94386940b0bc6184c224540b8196031c34986951a6e142428b81e91a3d50261568d2501020a9c69382b51a72018c14780cb018e038c20b86150dd21b843a787030bbe178c2d186930d2a34c469b850b095e133468e915d02f942360e4806305de42343718fff0e3e003c121508d8012002c8465407851e0a9c1548d231a56083c177921f84863f5490f54058dce1d3417490e6a80706f40df93ff9a360c2c69553fd819e03bc63380f31a3e4ff469180b9280634bc9ff824ca80703bc63380f728030f3469953ff806202ec1e153fd837a095c9438d2927f70d7c69553f9891e4f529d6c1e10d4216cc9d6850aa6bb3ed469680f11ed63f949fc8d211a5e09549d88d291a4e1d7c1af8f8726ba34aa9fcc04f1a42095469380ef003e4fd49fbcf5b1a654fd68668d2d27e734a40b493f187a234d29f7c01901663daa9f6c06901de03329f5c3cd079e34cc2898d34a7d30f4c69653e7837e0a543d453dd81020a6c37153dba7b64f949ee814f1a514f960ab8d28a7b705549ed504185260a6469390411a494f8e21586a10a2614229edc14d27c64f6c69953e3882610449f0cd2f27bf3dfc69853dd881e2fec0ba830505f64f6c6998413082e34bc69c857d24f54f6e69a8bfb2766319c0ba830505f60f3c69783871eb54f6612b8d290602348a8aac38122a900d60368bfb26b601dc6908035042a00f401983811a594d9669491d18602346a764c28f0522))) (q (q (ReplayFast.packedGroup 6 0x3340868d1b038601fc03180a701f61b84381817d095e2e1a0a9c16918cd01a66498d2700d2348c0868d1b05de054a649c0171a7201a4691810d1a36070c03f81111a5e029c07d8021004e0044155870b0fca033407b8d33082634a464986b68fcb005c69c81111a5e10ac37dd3c51a650ea68a9833082a7045c0bc80691a46405c0888d2f021a346c01080270022103c20980cd1a6603c48b68c671dc2347a08bc179002e34e40348d23021a346c0e181111a5e03ec017801101960adc1588d2b1a4a0bbc37d901702fa107c20c84af1a6e34c41fd86010a15005e0348d23021a346c0e1807f022234bc053856b0842005c1d48d2702f2054c08b8c6705de4d5c69543a9802e032c0888d2f00d2348c2b5810d1a36070c07d8011054a0aa46928d2b041e501c177909509121f9408b8d371a6a1c7406187031a660ea40be4017822234bc0348d230ad6043468d80fb0042009c0088017019e030c0668d330852109469b90451a61005e0888d2f084201a4691810d1a36070c03f8063014e1b9c7e490c51a4e4f240a980172532319a862c10d1a3601a4691811720d334a4649c2ef27f5045e08890c51a5d04060888d2f021a346c07d8021004e004406780c3019a34cc21484251a6e324c6984069805a01a408b81790202349a08bc17700d2045c0168709202d0b6e21485130a05045e0888d2f021a346c0108027005a00442078421083e104c69c8d371a660ad4983904d04a6033416d80f1022e319c23082fd170d01a60168069056617969db824a80d304340bb9069005a179406181791a66349c807806905b60c4c633836501b2347a2f2c5650af215fc2f281111a5e34e4862c421202f043468d807f0386321607d80a70d6d17960888d2f1a7210840868d1b038601fc03180a701f600bc016801105d2205c693817904964d3c37086e70196349438187a502fa12bc8b783fb1a62168c64285e5218a34da088c10d1a3600bc5fd81110396070c69b8d1d0866405a088c10d1a36458c93f8d231a520bbc695811109970d7c6934111805e1d1405381790222487c2b2926918ce09647c08d25021a346c8b182ef1a564d749df807f09954d7669c802f0c2a4fda9abc2a9055e349c692817904b23e0293fc585243d49a6017801b1ed602ec1dd4285850a34aa088c40f022148c60868d1b0042009c00890ab01ee34ac81d82ef1a45487e01783bea2c704442198d37021a346c20781cb084e34cc06180fb014e10b469880830d6d453e1eb8d34a04b0f4c9988d2c9fab3f5441e5017822604541de4817854e00b4a0947f19ffe1c26174824e8df71c243a682ef20d5054e0bc856b076a4f1c6904111805e0eea086c10d019600bc1dd876a821b0444087802f17f604340a983bd1a5d1b96a008c66821b04343728c6701b6036469393d31a3d1b960618d332796347c06f83ed80d2349a142d3d71a4d04363728d2b021a34a417f93b8821b043421684251a5e34cc1e683cb050a319a086c10d1a3a01fc053840f07da348c03280b10df603ec6988c851a6e10cc3b5c1531a5d1c2e01080270022033c06180cd085634ca372c10d066e043c19643eda79e00b412540a7814e0a3c016824b014e0fb469c82a30fe10fb6053828f005a1b92053c0a3051e03ec017801b0042009c0088d2305420a7c14982991a7234ac6938d25014e03349f68c6722a60c9c68e83ed102e0b3c690914f0c1634dc385846107f634c4812901719091c2e5fd857487db348c14c8d25053e34ac19380a7054234e400883ed1a6e1a849d684610a150fb669182991a4a0a8469c85b31a62167c14f8d2b064e347405780fb005e12c4642870b0ee60fb41bb87451a5d029e69182a11a7210c469884351a5e0ddc21b8d370042410469982991a4a0a4c693829f1a5602a405380fb005e006c0139153064e34742588c850e0a1c2c3b9876b1a5a205c69082090d6600ec8678c66a0830a8469c8011085641028aac1cd27720bfc69550a380620efa84ac2a1091e15ac90f505d882e108420e8d331a5e34c404587da85fb1a4c68f81bd05d2033c0598d27056a004403880f91a520bf4695940d06821d242bf86cd20374654a0b400983921b3403180c327ba349436480090f520a7c691857f233540261e68d2e8b0f2fec1e98d2d07020f346978585077d04d60e4806301860004001803b026a348437c9199079a34bc2c38d391fbb105c15186e298fb34ac0e48d1b037e4ed23d3c3271a491abe24380650106070420a80c300220a4c35786e918fa3f7c0c787a726c63472787d3c1079634ba034c0f7002201a49f78fd31a723dac00f90cf1a5a41946908f0f1a4608247ee8f5b1a5d3f769e58d1f0bba34dc0e08fdd2766346c247935c9fbb0f1c00b8d350e4a05543b18d1b091e4ec2787c0f704c63c3a7e9c2ab20113f0e12a90651a41203e69282070fcf0a748b145dda7823ed49b68249a12a007c7af837b1a5a4fcc69940239f9220f2008c01118ce008c69980b727e900460118d33002234bc06481d387a643cc696414188221772061c0dd01c20502008c0231a6600441e68c668023004468d815500464f0c6994011804634cc1e68c672782008c69984130022348c24480c31a3e4f2c0e781d318ce347469580dd0fcd030e0118d330372038480a80111a464ebc06182488047008c63393cb1a3e) (ReplayFast.packedGroup 6 0x44c68f81790c3a10ac0a98d350d0e112c2cd85130aca15f469b8d2f1b8a0704009848f02ae346a0a9cd2902223d7c0b490cd003e34d469687451a99045e2158011022e348c12c8fc318cd04ee6918117856a15fc9064113822a044c69a411581ea1874215905882274f2c088cc67085604361ea83cf1a5a34bc2be850482030dec3a240a78c3a10ac9ac40a585d20c2c8108d2a8143059c694409f854e1792047c5c5051901a60e0918a804703dc7e94017802a0084008801705564132010c00d00520064015808b1a621064697857d2465005e68f8c671a4e005c2078011019a0084691802305fa01a4880857f0c1d01a620780110a11008e6338017014a02bc46f82bf1a41008600b80a5015a02bc0088ee11a56008488081e90ea61c4c2b2872080431a842078508802f0ad415b8d231dc234aa006c02f022234bc00b8d1d001a103c20f8419022634da006c0171a3a043468d80a701f600840138011001a34dc0808023013e34e408b8437019a01a4699916d20a6347c0478d2680d302840348d1e822734c426683f280d3008c04f8d39022e003469b80690202043468d80a701f6330a04fc00d1a6e008c0348101002e34740888d2f021a346c05380fb0042009c008809f1a4e414c69981131a3e06f41e68c6727da10bc69880831fbd044e011800d1a6e008400b8d1d013e349c8298d33014304449e88d2e813f0444697809f1a4615ac0068d37004601a4080810d1a36029c01080272792004c0de8d1f2796412c37240238202027c69181111a5e043468d80a70226008c08a8d390ad6423469582a9055e349c69293c9278a3fcc69987250ec6463c9d88d311eba34b2011c0cb0202027c691800d1a6e0444697810d1a3603ec05080c302f234cc693923105560a9409d8d391a4a1bf42b58022822b040404f8d23021a346c05380fb056e0ac46958d2503920bbc82341138202027c691800d1a6e005c68e810d1a36029c07d84cd1a62020c08981151a720adc69581c92069045608980171a3a003469b84cd1a6212bc080809f1a460444697810d1a36029c2b5908d207e34ac2d182af1a49044e0658101001a34dc0868d1b01f6028406181791a66349c91882ab054a04ec69c8d250dee1db40894101813e348c0068d37022234bc0868d1b0022122469a8101018605e40348d331a4e032c289923105560a942818d391a4a15ac41e9289022504060888d2f021a346c2448d35001a34dc0108027020206f40e48d1f1a564f2c63381152096500208ac0cb069e31da080c10d1a36027c6918d29020234ac0888d2f091234d41db8115099609640a94115813e348c00b8d1d014e3e043d34101821a346c04f8d23014e03ec17781011a72045c35b41018202043468d80a701f61adc0888d2f013e348c2b585cd001a34dc00b8d1d005e008401380110102020c0fd8d251a6210bc26683fb019a2e1c2da8e5a8203027c691800d1a6e005c68e81111a5e00bc00880cb020202040418d251a620ac426683fb1a72142c2da856b1cb607ea080c10d190a346a04fc09f021a346c08082a71a4e05e41598d2b0392465a04fc101055a349404080a7054e349c0bc810d1a36018c1598d2b03921ea4386809f1a3e07240f44113802e34740888d2f095e13343f48d30813f04041568d250102029c1538d2702f2043468d8063056634ac0e486e90ee60ad469c80cb001a34dc00b8d1d022234bc08984891a6a145404f8f791a6212bc3f4411382020a9c6938179021a346c1598d2b03920ab46928081014e03ec01687f08203005c68e8115005e006c0108027005a2fec125824d0af20b6204fc42f26e901a601080270022033c06180cd085234ca006c02d00d2348c00682b3282601a4691800d0566043468d81cb022234bc24780171a3a029c07d809f1ffe02043d3409f805a0402006c0691a4600b4695809f001a05e469382a7020304042b2824c801b34ac0be81111a5e03ec0868d1b013e41e437f87630df201a469181cb091e005c68e811300c6029c0168fff27ba003469283b9055a159408b82531a720c4c33a8695118d05f60888d2f01f6043468d809f20f21bfc3b186f900d2348c0e5848f00c6029c0be8fff27ba506a0bec0171a3a04545fd81791a4e0a9c9b585650201027e0348d23102e349c0bc82e9021a346c0e5802d049e465c1254069822234bc0c58d390ad6043468d848f002e347405380690102027c692908d064e34aa034c17d1a4e0444697818b1a7215ac03481111a5e043468d80fb054a0aa46928d2b05de3f5483c4069821a346c03490690201062e0be8d27021a346c0e581111a5e123c05380fb05561c2c7ef8117802e3474017811682fb043468d81cb022234bc24780a701f605e40be8c672796347c7ef8081031634921d4c56b2792004a0c5c0171a3a0444697810d1a3603ec1938d2b05de124483c417d82f2043468d81cb022234bc24780171a3a029c0178259002615ac69c8069022f02040418d251a6210c42d9818b07f501a60868d1b014e072c0888d2f091e03ec7ef40138ec2004c1dc4017822234bc0868d1b014e01fc6498d2702f2005c69b841f1da1005e0348d2b004e00843f280171a7205dc0888d2f005e006c35081170832104c6988d330c3a329c1d44117802e34e40348d2b0d42009c6498d27022e008400881790fca)) (q (ReplayFast.packedGroup 6 0x924633825902f2003400880b502860ba439b41398ad6031205ad3c51a6602d4062c0131a7102d605a85650492319c01a806d1a46346c9e28d33052609640bc801108420ea41e780151f02123c69a8d251a6e144c2148f710a12457c3a340b5806a01b469182930492319c12c817900c204e469c856b084207ec9fe406d8492319c05a8d33201202d4699806d019609248128c66816b02d48198d2e816b01b41568d2501020acc69582b51a720a3c01a81790492319c0308421016a031469890f906fa3d742cf9325074e071402e86e71a421cbc8a640c580da0ab469282b51a72168c05a803502f20ae40a980c504c9054e1248c6704b63484062c21522ad02d61248c67079234b2036c06d006a05e41248c6700c200445fd80b51a663f8c698808302a634bc062841904b6004c6908d291a72465438388df06020be418182970aca15e46958d1b0c9e0724371875d0fc60f3c1e48d371a6a34b49f5868724cd054e05a8d3300da004421380cd0056161485d40c5816a34cc036801107c2031469b8429265a033469280131a72168c0a984290492319c9f5844a82a7004c31185bb10a9031605a8d33006a092463383cf002634d469c830d052e0ddc20c808302f209246338061001a0044371875d018a1f8c15f83b8818b0a5c0bc824918ce018487b86c90aca406a061c2091a5102d6061818a806b349c01a80b51a460a9c061c58502a502d605a8d331a4e00d4037801102fa030c20b84111a7234c4155808b0199030e0be8d291a4e00d40378011018634e415580cd06be456a061cd27059203146928299016a34cc061824918ce018411680810dc61c7c41e82e902fa00d4037800d0022091c698808b019a0aa469582ef27a9091e0628d25053202d469980c30492319c030822d01021b9c3979164845b34a4693835f18f905f60628d25041e0a641248c671a5202d469980c31a4e00d4030840f086610b421a8d371a6234e40be8209a2aa072c68d417d81021b9c39787e6818b092463380c504ae0c2469040c5816a34cc0618d27006a01bc16480111a52031481e8309081e10cc21684351a4234dc6988d390412020c91b82a11f9208b43fd40c59a5202d469980c31a4e00d403782c90492319c03080111a4a020414c8ff30e3e3f240be80c5019a103c21986e71a6e08b68aa921d1a350316692808b10a20314698417d9a4a0204061824918ce018415582a91a7234ac63e8fdc818b15dc2be85bf1a72168c42a40b59a4e31fc01ac035216a1bec69740359a5e00d405a8d230df6092463393d31a3e036420780cb018a0304030800d0022004c8268425208234e469b8d310382020c371875d231e098c9fc41398492319c0099400816b0b3434793c51a6602d49a78fb9051502d60068011088a4dcc71540a58f4a178a01acd2f014a09246338011277a09dc13f8d251a42095c6918d2906ca0d7c68f8d2b006a216c123900e814b34bc1248c6728020b2420780cb018a03041248c670022004c314904d084a34e469b8d31014a00f401d8d2d1a42157c13f907f0b39029631480a51a4602d469082731a4a168c3e640b5a46e02d411640a586ee0ccc1dc875b0ebe1cac7c3874b06160ba40be80a50272346a185d00f269e203a052c17d014a0c2c1518d2a866700340088332845b48dc104871d045a1cac2a5859d0fce41fc13b8d24861b07040e58d1f02a2346a164c30d1a4615941a0861f0c520b2469c8d33054215ac69780c3002241741248c6700c20f0c45784331a6234dc04193d71a561a540e688d701610d061868d23058e0fb4699824918ce40242b285970b360c3469183ed1a66004445783c308660d0421a8d38868334dc69884110106030c1248c6700c21734150883f1d8a4f5c6958695039a1b9c3a68341047628d451843c380de0f0c06643ed8aca00440098d390ad634bc21387db078700ac1e1430d8aca46648cd830d1a6618a414585cb0b2d0c362b2830d03150cce694848f23a24fe2186c2a702a50bf67d8824c857f4d949fc42a5852e1b8a124c2a51a663c3c1248d2905fa348c9ef82bf1a4e0a9469993b31a364f2c68f86af10a50bf62c2914b07810afe69490cf1a5a05a415f4249849234da15fc2a527e234ca152c3ed054a03c46d042a59d9205e40098d392766346c9e58d1f0bba34dc21181bd1a5e3d7c247801d00a24a4c69693b106e6348c1dc85650e1250720c5d3c51a5d05f60e581cd27fd054e8518332822710cc81240359a5200d469382a705360204a0180d905d201b400883010226346c69981531a1e365c8ae808720a61f6c7a6415381ee0a9c008840f20ba40ec0108d38806b0a6c1308081280603640368061001a0ae401a825b1a42501410a840f02a634b402e8c83266234c420c8d2e82a70f246e28d2f1a6e161484e40359a4e4edc6958035010e40a201ad40305d205e400682d721ce1d243a686cd1fce00d41868d1a8277216c07b8d33022f34a4089c30305f2161a088cd1b03921c8a086c53d0ac5004e00980f118ce029c693842b0c3a34a408981171a4609641498179021a15942be8d2f022234d4343859d079234b42af8d21041208fc7ed86c926b5044600980f10221043600980f118ce10ac30e8d29021a166c3438d34822f02e42bf82510c1e0c0417e8d1a802710ac008813b014e349c14981171a52) (ReplayFast.packedGroup 6 0x2e4a01ac673006901ae01a8b3d0c8e49f419b832b04e207d45aa91230d8e2d5a01ac6470c8a003a009c49f1d0d004633b801115ce00347d987ed0f0e2b640098acb093e3a1c5604021a64609c42e6832b066e3eda00bc5c525ea0a1c2e691e4802719dc0088ae70cae13242e28aeb20b62b02008c5cb099219dc0068fb30fda1e1c56c8acb248e2b02006c6450c8e19cc006800fa21a4b445b79178801b0044322879d0ce6003c3f687870c8a2df40068b5b24423e52008c67317322df422a8657001e1fac33b8af1153a0b4c35e87ed0f0e004c3d680110fae1de41c78021178a00d45da80170aa900d61c78b29087a185c20285cd07c2168441f8bc0804319cc337802105c62ed2010c6730c7614bc4758bc0802f08ac50f401389ca2ca49238b5a80231fbc007c67316fa19dc57886451e96003624d849f11862d6a005c5c504e216f2004ccad1c12095c701400581be0a92001c6070c1e10c42de4001800a0ba40058d23001a346c000801300063ee469094112815000e12480030002002400940058492000c0008013000a002669380f9052e0312002c00b1a4600040068d1b0026002469580051a4a50446908215013d00160048d2b000a003468d824918ce004c06783271a3a400c01d88448013004c07b8d330016348c002800d1a3609246338001015e02ac06782a3026a34e403b86c9001249c2005cd2900020a7c69582930995001600080051a460a4c14f8284800b000400980b30492319c008800b1a560a54a068d271a66045c01a40038002004c0798ec91a4d00060068013019e09246338001000600148b680171a46044469483611a55000e0108d270492319c12c80031a45001600082490042004c07c80051a62003c0504005801a346c124841d08360012001c0211a4e00041248c6700064eea010c001001e34bc00980b9002203dc82e81411a65005e0078d2f0492319c20a81131a6d003e0068d1b002609242098421083e34cc8b680059a72005c69b4003842a004c05c824d245e15fc1108d2e800300040028d230006002e9db80130172092463382511f76348412d8d2701ee16148048d328007003c00080051a4601ac0068d1b0026033c1248c6700c23ef4001803b0d6e3484174800a800b00040358005001f004c0068d1b037a347c8b681cb1a6e092463383d31a5a4f448648d2e800b003c6938021001a346c00980cf0176092463380610dc63ef494d871f000a08fc1db8565078234ba007c021000201ac0068d1b002603cc68f81bd01ee34cc06780bb0492319c0308fbd007a003a010c0130492319c12c8d2701ee0084699406b810201fc34f4021802602ec1248c6707a6003e69683cd21e634ba000c00d1a36004c06780bb0492319c0308d2b0392000469380f71a66008469182ef0e36003c69040218002349c01080358492319c009813b01ee34cc807821f0b06161a000c0210492319c000825b04b201b469082151a45000600980cf0492319c0068d1b1a56072400092871a450006010824918ce000401d8d210017085400980b9049500060068d1b1a5607241248c6700c2004c0678fbd004234ac0068d1b002602e404080010016349401a8d21042e01b403586c91fb602b446f8d22815b0bbc11e406d802602e41248c6704b2092c691406b8026033c124807718cd00d6010800d1a3634ac1248c6704b600d469182ef107500d6a0a80219a560084691803500fe34740418d310102349400980bb17f6466c69485790cee0be432784cf258500d617480350026033c1248c6700c234cc8b680f71a3e438469340358492045c633402185d2003468d8d2b0392004c06780bb0492319c03092870e3609646908d2701ee34cc007c0210dc61adc38f800f07a6090c69683cd0aca14146974021810209cc692400d8ed64f94006801102864f6c1748013019e02ec1248c6717f60084699916d01ee347c0ba8d2706020bfc18282fb1a4634ac93d8259052606fc2b28736804309248a78c66802701ac6978021002610cc0618d368027004c699806b1a5e09240e98c668043004c699824918ce4fa40358d2f06f601ac69783bb0492319c030803502f201b4691829300d634bc2168d3104b210cc69b918b0e62004c69984351a7218541624013802601ac69780210aca37f2010c0ad1a6234e40358d2f084e00440378021016a457c69285a300da348c107803505260924633825910023fca010c0ad1a62020c09c803500da348c1498179015a34c4041824918ce0184010806b1a5e09642b28f611fa234b209cc021006a01b469182930492319c12c817900c24ff205acd2b084e00440e681bf1a6e347c84e8f730a2e1d1c28440ad80d602867bf8d2e804301ac69780211a7210749ef4021815a34dc01a806d1a460a4c0bc824918ce096405081111a5601ac697806f004242a2056c03500da348c14981790492319c12c80a1022234ac0358d2f00de004420a8423083634cc69c8d31056e3f8a050c00d00220282035c00d002201ac05680b501434f6c0a1406b801a004403582e927aa054c1248c67079e34d40de80a11a3d01ae0368d23278a34cc09c824918ce00d412c829304821c943a7815302f2004c69c83c91a5a0f3c69a871b1a4201ac68f81511a36072c69b84291ee631dc30986930bc5054e0368d23278a34cc09c80350526))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15aa0bec4e502f91b1e0f093e28d8710748b046bd81024dea35bc20326a91abe2e0933c8bbb031c2ee469f8832498a330c3fd2811112e270844a838b18f40e2462d8a1e46e2306c6a10c19189606d8e308c430b349a345ed83224caa1bfc5c906fd179626e88cc840b06ac10245e38b824dda1abc3572605101e25384068bbb0d3c93945bb8b822b3a2dac4270609161e2db85bd086a22fa2c1c233042e46fa2bcc0e721dd15ce07386248ad7034c9d541038386040a2a7c05706fa0e9a283c1cd0d2a46ea01ac03519fe0f3c1e583c719f900d601a850707aa0f4468345079e320f5c67d4035806a3c6a282cf071de50716321864b0389140e159825089db369434144cb8b92132225cc66b076e14b411d857082a7054c54b44b786da0ae430c44a583fe4c4a24bc5ef10c10c560ff9122855b172416682ad06fd0c36171859882a70c340a992c115650c360a98ab3062a13a41868ab10cae19c4336866f148e2ad453e8aa91bb2175c40287bb076e15ca248c6610bae37246ec444b894a11f21fdc4e3228244721f6c4a71185054e18a84e910d621bc0a98ab509ea13ec27c8a7d1516197422a867f0fda1e6425b8177262a0d24197836d04d23e620ccc4e30fa5054e1868ab1062a13a47d987f30d821fb43cc878724fa0cdc0a984e303fa31e430d84390a52126c0cc84a714d90666271831509d20664545924d14fa04646bb419988a63e8425b81192539054e101830d15623ecc49c831509d21fcc360927d066e21ac4378c7906da186c21c815314da066454584f309ee4c520ccc7ed0f321e1c22984b70332128c7d04153861a13842948a5b0936054c558434189c64e3a18aca5b062a080c1a98523068229b218ac20313a2484418a43a986860daa18aca4714b613845368341062a080c26d8a8b156a0c34558923915660c841d4836f14fa2aa4303885b09d63ae21e1c4a31fd50ea633788d886c314b42b74341893612ac55986c314f90c5618a834109562aca1a0c341061a2ac421e8a5a86830d048fc8a4686830c541a085cd0cbe0c3484c8ab086830c3433d92070b350c56101852706921aa411e862106d90c3618a8ab306c20c342708a6d09460d02186c3a9061a126c62343a986820d861b0830d14b64824554865b09c2136c536923f15150d86101830d10d621bc292844108864b9430e86a886bf0e6c7438e5d0a990d4e270925e868317241a090c314d90d0655a8fa30fda1e1c52d83951f2a29f2186ca5b066629b41ca831515660c3454584f5156a240c53e430d866629b452d8395068240643c687f5062a0c345594341862a2acc2518a6d066717248614315862a1644550431594fa296c2c78aa9076e14b433391f70f561edc2b889d104764c2c523430d991229f201ac0351e650c2e08e8470861317446ef91fc860b147c7f742fd869217e47cd42fb86260c5415982fc859319b445642bf8692090e1219112821b170c08642b7a52a12a445c42b58a5618b46cd85b8855b08cc2e4901c854b417c84b426583c21a8413281b5086e061c2854285837a079a132c4df09c6141a131c1bd20d9092e2bf919e849319cc27c86030d45090e1b58369230e1a92120c2410486278a123c3870775090e1ca89f284830e644f9423fa4a63fe48fe423d8ce61a9a116c42507e5088620d84ec843f106c8b4421d80c209641498fbc8413073c0c6420581ce074e029809c838b0e1c1df418b89522f1a0bec17d09c20cd454e417d89c226920bccf13178d054e21e884a828305040a98cb904ae387a0a9c25b04aa32da0a0ce17196a096470a413b8b8a09c414541398f5a1ce4900854e826b04fc16b8352822f17b485240c38736153205ac113016a197432f865701861a9205ac0b50227196432e8b7082230d0c98d40c5a0f6435a05ac0b5018a19745b440f389c214a2062c6030c0a197432f8ad7116a22dc8fc84fb019a081418d913a81870d5456b40b58cba196c5b540af86260ab410e8677049902b697f85b881430b341b4406d9a2e346434a8cf8806b33fc1e98d0880430f8c8a284b88023173c30b400f8b96158a006c06d0c8a191c008800d006a3e8c04f800d0c8a191c0088673001e00d47d187eb1e9e1fb43e0802109ca18ec5c980a122522e52050c6450c8e19cc0078cdd002a195c32190ff0ba20cdc195826104da4a3c5c78d5d1c3a0e7c3ce409f88aa4ad2036c6450c8e004400686570c76027c3f687eb0f8201b419b832b04c21394138912916ee2de42e8928f112e2dca04fc0350d0101b600884e5001a3d3c32b86990b9a18ec991912916ee43fc5bc406b8ba2475201ac49b118500460068fb30fd61e3c31d86470c8a15d42c1806b006a004433b86730cde195c00793230a0201b42c59191095a02845c98b951ad6174419b809f22920cb2050c45509d61ffc24b82ef1d6901b65a892b7171d01ae00886770c8e01b40358337065a0cac8a4934f013f19bc31d86470c8a15d48c884ad1d6e0bbc6fa406d806a2dcc006858b16f217440128b7680d7003433791911f6d00d632b8e0f0ce6003403587990f0e1eb401a806d16d2114c58a839b08de027c5bb882505ca29da04fc6430c8e09c40058e5f066101b601a8451093e00440068647004201b42758b930a5e321c542406d893e3e8c3f5878f08a2195c32387ff092e0bac3f0852f1bc6) (ReplayFast.packedGroup 6 0x2da414340e781ce0a2265bc0eb098532d60b08f28967f12842518b3e9967273419a891e8bef2ac4964405980aa01640db435b86b617dc9134cad94ba054c1f18a8c8d031a043f687870e7238fc1734caba39a0dac29189d10a512dae4e98923866a248a3e6c7cd13e1240e7d187ed0f0e240c80c8b6a815b466c056413f86360d2c09f830e994f49241c54b6989860a221aec67506ba2da23a7c74f171d325e0a2830e992b05bc0b9804d1ebd03ce253820301e5324e05b92749913195422c864e85b3195449c82d8990b1344346864e8f2314240ed84d688fb0a1c3c8828888f711ec23e4c8382a2149263fd1f9086e218263ec2d70686390c7154c79886e2b3a302c6050c0603325fdc34d17f531de19a815298eb4c8c2fd85fd15064b6406643fb83fa46841fd8340916f22dc93e4c678bf617f4066472b8e56438a623c34922263de48914bfb8cea0c6c1214be9a6e21a923dfc7ab0f7e4a3a15fc673057d2f160bf8ab08e470d8c3914b7996f22f141ff83fd1ad92f1677384031ae122a645483fd080631d25bccd731df610047744b7789f6182c3544b6989f61a9a59ec6a722b21a92594c34922b62b861908ae0962b1d1c2cc41eb8692456c1b690d3162a07ac8828aa10d492c561a4915b06da434c0f58aa124de210e3548429205d13d61a4912b2225120627a8842802b00542404765802a1d923f8c0150fe100ce00a8032857f005415f4723802a1c8a2c3c0150b0d2b8600a8cb287f700541fd4243802a090a152c015054907b600a81ec822f005408b4ad7802a3f8a011c01500452b3e00a92a2958300548bb42d9802a0b6255ac0151a9d2ace00a91929563005498a4aa9802a4b92550c01522612a5e00a9186951700547ce4a83802a42b253ec01522e929b600a915294b700548fa4a47802a40f251ac01522bd101e00a840693e7005487a49e3802a42a24e8c0152155263600a9052859f005416740cd802a033249cc0151e9124063e087b8818718cc06148e99f1e444246fc22b1bc923667c78dee91af09c4838800a919b005482f45f98bf24c8a421d1130c7619141a4823d0d5231ec73a84db10861342463ce7b0cf922fe1e48ea08adb14d42b648b98d823f0430b48b789d20d0245ac25517d121be11d871690d73954742825b19a121561e48e4690a70d248914851898231ea422c4db11d520ee25783f2904b172c26448178b962402409c66f0d11203e6f9852d2489202612d8cd483f307e497345d38b8a44b489e42bf8692456c15f443b8ba610ec30b480189ca120a2d2c5a50c2d1ffe1f1902a8fdf1fbc6c447fb931a25fc27589a48fe3021c6a347ef9a92066c0c88d3c8fd31d4c54247e789462d5a3f2c7e51dbe0a7475d47e585220a5c76147e3852e43623ebc5d1167502d632e80b48fa7020403e80831ac912067a4848088c3173c51840338c9e118422f80328f9b127c4fe47bb8826105c2088f308f4f10440584767809e08ca2b8c10b1061154641892130ac50f6e296878b0f621d9c3de855107b6095c2b8431f863e19c48ec479d8cb6441a3cac00b086244823c8c05504651de6393813b021a03a607490ee8533110c315420f841e0a641334549992e32ac0de8c9484df17142a4826f0b711dae1388ffc8ecb02244744761885611223a9ca9d09d629da3a7d07d176916961fe85a48e930d241954737824e06c2398c05107551cbe541849f14e51cae7bf85888e4b136c27984d48e471a948c386a68e4300e406c80768e3f020414886e28e3b020403e8d628e3703640688d508e1709c499243d9893a3e5c3b283d88e1314b48fb470781aa3f7a37dc0ed1fc91ba600c93688dcb0e3c00745bf8a6a15ba2dbc43107e5168612c82408743128c4bd42fb805e007c09842d180ba157c816429f9f26484a14dc0d1211d024e06980928317192c17d4129853e0a6c73e410f821e503a037c2dd00dd044e22a84eb092901be7bf87450c9601bc2e285b6816b197c32c8ae080df02d425384a900de0eec06081290dd2044c1d084550cba126c0c583bf05a2193423283af0b4205f4240838f0b7e4d14355c52f1f9516fe32683af0b162ca42df8bc48b43115432e84eb092a1e443ca87990fc2202493585a11e890e8624d818b077e19341d78b7d0cb20e845b9858b162a2de42dfc43d0e150e8683183971629062e5bb83af0cba11541d08bc082272efc7bf83bb0866179424d83af16f605e40c58b270cc6044a1d0c4eb1025044e22a8f251da902d6374811307763dfc21985e5077e1d1425484a709360ebc5cc8b69172e02d41d085e3107e2e5438385bf19010e862f28b930742162c24c8b9487432e3c38393a6822701bc1dd80c102523dfc21985e5077e1d1425484a70936191c1d783a10d561bec38486fb02262e4c24d864d0e362e5438e858b0dc91c762c587068e3716fc385c49b0cfa32043f9838f0d82120430b85d102f91c26325864d0b6e178c3478b9509020b5c1c785bf2562320237dcf13175d16fe21e8b1a874301bc1dd80c102521d147bf864b07420c8c2df43a1866e01bc7bf83bf077610cc2f284a9094e126c32686e917261bec1d0848102fa3c4c384858b1ad62e52384c6e50e0f2e3c1cb8b1a87430e3c1d086e48df703048a946e9877610cc1df8745240d04a6094812f00651b965c7817916d24e9c5c9456b8376)) (q (ReplayFast.packedGroup 6 0x11c419a80111266197c684493388e2197c33f87ed066a25743f987bd0f0e1de43298933122a258c94289610b9614ec3d7800f12b60e3c70b4d2f88a61f84295800f071e128c2354d2b8406273a684cd0912ad2576238833512ba24ce32f8d0888e334ac499877902a6197c7308d2b040a367c33f80110cf6482c73a853b0dca1fb43c3877708e2067c6978a549a5734ac6c74e87925624be1ca892e9b1f19ec6c74d2b9cc2197c695492f9f2e24ba695c38f0cfe00443f687870ca634242e584a30f5e34aa684c67f0fda1ddc6844e758cfe1fb43bb8d0914b13986008865f0cfe1fb43bb8a4f1a13172c0e24a499a12292272cc3351285353610185269a57293c80c8a5284031ebc10042059cb6272a008c5cb10020044695858b06fe0b3472c849b040a0db419b8e5f0cbe19fc3f587411cc2485a102c579040a353272ccd2b0c424d3c1bf907b1cb20b344208011100220240b3836d1cea397a742c33512c139d634187eb0e820cdc90b858b1cc30cd49a84d2b802220046958e5f866a2522695c0111002372c00888010cbe19fc3f687770b9634ac0e2c43d0cf607126c6c2b91b1710f48b84d2b866a2682008c801148220049598010838b45c415c81c4909706540ce8d8d1b150716146808d24da1032008c65f0cfe200472c85cb0022162c1bf8621059a2a5483d934f04762024850847514ee158c1db81c524a9004652a87f30d821fb43bb85cb0cf62a6421e91d51096173438582b902a60a34008808d152a10341c78d2a9cb339644008e5b866a247272cc801139539562518a6e9c8740644cc430b89f60332100d019061627220f8c1f10402045a71fc91b2032245a0e8c17502e207440a14e31a19a03b40b74e1f8afa3d9c41f4e1d8c3a3d7441f4e17894640624facb81173e2f2c76a8b2a8703171c1c08f930ac5083e7fb820e93df10ac21486a884ef09dc80547bf8426333c12a8ce08e57150c39546018f7e46da2ffc6010bfe03324efc9ed13ea277c76a89ee9c2b17048ce434f869e4c3a707c3e3120125ae671896b08aa25b2705ccc90b3924068f589012509367e8de8f032509338e229845112f92dde06380c906a22dda66fcce31b3e337a1c0c3810ac5382621e895c8003350c9b78000902313fc0c0438187022042702c3950732257a65ed2fb0531215665e82539da60f4c42a40cb8196094a3ebc7d7166533d621b850a99e733cc67a8e0499e73c2467983cf1e192126982884899eb0f541e38cf48c1f02e405d860e9c070f74948867c992f4e841434b5d992e2d741ca83991655325e1cb8399161d2ef664b836697232e445de4dc796a20e545904cd5872e0e645864ccd999a3352313c5290a4603dc3138c69885211223f7c7ef18d136766c48a2e8b0f14f42e1858699ef367467b83c907a63c426cecf0b19e60f347844d919a8a31a41e48d43000236740c98d909b8349846e083c91b8d37e620f84151a0d367e1e983cd1d9d323692e8c8c9b3b36741e48d9e9acb0f4c6b24df5943637be21e89e09a2f3d6c2c44cd19552345a3f7c7ef04ae33426cdc5d113d533de67a83c519ed33b66cd8cec9bdb17042f3872a9b573dfc8c1883e9a034d3c125932499a734046654ca1994236ac6694b3b962e2cec2758b1e99a7494465148a391464b7a666cccd19a60f547504ccd87ae0f446664ced9dea3bf46764d019d1e0f347494003800616e2664cf7f0afa20fa38ccd010e32342a404c809249e332412c8e6090133a244048e589bcb157c01a4cd599aa3a8c1e98eb29bbf0f541e78ee49b8b377c66a473381b60964162c2c50e6601da262c4c50c9d22fe45f8dc482e705cc1b54de3a1aa09646efcea307923aaa6ecc3871f06091a6e2cdc519a537268f691b69b8b33341e28cce917f22fc1e983cd1d3922fe45f8ea899bf337c1e28ce09b6303640f44dab87a60f246f64da58852148a6b8cb81173e13ac5e945058a0a35c47058cea9b37366c67583cb19d1366e1e78daa9b33111401a4d979dfe0f5c6774d8993d20f8c5084d778cc63b6a6b8d25b078a339a6b6c39924f235ea6b2c3c91c2535461ca83d895f7096c69648c78ba2176457d42398946231a00ac0150471353e83d828c9a9b158c324847e88df18cc23740c381864cd200ac2310029352e04480850515352683d8cca9a8f14d42ec856e9a7b19ec2cc4d39806e0ec269bc5cb25b9298e2518a629a6b172c9744d3392d60edc4b94c13a0f6433c1464a638942298a1f6c12d07d920062e584e118250fb60fb84e3036e026c1f684a724062002698c4030d7d34be21e840c9a3f29e419a89808b4f17642d34c7798ee26a23e3c4a71a3d044e3318112860f08543e3410f860e043a696c0611f79087606d821c9a57162c6c74357818e0d5a694c1c7268108860e082209583037c9f347c7803a1f1a024c08300912ace8ad8ac08ccf456c559456d8cce15b2693d17d02a5349623689428757016c1d5435986b22dbc11e4d2386922fa2690c08d0819347e096819919fb3ed435b4905920a442c477417382e633f4a074b8d971a11545d64d1d869208f268dc335122d346610181749a2f4c341b64d0f866a261a684c33512a12db65b6846a99ff0cd44a54cfd82ea04140b94cf98c9a2dba5b4c5c916d21882668cd991a7e352c6fc4b919b622e42283c4230a0d330e16681ea9973) (ReplayFast.packedGroup 6 0xb3408841c580222a4c8a1827102a607146958aa2838b0b343f340098012004454940098022002452b41958b8a449a004c0110012195427091290d222a8c2e28d2b02a500260088fb30fda1ddc32c800902822a8c69581530b8a0714551414189c607f4310912311820cdc193911f116d00260088fb30fe61b0432c8009154634ac0a9872704e20ae400b86190bae2a7a004c93514d22734166862106fe4d3c3fe8203224605041d18327032a0e5400449df866a25a24d7c39b25fa23a24aeca59073629aa49dc5d723a924be32f867f125b1fb41cb931081870e6c0614919873645ea481c4a323e1120e7da815d0905238e14b92ce9103061c6ba8ebd09d219046d6487b935e0cd4553486b99aa371a159c25105660da240ecb871039212e6d285288f7f475493b85cd263d169e19a899c898b084c3df8cc4831719240c54471a28638ac8cd884a873f0c6c05042d989ca3fea008c011246a11c4008839f0a760b2c00790ef098a172c14580890a76003c6ae82d8898b172c1cf853b001e004433b86531f26169c34884c509cd169e18d85a6873f11c433d839e90973904187439f859a166a16cc39f04da0b623f3c31b23991f36101831b06cd1b96850859a8c3719ec8c84245848a000a238c01108e20d0c1b444c585ae131471545a78d2238ac1d481f326e5090e1a68675048511c618d80118022209423880110fce169c30d86530b961a4433d834910d60ae431686a50b9a478c341917315d918b6339859a8c3711c43f3867b15de11c442587e70b4e004469b8aed0b961a0c3f687f30fd61f043608f4f15d62bc493290eb1ad6174415c8295039a16c430b8287067a038c20a82610e9644e4058887b07c62202238c0110b96132400884710fce212c31685cb0cbe194c471861b0d220d2443582b90c32173435286430dca1f32435c86b05191f3633f87ed0f321e1c30c8a190b9a173c35486a509d21f343398a0d13bd186e47184710fce212c309865f0b9619ec94586130cfe1fcc36087ed0eee0e3c30d808d1bea185c2068d9b13c9186e309867f0fe61b042e5828d057237d430d48e38cbe004423887e7109618b433f87ed0f32238c66189f7145a279c50784532319238e00884710fce19ec1718a1a90d706b492047e79a6a0042238c011104a00442e586530cbe1f9c33f92d50fda1ddc2d3886b094611c23f3c5a708e2126c2e580111aaa1f9c1a08c69033111c623885cb0cf6169c945447188e200442e586530cbe19f496a87ed0eee169c435838f0c5a197c33e87ed0f0e3e5480c8b130cbe19f43f684710b961ddc2d381c490d7071458644718022212c2e5865308e218b496a85a70cbe19f43f682d310d60e3c007852b0c96190c29d87e12212197c33e87f30f7a238c2298b5691c72eb45d28d47174521ae32f867d0fda1e1c5b68b5690970094008462d9a6e00422dfc5c325d1169e008867b1b5e0b340f582e288e3004441280111a6a48140088d370cbe34d4100c67d0fda1e1c100438194da4e02100ca6714aa0e546e14011802208044ae83810b4e08040088d1b08e20dfc3fe82cd0ef20e042d382010b160044766824f0cf618b42df8fb30fe60cd43de89751a8e25ca2dfc5bf162118b64298203232116fe2c585c70ca62d845b292f904761ebc5a7905707c621aa2d3c01114c50e06238801104023b343bc838106fe1ff42df858b243619f43f587410fe61ef448b897512e6351c2d345bf866a0e022d3c2cd049e2024420816722460cdc1a4921704762d821c0c4710022080476689c7070224b2100c4a30ef216fc008820108e2162c766824f059a0dfc31087fd04c20cd44a78913129a14d442088090cb6059c33e91230fda0d243e085a712a916fe251820108e224a44e180111d9a0e061bf87fd0701080632f801111c60804902867d0fda1e1c743801108e23b344718201240a0dfc3fe89cb07031884166858b049e2104404816102ce050489183271095080647182011256197c251867d0fda1e1c49742018ef2238c32f84710b8e194c251867d0fda1e1c1c089c5072a08021c0c47111c6128c32f867d0fda1e1c3f987bd02a6162c2e386530702240c2df85cd205e46ac1bf869108863d94316844119a1240e52c924714f50e0623888e300223b34251865f0cfa1fb43e081530b16093c2e386530cf60b341bf86210f5e1ff413088411012059c8918679064637341c090c10c55238e00888e308e23b342c5867b0946081412782cd06fe41ec256880891c711c42c580111d9a093c25188e31276197c33e87ed066a1e1c2e3865312060b34348837f20f6202428d885292072454923891891c70044238865f0cfa1fb419a87eb0e821e1c2c585c70ca61ebc52488e312c20e544814a49922a0e5471f493b8cbe19f419a87eb0e82249c4da88e38476485c1018337224511c62388a49002211c44718e3914dd238e32f801108e2238c52e8e550cfa1fb43c3924714fd24ce3f6879922cd238e23888e3066a24ec169865f0ca619fc3f687870b961ebc697899491c7238c19a84711531238e4d084718ef20044238893312ba363c19a8a3902a60cd432985cb0f5e28fc22983e31a12238c5224d8f929e250432985cb0f5e251c22983e31a12238c4a64d098a76003c1c784a3248649da4aece59147524ce4998471066a2902499c94908e3))) (q (q (ReplayFast.packedGroup 6 0x18462d986108317190c0c540158db613940968014919b359465847199a261c641e688b787a63c7236dc5cb0a8208bc2b1444d8c92357449c40e781ce32e2183c43909d21132098d2f3026109362e386db060e093244cc53d0005085610a80ac91033e941b58151214d210e1a1847188e219dc63e47cb823a27e2392c5d10c010f6e1ed8d7a89e73704646440b89b613cc20587248f3f114424e8ec08c5f10f494643a985ae0d0c9cd83a88c3311141d184ad16ba464479185e39e862f0a13fc27f001105c671881708a6709cc98d40c7818e0324308453181a6427a27bc64105eb0d2495f9137222631e435242ad886610d4354427789fa180c90342378a96167211ac6190ed507ae3178c5a831300c46c341839bd62a0a02cc54b26be004c33d854b00b20b340c481ea80b3004c265861300260b3427b80091cca088c19b8059046a060c54e42358cb23ecc7a8927d0fda1fac21187ad0e721d048db8a1902a62bac16992171cc63bb47ab855526920bd411b8235008e03f429885df0f961be4359932f116223a444c4059859a004c73280090a96365427181fd00b20ab404c8277205e278c3cf44f78a9619ec4408598856b0cd44aa422d84d203320f9c54b26bd004e2a58012827300bc0c6401382720ad40098dca82730ad400984f703e60ad40098843045a197c169800904461b149a485431eae19fc19a85310a661fb43f9881b12ca04e498886c1032a44842fc804712ae17344b4811b1ea2394c85f86170d62073419c841501c61b820f9c1f3056a004c27bc22d0cbe00241118f57066a14bc4b1422d866a25020f9c0090b82210c6d385e30bce09e4166902f04d60ab414c8ad7003e07cc116912309b61ebc27b83271a75210e15a80130012088c7768e84856b004c52a88b7002628e432f80090446210c52e8f570cfe14bc3f581531e9e09c42fc85c52646298410185cd266e0ad2421c01310861fb41998903149d22de009800904463bb452c48438cf63ecc0c48a608027004c19a88430012088c45b83970aaa1ec43f9867f0cbe290245bc00904463bb48c08f570cfe14bc3f681530f5a15541cd819512ba17e4539489b8b9a4c8a440c5e72645004e00482231102210c009889b125e252244dc009044624bc11189450cba06548be894e80270024111889b0026197c33f8f570fda14bc49a489b8012088c009865f1dda226c33f87ed018617e44b9489b923225ea009c943073615543d9878d00262512440c843127e24a432f80090446349c00482231dda17e449b48438012088c4968fb29013007c45b47c58aca16622d2c7ed0fe61f0436085a48b0f4e8c2c345f7816617da283c2a30a0d18c61668b688c5f0f2462940098cf60044004859c8a9b182c9b88431086e191497644ed95620a1a1f6ca0d15250abe138825f18f5002600481418c4205041bf4189831217bc2cc4189a3560b342e4902f053211045548b1482830d241349123250627cc2fa88428223187c354400d95060624197400980120044006814102222ed450f822b178214bc7ab865d16f9060e50f822b178214bc97b8e488223060c088801107d904460888141001a0abc4f589fb14624e743d9878d094626ba157c18303fa04440a0800d001208ac1578b350a5e3d5c32f9211158d0abe0fe84e3055e2d9429791b71f523d5c3d581190c5e1e5c92681b321a22d3a157c39b018613b42aa87ed09361ed433f81990e7e18c421c82e7181204640468f28830704440a0800d0012060c1158335137614bc7ab865d1315060e19a892682230034004801103060fb40068011165a2d7c0048141144a060c5e6854d17a2044415c82af22862be432f8d8a855f2cb45af82af022323e48058ff502222be48de87ed0f321f140bb818724522e823e2c4e303f2447c541819908520d022a6c1fd09c60b34310837f1182448c1cf934f20f60c9c251911f1011060e0088dd682831c9c16687c481371714393813b1aaa021404d861915061e5432588cd030644f2006c01126be2204310889b0b9235540048141002209b413484cb0b920b347d987ed0f5a196433d81f50222448c19b8f510b9a18ac84585990a9a14ac0068fd68a9b4144120854c9103226c0a080110b9222040fa9123066e1d3c93e489b91361f1245bc00b0f2a0fca44dc62104c20b3444d8fb30fda1eb4004872713ca3eac4c68335116e258c6e98914916f3ecc3f687c10cb2267c29790fd20a222da4c6c00911362632506c335133527967d987ed0f5a263419a891d045646dc2aa8963073625d24c6c3350022266a061c7ad018524d64ba8921073608ac988489b91361f1245bc3e31235226e8d582cd0b92080c89183371ea21734315829904ef110454141c589920d0c13b91428013002454e8009038a054c5308011154e080c9088ca520b5065632a8194838b071455c8a61271a1c9c6528d8c8a132dbc284461984e2235c197931908622f12157c2c709c607f413a8f29036a0c9c88e8161202226341a040178b8a09c489091c318ce000a004c0091f661fb4157801714aa1eb444d8152802f0abc00b439f86860e7a00bc1c50e4e0ae41388fb30fe61b0432c8a990c32005c2eb8a94855f0abc3e2c01126bd0abe31082cd0b923ecc3f981c502a61f142e6862b04060db41578347064629f20e2c2cd0e4d00260e280088fcf) (ReplayFast.packedGroup 6 0x9f413c82831d0239f447c86bc8537010414d83b1a19a332a14dc07101ca35640d586d905b5039616d80e51d1a0a6c1d886d90536332c0728e8d00b60b6c6168b651d2a11dc863855b07452d9602088fb0ee7138c213872da062428422446d9a3f6432466943b183ee0b6a14dc0e50ee63a320a3ce99052e3a02072c0e501a2034c14d8cca81cb0b6c0728e95028e37540af8043031e332c1e98e930a3e38840de83b0828f1cb4072c0e51baa0f540a341a1878e3a3a072c1a109123a3c16d8043031e039404886d90e260a140fb8e2081cb100407241a18086063c0d086d9078e16b40488e8f1d2610047488e6f1ece109c16d8041185a211422441a1831e3e1c3898103050a381c0d08e2091ff184c314861d1d023a6414b8fec8e5b052c74a4403886e033216dc72d02be0b6c74680410c1a100c8f0472d85b63a3436ece950dba2db2201d08b1d250b6e020805b0e5a3a3c20182db1d29100e0af8403095a1cb41d18cd30b22111247dc3cf1d1d1dce02d80411ed50b6e1e782da8e5b100c364c05b2105100e2018e930d921b2c74a471f890e0eec2198e968dbb01049c146cb80820f441eb8e8d1996016c7b54147828e332a364c4771d1a100c749860d82be16ce1e98cca880701042018e8d211610840af91e088433a3c20bc3c71d29100e23c8c2d06e3421c22242db9ed6332a14dc1591c4109ee66580611d0201f408082d11d32210495440f782a23752072cf7f1d2101060208e930176039474a83d107963a348798e8e81cb03dc49f80f701763a6407290f31d1903960208e93082e033c1e98ccb01de03940768e811ab2388430a8403202609ea07bc0411d26033c6698e8f01de0394076806708260f147408d591c423a3403e829b0daa03dc74c8297084103de0778e8100ce0104749841301da38840728d5900fa0a6c3698ac11d161b743c28751200a1b5402880cf05b603dc74b83711d220ddc1f4859f0c1a184c7bb437181de3a040768e2101ca356403e8ac11d16033c61683711cfa0a44210c6e1037a0e260aa8dd481ef03b471081c101ed0dc62d98323071215d491642db80823a4c05d83ff1d220df439683f5074e39f42cf855f229a394214dc05104f60ffc748837d19360e9423b8da884f721f40af8da881ef03946ac80ed1c4203bc74080cf02be36a40cd9093193501060678c2d01ee03ac07a80f11d0235647108ccb00fa018416d8e99008201e414d8e5108422e1c765861d06e23a3c8f08b650abe09ec36a859d1cfa23ec1488e9108321b821b8c2db017324fc74c404185b63a640788ccb01ea38840758d5901ee3a0405d80b90d921b2c36687510daa10845c38e950ee636a45d68e9700820404746861d0afa1d14457860b06e23a442cf840108360fa2020cccb00c201f48f088f908ee2b0438f8e8b1cfa2c4c72888ff00812eb66658b871d2a144c30e8444970f0f541e78e8d16fb040474744218382108474b8e9507aa0f3c5b7ce8d21923a3a47fc193064e381a3b9c6cb0d8f1b5447f4421838206fc74b86c71d150b6e078842123c22dbc74a8b7d1d2e108474680f71d0203ac6ac80bb016e0eec16d8f7f06e212bc748841d08020f9c3b986dd21b52df607a8e21038203ac6ac80f11996108c07b8e81052e1084746806123c23dfc86c8e9096df108474680f116db0f546654b61864e39f2210c0f119961f44747842115fb0f3c74a44218fa23a3c21080f71d020a5c0788ccb00c203ac6ac807d01ea38840678afd0dc21b545b08b6591fe36a423b8b1296c301f46658037108234b257ec0f51c4207040df81bb037a3a5c7458e071baa144c8a483551925174e0c385d28db7489436d4aad9aae2ada515c4e126f10c36556830d210926ce27186e4861b26cc5158349061928ae4d99123155a07d484249b3955a26cc84248d78b8a09c498c88d704be331c218860f1ed232e24d9c9b316c22eea001c5c5223209c43258002936728ac5e48b651366194c2e58afc96cb0cd455648998b9609c444c4a2b86920d1451585c504e2000c31e8b6d15fb4b545dd4a2b97ae0d245ec8b6515fa199419b8aad17aa43fc40187ad14551806130860096db4214556455388aa4a7a237c5530f1a11ba515cdd314552d9618d8b6496d3448c0d2c1a522512d961a191d717752d8680582cd09c62d3e44b85948cc7198c2e8908891f73d749c8844521020e8c9a9921911f52c5606c90768dcb1b942cc4b138abe0e8a588c953023a2b4a57ac33513592bbe2669342907720ec0bd421f86ea100410f92ab0121203e32d880e84cb278c0428264958f2c1c02c8af48ce312c4694447186860c6c23843a98ce20c741d48fa48ef300943bc4ab3953e2fa2121c31d04852aa61118008953f009415742a58b220b8a10dc5c104e20b34310876b08fa215c0c4805504363e4415287952479298e31a88d294b303b48664a4998da358c1e68d66947308c45594a258b8e1c2c138861f0511283e118822f25dd084607e821093d7039c89149e580ce020c20c86e2935f0a4c12a8db686b30d648e9499f8bce166211ac349046a0aba4c6c33512a525a61cb91d523b61552096c12d26f10a0e1418f6292bb42048ab493f8afa460a38fc0d50e3d09168cd8245015924d642283f4925f36141f9492d817242ca48cc93908fd240e030806719d123e6747841f1d2d)) (q (ReplayFast.packedGroup 6 0x3a340cf8d591d2a099c0258b6c84cf081c746842f00a636a40d08e0701fe067c6ac8e95008202740c790730dd61c041358e21035a099c1fb84af02f6070c1ea8dd5029a332a135c0531b523a540d08e0701fe41cc377829a84cf30b41d64207985a12fc1d6934c8343068474982d51d2907960cf8d5907c21ff418841a1833e35640208c2d084a104c26381a1031e027400f83ad07e9068620984cf185a01040cf8d5907123a540d081810ffa43c41608cca8343104c26380530b2601040cf8d59084a3a546d48ad70342027487884c3003e3a3400483f508d24bc44bc41a1882630b4020819f1ab20e2474b84251d2a022c1f081a3030a38840e081a107ea0c442cf828f00964bbc135820704de39f413392e303c906861be83830341104e2128e9524563d9c0d0c1a11d190e2604584cd03b62bbc7e285470b8a44847b185ff200d067e74a819f19963dfc47d419f9efe014c2108e8d050a014c6d4819f02410c4674a8e9119960c441eb8e9286230104212844719960104188807927210c4674a82c187aa3a3203ccccb0622394430986290c3a3a044208e9901b60a5c03c86d10d760b02188c041185a157c1c484410c460c4434843898abe017402983a30dd2420449c844b0b390c4622384e10745048620980531b52048407e8dd501fe381c1c48cd306f60efc1889148882710d41c443b186fa1fdc7b342d58796048e7bf8e8e824304841d8838882430e2474980d700a636a401f812119960b54748916b0dae334c377837b0246119403b83bf095a16341d142d582423dfc669412189360e241c78e9301ae014c6d4805102ca38840aa8dd509163a3c0908e9106fa00fc22b8fcc8243104c03180d7007e01f41ff837701220e4c36b86d30dde1be4359875102424c5c16a83e9091a124c29c91c88917059471081551baa06f474980531b523dfc74883ff09150e2674980531b5200fc0208e8d07a616b466586d70dde0f4474a83891fca04841728e508713014c6d480fd07110ec674a8e9300820f5c1d8456b829a375223bc1651c4111ce1e28e8c886b0104866406f86f612b4239806f0c9d0c162128137060a38821dec42506090b466d08e8e8557100424541b38082422c980931c832f4c5c6ea41379d1e10940208c2d032e06cc66593290892111c74b8137050735640ddc6090ff906ce0298da900e203640d986cf0e2606ec0c7819b1ab243c48f041bb884a0104223851303ce070474b41b380a636a4038842500821c848f0844906fa32743148840832f3a3c0f180531b52381c07f81910376065c0d9870f0e0605ec14191e08367078c7478197199603640298da91c0e06ec0c881e6832f381c212805300824ca42238e970a32065c6ac804b0366027214dc0531b521c1483041e585560794740428586fa01444064283895e3d720f2c0df03c904de2128041050a388428f81cf0fe23a541478283039637540a6813685073a5403e84250116014c020828301a203546658e810046291c1e38e8d06fa3d7487c8593264a1cc2141c485083e019c14192a0850b01f420f806700a636a402081c101a6066c83b81e7051e1c4456b86f903ae3754247882a832f014c6d48197050a3a5428f8e210ad640dc387428580a636a407f841f090a34a4141c4af1eba0f1c746421f9baa03f418b4105890a123c1c48e9480ef010408290cd1d2604141bd8f7f1d2206ac1dd84331d2e020c3a28e992596159466580dd00a636a401c806105a20a0c2838f771d161e0c3c086cd0daa01dc4208285043e3562142c0531b5221f41b18e20850704141688e9306f63dfc74881ab0e8a3a6496583bb0492032402083a30b0e00442c687d6843f0dec02b83a483570ffc1d280571ab1042e74980fb199504167498e8d020a042c2d981b91d1a3a4c0298da91efe3a44041841107fa0594710815501c2122c6ea8d5900c61ff40c784e3050a41dc984870f0e2a1db43c28661087e167c2ea861323a63a62085c1051d1a3a4c08581a787a60594665410b820a3a347498e210b663dfc1c48e8d1d263a441fe8411010603840298da90082018c0de848b1ab202143fe818f050a41dc3878715051e1db43c280cd0cc210fc21a85d51d3104167468e9301270f4474a405380a63a3404986dc81cb041c418405380a63a3c0498e9507960f3c2ad8e9280a7041423c805301ca484a082c10b1d26041474780931d2a3ed409bc3cf1995042e0828e8f012604261e58e94820b024c74a81050d963a4a082c42700b6010439640fb87ae3a52072c0e5034e3562072c37b020a37540838e070386042c08480fb01263a54616871f026e1be4388856b1c42056466583d71d26109c1de409381ca024c74684770d91024e16d815f1996069c6ac860d1d26147c2898e211d2e07040d58e911b6200dc200870f0daa024a0e9c193043d06ae7bf80e4834f010402981d281cb014c0728e8d08ee0a7a072c15f23be332a029c0531d1a069c74983d3199603940af8e9481cb0b6c0728d59034e06ac271849b0a51069e02982db09c6010461681a723c2421c8bf41a785b6010461681a7084e182422441a79d1e014c746815f082d014e0728d59035638840d38e070376014c0c782db00820a6c3b982830ab73ed466542839d1e30b406c81e70e221c4c36682831ca201e41e78e811d2a0a048634283985a) (ReplayFast.packedGroup 6 0x123c2448e971d2a075428a8cd3076e3dcc7bd8aff0c2612bc349811502461a7c74c80a50ee101260038e2100820272011ce8f00463a348f080071c42059420b40239baa008c7498e8f000e388402080491ab201c4665809d1d2e072c04280d5219e3a0204ec517260102160038e2100e2332c0b28e950912014c6d480fd00963a4420c8067010601044158fdf0df2433c0918e81089232642158e9880e32bf406880531b5203f40258e910832001c71080830082147c222930103663a5c0e581231fbd01266ea80231d263a3c0038e21185a43c40d68fb519960f3c74a851f06e1008e0258e911d1e001c71083ff07fa356474680570af215cc0c78e070046037466581650211008e0e180531b5203f474780071c42012c74880230dee1be438189e502f60a3c2588e9703aa27cc21b8e99052e0a740d08e808047070c21c80531b523a3c0038e21105612240f28e94800f014c6d48041000e07040118e93024203846ac80491d1a43bc0c781e70e221be40388e8f010a087a038c0231d2604846ac80491d1a010403890ef00ae012c748837b035620941d34071804604846ac807100c23522038c00700463a4c070804b1d22106c0e0808300a636a4038819d20ed01c60248e8d00e2375404281011d320a5c04e8e80810b008c7498e8f19a60f2c13340718046001c74980e1038201c4740809d1d3240540298da901fa01247468085000d027601181211ab20a740d04071800e008c74980e100963a4420d81c10106238c0388e98810b0c5c5be407180a636a407e80491d1a001c0118e9301c207040f481010e223a3c37c83168093008c0908d591d260f4c6a4402381723a3400381c100963a440298da900460aac6ac40238092008c05c80070382012c74880531b520214747813713ca1be40384085808230b47ad801f084e373c84592d5013901c68f08155020a065a024c04b1d2202e4746800700a636a40208e950092381c04380d303ae0f1c7478427019a24b474a80b91d1a012c74880531b52001c0248e0707aa332c0698071095e39040f180c480e33a540298da900963a4400380b91d1a0124703841b07aa332c1ba8041185a034c04282210f420f1c3b68070810b30b424291491d1e109c7ad83c1070a39ca038c3e71d1e1004213908b05061122024c0ff032212c483988910bd9008e02080230092332c1688105000d012603880b9185a478421383c10afa160474c824705460a7474583231cf9008e05c81471baa008c8f0828f0082109c7ad83c1005642dc745857d05463a62011c1471baa014c6d4802301fe07847034023828e37541038e8120ce394405480a301723a3400381c100963a440298da90082008c73e8129053a082c7458e9900921ca43898087010a34fc0f34023828e37541038e81051e02e4746808900463a641518e8b03ba1f6c74783c704cf055474a402380963a44003841b00a636a401181d71c0e0644338420780820a5414882971d1639f474c80890e51051e0298da9262e1be438880a3000e07040f441238c5218740a340b983c6014c05c8fb502d502e67da81231c0e07840258e911f6a332c03080b9000e106c0e08083162907860eb8175810e010414780cd08563a64151829d16c23a2a091cccb01b2014c6d480b900963a4400381c1096242bc2f640b980a636a40c7819b21e23562003c04b1d22001c20c8e8f083a02e2069c05303c605ba003c1231d2e001c1038e92800f001c74c81231d2a2e1c66580d31f6a3a32069c0071d32048c74a83c7127e3a3a003c1e11ab2014c6d480d3000e3a340ba8e8b054606fc74b804b1d22020c8648e8f00ce1b1c37041e1800e3a340ba8e8b05463a5c0208c2d21923a3c03381e11d2610a46e78f63088d07860df804b1d22020c02080e120ee063c877400782463a540258e9100a636a423483d51996078400381a708020e4a0f0c04b1d22020c0918e9502ea3a2c0df82a307aa332c0298da920f635640698401270e1b820bac12303c6014c0ba80531b52048c74a826b1d1a11a474b804b1d2201040f08e99102a278c6ac808708020e4c07f8e0683c3014c6d4826b1d1a011c74b81e10082099c2148a351cfa078c0258e91053a09bc4e88087010a381c0d88d411ab2202c20087f884df012c7488e7d0b46014c6d48041185a3a048328e51041632446ac844703761122135c2670ab6099c0918e95079e1f44747426782463a54749826707ae332a133c121034d081e74a83d107962dba091ce970246081c09081a719a5081e74b8041264d069e83d8d58834309d473e412180a636a40cd8120826f034c06c8d491ab1048e21983bb003e01040918e93219204da0cfc7910a0104de74680411ed616ca091c43305e1012e7bf81231ab2068471080531b52066c09081370095048e0d38e930246067c23941a7834238840258041185a109409b83831ece4e4c49a908a8343012c1de81a11d2503de0298da901fa03da0d0c19f1d1a069c025419f8096014c6d4819f1ab23dfc0d08121033638840f2c16519a506860258f7f0609067e02b8041013a0df41d288250a9d012e029819f1ab2099c025826b03420ec474641a183ca063c1358383085a068470382071d2e071c0298da901fe3a5483986eb0e0220ea135ce951d1e099c02983c71d1a0a1416a8e9284cf0f841884207840e)))) (q (q (q (ReplayFast.packedGroup 6 0x394a069d35f012a054c062c349153d02562cf80b9195a031455c8659012a29bc54684530cfe1fb43cc84b501a313ac53f40c5812a29bc05c8a8d08a6459c53f879b093e37c205cd35f1532136c44b40af8a7a002c1178231274a0fc497740a984d20d1419740a5a71a054a04ac0951531028e2e6870a813f408c0a940959bd20254546809f0022138432a86910ac2129c47e409f812a2a34551809f1b6a004a04fcaa30d061fb43d68095151a29748fb852b0a5a2aac33b82d71911025604a8ab910022a8c7d1805905ae027c53f4095812a29fc22a84e10caa028c55192ad095e44cc65691668147002411180130d063d543f681530f5a4dfc89f8aaa812b21cc4008aa300b219d41ae8c7f069a4b345674093a71a0162043c3b713110216044808b0b8a16f203cc9510bae2532020c041145101367b5801b009a01dea07816e80db33cc0368ad507923ce434a8f3a80df0d9c5de8145015d012e03c806f15960214647804b059a172403b8287269e01c2025c9f11596299c0428b53010e2d44296806f0096234c33687ab0f6e0d248e28360810f2b2c0428c8f00de0c8400386db049d021603780850b1a2d42042cb0d00de02145ab8445087a152c66a83a306423ba2042c58f00dd01de03b8079875201ba03bcacb191e213c03780718642001a037c06f00ee2d42037cb5913e22c340378acb14ce01c45ad865f0cfe1fcc19a87bd0d8225bc0128b551a8e2d4c2c5806b16ad01c6533807100ee2d440128d1480ef01bc02c8b5880e32d645aa8a6700e2191c339874916a609843ce8b5719863452038c06f16b20d2402c8b51112e229c88986a5086e01c427f84c115620cbc1b681ff0ec901c60378b5906921a942e69113086e2b2c32f8c471ef212dc5ab406f96b24e345aa806f068638ac533833512de2da4329939916a2330c2978cdb16b501be5aa82e9114222945ab806f16b63ecc93285d10fe6394c7a886c1039a0a5430b841501c6437a037c8a710c20d3463f867514ce0cd44b782d7226e348c1ac8ace80a7137c2e9404b96a62d6c45088a516ae175c0258b591dda3d4472b8fb3217e203c0e687f30526095445c404b93e24e5c5a991e70dbe0c746478aca809309443399222808b172c14540418bae1744513402396f227a411d8ac4800f0124749802300823a340228ccb000e38841ea85b51d2901260208e8d008a16ca020c0451996008c3e88e9301f6008c1bd804107761d1496580071c42054401184331d2e011466587d11d26037474c840f0aca014c6d4803900c2012c74880831baa072c03780491d02185414b85071a5a3a2c4208327217101be0e580451996037474c806100963a440418e7d23ba0a7490e86e10f4a1db49a585df09d610f41f540499d32008c2198e971baa072c0228ccb01ba15940298da9007201840038e2100963a4404183631d160a8c283843d04ea1f7c6ac404180920104749802302023a641bd80451996001c710804b1d2230b496583bb0b0215dc21983d71d2e3a5403780f70b1a12a4816815100ae37546ac81cb228e09ec15183631d1501260208045004601dc253810a808301140118041084e422c03c8448808b10d474680451d26024c0038476808b001c71081651f6a001c710856b1d2a3a340208fe51ca2069c0298da901fa018c234804b1d220dd402380071c42020c2008049073a01c435c86b10d6a1aec37b86f1265e049474b822b008901c60258e9106ea10040298da908d2011c024839d01fa001c7108229044e049437586f30dea1aec99788ff1ee63a5a024c0531b5203f4031846900963a441ba8047000e388404187590eaa1d5c35d86f50d5a1bc499781251d2e0894022c8ff1ee5008e0038e21004605440228ccb15fa3a3a022c0071c420534011ce8f000e38846ea8049004612240b28e948047012401180531b5237540258e911d1e001c71080710dee1db436a869f008a3a5c2588e07010a063c0d18d59007e0252042c0071c42073c0e580531b5203f40258e910832020c0b28e95078e0f2c7468e93219e43c40ba8e810e0e3562022ce8f00963a441bb84191baa008c04283b900e21bdc3b683e90a6a167c34f84af0dfa1d3436a8565000e388402081d5008a1d9473e808701463a2c0528e07204e0632052c5cd00963a44259906b0cd20bac82140a3886e1a848d34087831e021c6258e06810f063c0038e2100a636a404381a3152e3564740803f01aa0242022ce8f00963a441bb84191baa008c04283b900e21bdc3b683e90a6a1a7c37e874d0092014c6d480fd00ce020c0208e9923ba176c2b485cf0bb23f9472880450d6208340518e07038612cc3f08743000e388402080a5066e296c1a182f308520d248178b08814b0cfc74540a3864e3a2c0e4833e80e3012c7488e8f1baa008c1bb84190092014c6d480fd00ce020c020831702064e1474b8e071d163f94728804500e20fa43b786b304162d82038c041010e278c0258070810b014c6d480fd00963a441bb841900821d6c3af876d1f0e0fa418b8103270a3a5c7038e8b010e278c038c32723b9012603880531b52332c0118dd501fa012c7488e8f06ee10640038e210106334c1e78e95022a3a640248e9703960c5c37b86ff0eda1d8c1f483b923ba176c7ef80db01a23a0413a8d5880e3008c6ea804b1d223a3c20c80071c42) (ReplayFast.packedGroup 6 0x3540118027040600743098cbf1a1634346828d07199e041429f8f4101c20194150827304fa33ec639871d1a61035e043858b0b8e031c31580d50406009c8fd80230c26020c06b8cbf1a1634346838ccf020a038403282a10d7e0ffc1fe8c7301d233ea06bc01d0b2201446ce80870b16171c063862b01aa008c01380d70e323ab42af82571ced035e10180c7010e162c2e3862b01aa00742c880511b3a039406f802723f60c34011810501ad03961298e250abe095c70c40df9d5e3cdc12b83d31cf2157c78f40d78b22367403a802b0b16171c31580d501ae0a84151829d117e3a6c73f855f0aae3e4c13a83270aa21fba06bc06115a2020c30980690dce02c43bf87a50f46037c25884eb0d8617841f18b0f167610fc1ec86a907ca2332063c5910b16014418680870046009c101801d08723f1431480ab018e01840728ed71dba3b7c0418d9d020a035c8cd8e83042608ec150855f1d8e1b8c86a81570df205846ed82111b65035e76f8ebb0b46035a072c0c700c2080c0118629015600747e280510b161644013861301ca39147258e4d01063674082829704b609643738e191c4a1e943ec919b1c7638a434a86c281cb031c00e8fc500a2162c2c8802701f23cbc6ce825b04b239dc75680e51ded03e606380610406008c31480ab003a3f1421c80870b2201442c5830d020a03e4798829701f63a9c12c89f910b228bc4f4839507b202c42ec84f081f7466c75f86bd0e2636c207cc0611b3a096c12c80fb1cf23abc77c80e58636213a06fcba70bb213ba063c203004618a4055801d1f8a10e402880870b1616440138cbf1a1634346828ce1020a0a5c04180d71b12168c66c919b098a333c2af806519f641dc0c780c681af2ccc5b1839507b22b42055c0f9197e037c6704051804e080c02880d701ca187431480b3015603e606d80d91c5d02ce059841b08463cc2059cf2f083a3cf2055c6530022035c07281090c520144030858b004e080c05580b31c963ab476e87d91e2a06fc56080f88157194c00880d701ca04240288203004e157c30e8629020600f430980ff015604143998edc821301f4041807f1afa384465b81a920dd03fe10e80ff05423b7a082c2030b8e194c0e081c7039637fc6e892d51c8103fe03087a9043a1c346d88e2e8167080c01380110abe014406b80e50c3a18a42ac8023010e162c2c885c70ca603fc8cd9195109e1f941ad82e3196e02cc18082f90606193c2b890c702d903fe0308ea71c4a3a0c07f8eae8207018478b8f1d1d9e38f478f80df01ff070407dc29721ee03e2072c0d700a20184008855f004e080c2e3861301f6039440f862b0c4a412407f8f171d9e3a7471e808304b20a4c0e08fbe81ff189440f803d01fe0f4c76c8f2b1c8e09641498083038234b207fc3d31d51039602880110abe162c30f8273233203941c88ea907a63a72072c2030022157c0288253004e03ec0e080e481f73c741e98f3481cb080c02880110abe094c028806101ae004413e82730fa6009c30f80e504061c6c3d480f98e1a36c2072c7bb103e3cd206bc027003a0e2a028c01d0b8e3df41018023197e009c68581c10022157c67d858b0c26341407d808301ca18a430f827304fa46646838d0d19b231cc4548ccf01ae0a7402840e5804e008c07d8d050022157c67d8d0b040632fc2e3861319c2037c0728d070c560ff4824843f199e1dfc032829300d1039600880231a0a080c65f80df01ca162c2c885190dc9031e0e08cb7018d03961018023197e009c68581c10abe33ec04385270a46110c27184c3018f31cc02182ab03a6322c0728cae816735bc77889031c6a3bdc7638ee50836070486c4087804e0d4a015c9b9132e0f8c4b34023804e080c011906520ce149c0b491cc8047008c2e386291a9d008e2e38c13004e080c293816902aa162c2c88011061a00742e3853f20f6194c2b186490c86062c9998023000d009e01384fb003a162c06385c70ca60b3407c4027804e33d481c902e804f009c2e384f9059e021c3158aa10d4217da013c5c70ca600a400c8027005602cc7b5869121863d8c28683a50b1648cc01a40fd85c602cc044863081f33d8c31540d5854e0932056d0671bc9021e28790a080af2c44525405180ca1afa00ec0fd003a0b3402780552746014402b861d0205015e07e82cd0a7a007c357865300ad016e4bc898912ce021c6a84057907e21141f940518b8e194c7b285c7059a4e8c0f8862a803b0b349d185c7020a18ac0f882cd0b1614f435783c101fa1644008801d0b8e02b4186856300a2041470a82e301fe18ac02b805b274603e406a811703b20db2082c53d0b8e158c32988451c3903563f780d51a8903f632980fd0376289207ec0fd0ef1040e07c80f7022d03f616680fd2142146428d850d0b1614f435783c10abe337c42a871919820704166858b0a7a1abc1e0855f19be171c10a88bf0526184c0f48735058503fe4928087098903f607e90a101bb147406e40fda142138426d84e30b220b342c5853d0d5e194c1b680fd01fe17a430e850b1a9903fe29e86af0b8e4c9414c8a3481fb0d441a581dd0cf204c40b640fb9a16106c68240f7868e0db206ec5111a99035618683b7140d034e3488641065503466a9933b0ad902e614483270369025605c8a8d26be02540a9853d224217340698ab901a2)) (q (ReplayFast.packedGroup 6 0x208c16691ab046208bc2af86c51232333490b82f700961874793889d0392128c7588e891ac23a8c75b841d0fc5028e02f899d013f0b3473283490549017e19a8003804e2a6c0018a9900be027c02c80e880bf272c0138a9b152a196c04f805915260294004822f0462000c54c8a410476017c03888650abe028c891831502ce056c0b18ccd1232422c9058dc4814b009c54d8003153242842728d3725660802051c0271536027c02c8a930012157c54a89cb148208ec0018a9900e20b342e480a3051232e483d8cb701760f0445f40a3866e009c54d834904e22a746df8152813f000c1cf8a9880e3213c7a3862080bf02842818006804f000c54c858f152a272c2c88a9314ee009c52a400380be054c0018a9501460bf454e80a51482199402f815300062a5405192f10a86027c403932304e2002c2e686990d2e0cdc19784c70fd1000e0388a9301ca017c0a992f110ca000c336827122260d2411a825f03520cba001c0710aca027c403805f02a617143098a9d0bae462419b82712232000c16e82c708f9039654d80a500b101c62b2809f100e017c0a985c50c26219429e80e5153601c418e8243153a09142eb9189066e2202038c05f02a6039454d89cb1482340403840e5813e1fcc6f9409f813e2a6c0518a95014a01645498a410cbe1ef402f81530c261c2c01285cd139608ec6f9856f0fd618d43a082f3066e235a051c05f02a62a6c0528059152617e405140a580be029204fca55013e2a4c02f81530a7a1b043bd85c50f7e0e542c6804b152a24ec07e409f94aa017c0a985c50d821dec3d891f7072e14ac3df405f813e03e40728a93013e19ec02f40e5813e0ba442f88630ca6039429d86770b1a272c54d91431c56098407d80df23f22a742e892651ea2394c7d982bd057607343f687f3067a1f04360874b22721e9c30b40fb813e0b5c71580e50b1a2a6c33b886505ea061c54e8a850ba21d4c72940e5813e039407cc3a91535039654a809f1e421e7204fc9cb14aa03e454980e5153629046cf8a95237a1fcc360806b013e2a72072c0fb14aa012c07287b9072a1e1c7cb8a7681f7295407c8a930b9631ac54283e301f5039607c8a931482163407240fb81f22a4c520858d152a24044e540f980b22a6c07c80fb01fb0b2454e40fb94aa14bc2e8933e81f329dc3cf804a81cb03944e540e98b162a4a013c52d23ee1eac3db80270972012c18f8a4080e308ec03840a38146162c54c40a3953a196433f87f30d82295403591d50146054a04fc58b153219cc88791d480bf2a6c52a805f01d22a7432c809f0126054a074c8610b9a00241118eed152a4dfc8a1860102a5017e52a80e9092e2a541cb805e81d303a40a9852f15362a745548cda813f2a6404f85cd0ba2218454e40e981262a6a02fc05f1535027e297859f0cfe169404f40e5a50a2a52070d2151da9037e2d4939e815f02bc3bc40419452010423040d7823a012a06ac23b018f001c059c85b0565011e45684a9064205c4322847e807f00fc0238c70815710f4384839723de1032043c23d0a9a1aa2028c22b1421009e6bd8e5d0e11008e2fa8aa109fe2ad200ec6530b8e1ebc101801d0b16021c02880b3002236bc011885302a60cd489191e9132626ec4d88975066e253c2298f510946159c6434023803a009c2c580b31b5e0e2c2c880c701fa014400880ab0406157c1d780230b8e08c446082cd22462a2c65e80f7068a130c53e8c170a4e05846c840c7804e080c9208349022102ae0598051010e162c0558daf1a66035425180d712c225341ca865f1f5e031a06bc58b016600440558daf010e01442af8d3301aa007482b884f0a6a035c4888931125624a41f1839504763a7a06bc051076e02cc6d7865b094619f44be87ed0f0e1fac22990191dc60e544a040d59b5e02cc008855f00a2162c011802704063a9433a87d90d46187c30e8067075e337c42a85050e3222fc660829305fe107c0e08ca120ee123c41040ab8166021c2c5859105c602ac4ab897312da1ffc4bd40ab8b220b8c0598051010e162c013820301561e343fa8fb3136a0e847d640ab81560e544b083b712b102ae06380d50156385c4ad40d58742390a063ce17132102ae05583b712f902ae1f180ab222e356a059c5910b160c3402883b7016626cc4c440b38b22162c1868051076e0cd454040aba502406421c849b0a4d014602882cd127e162c2e38dfd0c550146013801d00a2103c1fb80b30c3a3cfc40f84111e6901462c8858b00a20c340438023004e080c00e80c70c3e1874055852701aa020c6ce80d719be037c38c8505117e04140ab816104b20a4c11d8ca326ce322a06fc58b20923b3497f40d78abe489497f84c481ab080c01180c70c3e02ac2e3801d1f121874028858b0b22009c76b8d051c8a3cbc795810507a603ec78b8ea70abe09641498e7110b200ec69640c780a2021c2c58591004e080c00e85c7018e149431580d501ae037c07280e1020a3cbc79a8f41116d03967548ea707a63d0474e40e181ca03842af8f411ce2391412b803b01b2216469640e181c20bb2072c2a107223cc4139853e81c3036403080e107a63cac29f83f907ee09cc13e802f019235fc38e937320ee064c70940e19e2e14fc1fc83f704e609f401780c91af21c749b990770326383206fc0d7010e162c2e380c70c56) (ReplayFast.packedGroup 6 0x204c7ba8fa5066a03b419b834501a2226457583fb129d03b61b482730655035e57383fb19fd032e30986510a963dba020cfa51026028c30980d50082165a064c3bf078200c4065404181461a2432188131eea01040649067001d03267ba88130146010402380c90df60dba020c8a31bfa460c6d58da300823bbc1e88f00819304341b780410c0e3bbc6de8f0507aa056467840a38d12190c4098f751f4a028c06b81110b22032409480ed01de0dba064cb75114642741df8dfd0782460c6d5802f1b46032408281431b2e121c6f341299fca003a088c1111026028c50b41118146204c7d28ae90146029402386890c86191c4098f75022208ac731873b0f6246dc46d8bb702474bc410d8795224241d488c41118146204c5d840d780f2035c088812307563e9417d81f502e5048e08880d700f23e9482a81d08223035c03c8fa5102602cc0518f750abe285c0888f9303a1044608885011722048a088cd37053d035e40980a3008e3dd406b8111112d048e16d8e6b04ae33ba088c4dd08f214045c88dba81af01e440985971f4a4ea49a9847903a1028e05183fb014a011c40989a7025e0cd424e8961072a36e414f8eea81471a243228fa501450296013804d9f4a080c03b8849014a3dd47d2804c80ef080c344864310263e94796852706de05cc314807920ca048a023c1190252011c08c8813026e035c535812d093a24dc7d280270406473c68c914900ed035e0888137008e204c05e80d7133904de08c86890c8a112c01386890c8a046422592bb008e204c2d3412d808e1a2408c8645102629ec0968b41257604be19a8982825b204c0238a7b023a02f44c14079a19e29641b74047825a1a2408c8645008e112c02f4047825a01e40238fa5102602cc003823b066a271a096c8131f4a02cc05e8079008e1a2408c864510263e94003823b122e112c9a84079825a047403c80471eea031c05e8926825b01e47ba804713ae031e11d88131f4a031a03cc079022304647ba8fa504063464052804d89b60dac1b7881d009901e6013811d00f202f44bf40f9847608ac003884f1cd102f67d2811080f301e4013811d008e11447d280bd0b2203e4088c1f5234605cc1b780ef009903e64cd88df123902f608c8129134101e601380470232204c7d2811d0252247411d8717000e0cdc42d8368808f3e9405e812d01f204744a4812f008e3e9409680bd01f204744a28451102601e408c8203239e04cc052849d09b63e2c275894681f304b407c80bd1f4a396207cc6890c8a04647d2844b2576044205ec6890232191405e844b004d02f67d28119147603e405e91491f4a28f424e80030406346403bd07b0f9d011e34481190cae204c7d2859100ee28f452289c314860edc0238137147501de08c8145008f1644344864508fe4d4c7d2804703a2053403b41458b223e940a28acd0232194455e83a3072e012c1fd8943017a45241018d190376350a0a2c5911f4a04741d18145128a276456d83fb045604520a2c5911f4a04740a2894b07f62b9a0a2c49d07323baa09bc49d07320f6a097cf751f4a293415a812d823204a634486471f4a07d41b7816f00ee452439b8275066103e67d2892907f6009a05ec119066a473c01340779f4a01dc1b5406f825201bc10184e10caa1a4405e827f01ed02f624d806f025203cc1a980bd09c203e435b812f025a19543488203207209fc920412d8caa138434888fd001215840c483a6817b04a4037835301e6080c89d8407017a46c481c4129894201bc096812909360fec18d8059167d04b6094806f0406484402c8d1e8253194c094812d026e051c2e5815500de0cd44c28959040648443d789cf128a25f4671898b028a46f20aac1370b96051c096865300de054c528820324221ebc4e7918114ea1cbc33f84530289051e09b8129183104de037812d025204dc24f8653028e255c10192110b96273c4a187af12f646f44b6896b0289051e24f83350ca6293c10192110b961ebc4e78a3b14ca29cc8de8455028b0f8c4994137893e04a46724131866a0252096c06f003a04a433d8095025a127c71c412d8cf601bc00e80951a1e04a669a806f80de186a092d06f001101be250806f00b2126c0018b73117a0cd44bf88c308ba116c507801080df126c03791430686049416c8275263504962c9847080df0d0c004831b22860b5c139806e8247158c2cb41218f0e44d47ca8980822b397c19082b7009635b456c411180be2522085c68f200104268db8152820b2ee45db4103872e18ba06ec51b01b903fe0ef816d219a33e423f409f813e286a057d3a3015d00fe32e91b4807300e401f409d81ea027207ec4e50259025604a8ab6807700ec57d40fb9c16166a07cc169090503a605b85f6813f2dac4e9809f13ee138c3e3812c814b12ac98585290a4621247af8c950036077c0a140a384061384079835308f63d7c424409f940a248c0518a3309c6027c0528a2c81cb0c8425583fa814b11441d4881713ba279c51082d30cd60e6c35540a3924607f427188971442484402c409fa5e228cc0498897144101c6038859100060cd44d18cc3054901c62c5805f0146196c0018071013e0c52038c05f0146196c0018071013f0cdc04f894926a21b1490b407180be028c32d8071059a000c05091231cca059c0ad816312924d44008889705a6))) (q (q (ReplayFast.packedGroup 6 0x3f6209bc0271f8104be01383b48163009c058412d804e1ea2094c0271f7d048e2a18dec809b213c0264115a54e0c32088ca89066a2642086c23b0d0e001a082c4a9002d039e13080e680fb0d2403e85f911ad03e607c8a13020a2ebc34187ed0f5a04345d08a91045646dc0498ba8821b194c54883351332172c96a8b98820f0c6c8a183430a66210a082c0b9173103e607c8baf09422dc207cc49b002d03be3248d1681a702f43b340bf8c260262043c66d1c45017633980d3010e235c33980d3017e3f3c33a864501f213f4354843109b2452415689ef017603bc26e868f01a6021c3368089017e1204321805d06da0414866866d20ce4a2a082c16d020e154430c405d82c60d9401a868f0af20a3402e855f0b0503e6077868f01a6021c339915b01f20db407381ff03de08b207cc2c70596182c06684ff0d51021e8ad863b0c8a399426f8811058e0eb455884fd010d022607780d30112002433986430c8e19141969119065628e426384c104d21aa430582ad0abe0e32044c0d3011103be069866d0ce62d3a069d1230c8e034c19640df8f962752069c1ff03de456c55086a90c76130489440bf81420266336862c811319b46c04083869e09dc06640238d4a008c302859a81030d1c0bf80f7036a09d4197407d869208d41388c7b2632026419781db0bfd01ee1388c74804f009c03d807d0cbe197443f407b804e01ec03fc683271a01ba03ec07b0cfe009a03dc7ed0f8202fc06980df01121f0403d910b004e01649ca809310d901ee03d807f010601f40408867066a20a426f818708121a445fe8d750c823054608842f25722a0c13c8d5481131fb43cc802700fe020c07780f9020a016404488ca820b020c03e938d228638ac1a1827904e6215c0c4836d194e073c60181a5031903e63f687990f82009c07c810d020a0162086c07f0102232c47688951ea618cc8d9410581de38ac42b91e90996082207cc5c109924e340138059020903be004802681bf009c47780931209034e06980df00e3007403840df90e2172c3298335105e4b5447040d3804e03060088343228609cc66b40bf8fda009c05f805901be030406980c50f3203bc467848111b903be03f80830976115446240d391e201ec4768349046a09c4157832f0352034a060c7ed01be009c02c87eb1e9e03bc44388ed11ee197c138810501f20cdc06088d481f31a646a980f8820b20a419a886681f3173497a81fa81df1fb43bb80ef225e2172077c0ef0ca6009c02c87ed01be23c407c92d5004a237207cc5cd0fe61b0419a8617087a206a077c02700b21fb406f88f1020a194c07792d501f10416385815281f30cd4385882c81df1c2c46e40df804e01643e08083010244e42d591850b6218cc0fd85cd111a23dc43c85cb0ca61e6403f80830976234419a8ebd106d02fe3f687c1017e442c3cc807f0106037c9c69395119e43ec45881c511b9037e3f680bf0f82442c9c6886c817f1fb407c80ef0fda03e4329879901be4e3447888dd0f5e02fa06fc6530c2601ec16b91431c560d0c9c6890910c219d48fc913726e214ec17a80de81df1f043cc802700f601fc04180810f3a03bc2d881fb0b9a218443c82d722860d0c1369151089a22cc19a90fb106e224c46840f98f824e3447680ef0b62220c47b40ef804e020c0408e00817f01fc04188cf097a2312044d0fb1155009e0138089017312ac00b4089811202fc4194089804e01ec04480b9120e4b5c31e80ed8f2a035e2e28271030502e60448337004e138c0fe808301020d241a38343068a243c44586651ad2242c89485c9059a190405c8a7d013247ec132862a811321d401384e303fa0204044890f2246225c485885911e608ac0608725120d030688d92d68113009c271807b081216bc27b92d4804f009c47288c900f62b8447383a9110a22ec3328017093601fc041845509d612f43cd87890f2612a424a804b076e35ec0fd858d11a9009e4728651004e102475e8088817f0cd443a4089866a209a014c089011602fc0608d928033006401440d18cce04e419740bda03a0a32014c029274602f2065c5c9059a27aa064c38125dd031e166859c817b1a3c1198d4a814b16e42db85bc8147036c1498f8d135d01e60ea840280ef086410b8c451f2101369a7885b050d005e1908016808f08ac1cd82e70e761cf43d8846e80830cdc4374017814a028c4098fa50082011c0688041008e3e944448add1eea2c2405186890c86191c409804d01ae01dc10191d7239a03bc2748cab0552136c5618ae5002e2c0429a88c71bed01360208fa515da011e2c8804d008e28542c88047009a028c7d280c715cd011e34485910c86191c4098f75008e471c0914047809a3dd40238a1f008e028c026852d13fa28646bb87b90f5a47dc4f040479f4a204c02380a3009a01e4115811504560b4c11d80f9000e09740648dde80f33e94065859100f202f49a981d1242611e49d440cb80f2032c40992cb01d9034606a809e8083034403c804081a3034440980412596184c076c44519d9035e7d2807704062122068c04101973e9403b820300f22122020cf751f4a01040658af107f60ad2065c0cb0146175c02086890c8a204c7ba8fa501a22b248928ad881a3184c55f843d072a3bbc774860f0ec1032e7d286890082032c06b8643001e028c30986890c8e) (ReplayFast.packedGroup 6 0x317c14b842302c200ec0138c071852063c0cd84c31801045e32986510caa2d743298117001102c60e080d900c2059461d861d1886108c09980b10e26060a099c16518864e2414e8c2b186e16148cd41298ca2195425640058ca2195425680050252108c20d8c57189e22bc2f38e6e8253059c60e8005088204a430e8c56825307040b28c3901b6194c14b803b184e045e0c483ba800b059c60e81c102ca30e40308c4d0c3a107c62b80050df2055c605848f02c220ac602403d80ce00fc44f81651882194c328803d04b2166461a8585022e317201ec1651882187463282970c262d1462a803d01b60b1208bc6530caa0f241d18c5481cf194432a80e72322039c3288655095a3122073c1652399019e34686510caa2fdc0738be300ce2fd4243814917c246440bd852280cf2fdc073803f17c6194432a84ad022e2fc42478066822f1954328865307462fbc5ae8023093610e41d78117016a380a08bc07f25220f72033cbf1083e019c0b28beb113e194c32886550a3e0e8c5f28bef03820dcc30e8bf9000a1d743e283b881cf2fb434686510caa055c0a78bf50a46464201fc03f0316227c0b2868b0c561a343288655127e039c5f18bf5190612b2073c68d0ca2195463084ad0a4a054460783cd1819038e6268c51079a2fba031c57d0b3100fe0c5889f02ca1a2c31585cd0ca600fc11191a9031241243a2806301c6039c09481330bd2045a099c6511a062a0208bc1650d1618ac2f585e70c7a16ec31d86410ca218fc0f681790302321408b815525c104a6328865317021a3431f8b891b920f842688ad081cf17340b286530046039c53c8b83066a3edc4c083371cc9039e09985cd0caa039c0948659254a3bb447481070bce2d0a094c655004623645a340e78046039c7db8b1881cf18ec320833706320162031c165113e1a2c3158653007e06243a2904900c6038e6318bf7079a3172031c0630396123c44f861302ca316461d8bf11862038c20a829304b204a201fc18b113e0594345862b01ce00fc0b9857f23360a1a01fc1330ca619442cc81650d1618ac2e686530bce17bc2f885f30afe00fc42689cd066a28540f6891e807f194432a803f13f21e7c517403f8c76190432a805906320cdc7db89fb007e28c2073c89f02ca1a2c31586530ca2195407385e70bde15fc0b989ff140e27b45018a09073247fa071c165187a038c5f5418b8d1a126c2908bfe830707046d8417b82b62fb20b9c17302f62f9c12c8c2082f7096c45a417382ca2fac6118257185505c60b28beb07aa30e20b2c6530ca2031a086cd7113e9039e32986510b310136026810c81af07d446040d58aca0352068d2650ba2273c7ac82b901cd026606b85430f29021e1aa82d7226e2aca041c8970b3901e604c802300f219cc336859880f3020c03c866d003a025469a8086810701e4336808302a634d470d40838cda01e42408b4d0ce60c3433a86570106292c5478a5f1c1e2752041c5350902020c69a898c80f305ec03c40c580ba490204cc6430c8e026203cc0790005026688c869d2241020e16987c90fc21f0c3dc91eb250a362203cc0bf010619b403c807116cd01e63368673061a01e433a86570c8e026404f8b0717160b4c22880c517b614d43e487e10c721f0c3a1878d1f3e11b419b8d57065644141308bab23662cda062c66d121a01f204cc071010719b404186190cda0cd466189ac8107020c04c866d13f2281c169807913d219b4339830d0a5a195c8e540998cda19cc18688df169a441465484511a05020e3368673061a14b403c867515a62b7c1af8ac480f319b48c8405d96520d24941915b03fe01e4041805d22261a943b28aa1065e1d242ca8165112d01761a4805d00f30d248ad81ff03ea080c94180790c8e1d242ee80cd13de05cc04c40798692456c88986a506ae01e2024c04903d1008e0b8817b001208c469a8071004603140c1834901d20db45bb827301a1060e101817a818b03140b8417fa0f6419c8df417b82e201c40bd867325b505ee0b883490046444c59e84f506da076c1978273002105d688a86a682e72a8481740e984920d3c1a48d1d22b603a418541719a7a4d7c044c3490e8d008e33d834922b6022435384ff094a008a0b7c3350fd10596192832910a1058e49f862a80e30e7c0384159a0f60dfa0aac2b108ce18420a6c20f1079041e5ba80b914f605545bf8107061a05545bf805900fe1fb43d6814c82ab29ec5ba86530b960cd496a8982829b46dc9c68b84820f08ac50040498e2602c2019c6770a760124858865305ae00441178033020d051e2568d988283141486388a2802b157c00a40ff8aba1a42024c2310021003e59480490b16003a024c1410b35003e2e58d4b17f6172c1a78d4b0c8e19043268049028e05341919113001e0db40ff8078801f163432585cb001e053415f832905be191c889864d0c820d3c02481470c06304c6a5869104ea1c8c1658ab1014e077c27d815502b211e423a80fe82b3484c97541558372172c0c781b1099200440b091910bc634446c18d391c9d05362e5864b001e1934320834f0092051c3018c130b1a352c3488647050e011439182cb156243bc55a81df09f613240d792ea828f352c32586470d4a1624351832306a210cc2764027804e2c5201dc027007505160139076800b009c0024139804e)) (q (ReplayFast.packedGroup 6 0x4704016815d02d2157c48c402d8df6469200ac0b10022028c0278015005a00c410b82191ed602dc05d80670046407c1fa8c930bc9019e0088217005e150401885c3264a02940088067043219ec22c80050aea166a058c0110146013c7b580f101e5028e008802f0abe0014008802f0146138407f40a380ce111401780150046225c26e80a309ba004c33d8067016a19fc3f5878f1e9e00541d780fb00de000c19a87fb02fa044c4a2898524a6261a051c5010e3205bc3fd4015805e00440fa8ff1002901ae002869080230044017406780e200ba01fc053002500be017803f00ce01645064067807e0164033806a8127061c009406b80462ed2033c03f0cf601ac30d806680d7132c2ce4067800a00fc7d187ed0f0e01649af85c91d7a2c8402580518786004a01fc005007e138c0fe802f0cf601447d987ed0e7244a403581190126273c0338ac68127001408c92d700b2019c579406b800a138c0fe812521ad019e5548e6280a300fc02c8023009a2f4459680050046016457c865f25ae19fc3f687870eee2f3427181fd234210f48b882b920160144009818703f2102c5414051887a4a041e1838f01fa2d7a026c0050c1100fe01780590046375c01f802f066a001402c89a91f661fb43f986c1009a13844af806b225226aa026c97109463814090403f800a00bc02c80230b8a06543d780131bae196401f8971247e257a01fc335005f4d7c0018005004601645538fb30fda1e1c2e487af0026295c1e1833314d1007e2e1824b003d004e028802f002604140254013807e004c0288a0a807f014401f8ae28027004c026802f007e0c8406a858d020d0136009804d072a119401783a30642024c017803f0642163c06a8106802701341ca8465005e004c923878b03ea0c84360836f0572019c1d182cd0127014402684451dd210f45ca4067809a00bc01f85910b1a02cc003823b26fa2e8a028c02f01ca004a026c02f0026039458d403f875200ba01ec5d102a500be01e802f0126013401f802f007a016403f87ed0f5a004c0048223236e2e9458e84cb01862d2a026c03f005e00f402c80130fce2a3201fc613046e00f601e85cb002600fc00292d4807f2c6c017802301f201347d987f30d8200fc0358b92809b0094009403f800a01c400985cb25aa2e5201ec005005e008c07c8013171e138c0fe92d71736273c8948b9c80773ecc3f58f4f0fe61b0432c90ff24ca4374929833b067204da017ca8f005e2e7c0288b1f005e2e7c1cb803b175610f4081896918120ae4046876b174e174406280f8807700140098609172d00be00285cb00264b545cb40278b9a175c08a4013804e0cd40098a8700e22a340178a8f004603e432c867f0fe61b0401d81530e1617348ea8a528077009c19a8013150e00bc547802301f219640388a8d0cfe1fac7a789cf21d6080c3f4402f8b960ea400b858d147e27240268a888027009c19a8013151e00ae00b84ab0005004e2a5802b0025009e0178997064224c4013802f132e00ec4c7803d1322246c115858f132a00fc19b83690572040c4ad403f926200bc4cb80270076263c01e89910b1e265448d822b128e2ca407c8665252e264c2e28271254e17344b4895a807b251c48d832101a900ee00b8947123616344c8868701a900be01389470cbe004c4c78071132a00bc4c9870b0b9a256c73d867e805f009c009898f00e2265401180f9128e197c33f87f30d8201ac4ad4027a71a0ea44c989970056008c01380f8805700ac498898f0046024c07c89930cb214bc828891a805701fc3f687ad066a2a1c0498aa90211009e03f87eb1e9e1fb43e082d721d200cc088401fa69e4a9a002c00502ca1a2c6a78f6d000b001444f8613004e00ac1ea803b086600f401f81df21920eec8198171006200bc00f8c2f21ca050c12c8c2705d2028a01dc02700560f5401d403f807e009c01583d50936001444f86530caa10cc01e8517074618740b88c0b18ae307406d81bd213a3dfc1dd90330aca313c018816d185e43b420e812f184d00f60b2868b007900fe5ff8026807b18ac080938a805700ac0138005113e194c31d86510caa1a2c5a28bef078e2fc430e909d20661cac0378b5c8057009c44f81650d1618ac5f983cb07a22fc40808bee804f00ac5fa80050caa194401f8bf1168a2fbc1e2802717e500ae3298655005600f401f83a318a500fe002889f02ca1a2c094851302c500f6015800502ca194432a803f007a009c61f403d805600f401fc89f02ca1a2c0b1403d8caa194c3288b5d00460014015803d08661a3431f8f7f0a26067a015c0050ca619541d1802b00760f4c1e48c590a2621aa01dc6530caa0e8c01580050ca2038c013c51309590016329865500ce001401383a3005707ac1ea8c24804f009c00280e700ce00fc44f868d0ca618ec32886550c7e00ec29183a3007a0f548198dfd1efe048c0ad81f7185e1344627806f180a00ac12c80de807b194c32a83a318a640cc2d08c32807700fc2138027000a00f4033889f0d1a194c31d86550c7e2d1430e83bb0d460e0c2688bff18a640cc3a78c33073209644f84027800a05943298655187e0e8c0b840058caa194c1d1803f01ce059c01e8067113e0014094802702ca306c1e48c1f0ca6194432a85990482161437640278c3a0f2405881c101b211042218061022e) (q (ReplayFast.packedGroup 6 0x18e138864b0e91017e03185c50c2600a4138912100160fc402f8cb91ffa025c3078a6d0af6030a031c223015e001432585432232044419b9339023d017e2e2802904e201563ca800c806b045c06740118172000600085c90022448c06e806a802301c408a8109000201342e480f1059a004401a862105120154119885700ed00d616685c90c561734038800504c2399c4cf801e802300048d5844108862a0a000c001002210e41668e65022a01c408480d9002600148d58599006a026400f4035a3fa1ecc3be92810169004616685c900e204541d1801100690006008811500e20b342e483a3000200d62568034800301c42cc8089022a01c4084800501aa007c8fe87b30ed2187421c83a300220b3400091230142032c0ff809d02ce0c6c8459191269e01b41ef8de300bd000630e80710b3204542e4806b09ce0b340008cb926023c9c1a1934f064e1364322845f01dd000608a807102120e8c16685c901d603d4144837f017a0c9c87680010149004603885c90022056201ac62b00c600d208ac3330229047e024811b866a00ea06ac0d5235601c410d4117866a029a08ac4cb0006020619a80a4800b00140404027800a009a02bc00500ad037e00280de80b7001402d4113800a2ab2088c0050619043600285e2821300145ae4107800a4af2081c005209d0406002887681ff001441a40fd800a2e2a072c00516f5034e0028a8081a3001456240cf800a297a060c005162d02de0028b36816b001459340ad800a2492053c00512cd029600289a2814700144de407f800a292a037c00514e1019e0028a1c80bf001451b4059800a2f0a028c00517bd013e0028bc68093001455d403d800a2c1a01dc005138100e6002893c806700144ea402f800a2622016c00512a5008e0028978803f00140a98e1b009a00145df401d800a2c0c58385d1161500560028abb007a0252004c18500250016004800500bd0026017938d0011004683d906701a500160028011005d0036165800d1561004616b80090a8619dc051879500164b0c0058271018500160198009199200142c58011088a157c00a80090cf612b40a380ad20f61daa002c0150012004400285bf04fa419c2af8203003e170c9d185430aca167c07d82cb04e6136c99280a51c3e029c63382fb00ce00d42798855117e06e41a3815700720ecc67b8ca114920bbc0a640058012170c008801f0076157c10185bf06de03ec26d836d1c3e1c2c2fd857b04e2426c1448cb902fe001465b80cf064a00d442a88bf19be055c28680650526096438c85491bf20122004c00900fe00cc00a801d0012008c01680710022088c05b83350096013c96989a115da19fc3f68b250e721e1c731811900a1013e00e804b016e0cd401d8023001200b403f804f0022088c060806f016a1a0c34087ed0fe60464170811f02361e1c360805908d61f8429c8537244210ec1ca9265093235ac44782bd0576073409c40c1929226948de87f30d82382486e405183ea493402840b7803a000a027d20f02a60cd4582867f0fda1e1c3bb85650022088c0258681023202dc0278b22816f01c44db80591fd22cc203fc00900bf01c496d405988a6492c009402d8182002200ec01d09b6225c004401d8012016400e80230cf6004c02f804d100201fc05b8095149a054c0168a72816f01640118009003a013419a89bf137625544bd802d87c646f43f68777005901fe4ef8a6080bf00240098059003a008c33d807f0fda1f04019805f016e02540a99259155d02de009807f0fda1f043cc80b717ba2e347168f52816f0cd402689bb24b226d202fc07f0fda1f0459a8b39165e3c848c2405980b23ecc3f68787001200742e580f10026430c02f80b702a60cd41e18962816f00242e5801d1f661fb402c80f10026430c02f8787016e0cd469583c312c902de004801d0cf634ac04a405f9f661fb43e0867b19ca017c19a809501a2293a02fcfb30fda1f044bb80d112ad016669a80098012008c02f805910f5002602f800900b231da004c05f00b219ec00480fd1a560392004c0e5001200bc05b80dd23d103f609889aa81cb017c02c83ec80bf48d4017403b81fa039401d801d040900ee01d938d22860d0c02f8023013e0394493891d1a56248202fc03b001209cc3e6805e81fb039402c8cb281cb48d401dc0fd0006271402c89cd003a027c4e1865f0046275c41c8015138e039401d815281fb016407e8a15009a32ca07ec335004601c404f80fd009a009442389db143e00ec50c40fd80e2027c01189271032244c32c8015122a245c072803b1241039629e91210b9a08e202cc059073e07ca026cd3501ca01342ce40f9859a0312040caa515ea2ecc27181fd01f201ac04080b7179e2f2c07e8bd30ba223d496380ff15ee0cdc33290ff100e1b048f28ff510061e640808341060e0662080d321021903fe0fe84e3201644745588281196a212a07ec34911ea12045fd80e900262bdc1868b2b00ba448c5e7807d1796383c51140d98b920362002c005125d03ee00283ac81f3001496b40f1800a1eba073c0051f09038e0028dd881b7001431340d9800a3af206ac00511d5030e0028dfa8177001485e40b7800a44a2058c005070d028e002864e80cf00140a0404f887a0e541e19247005a40fc640402d872a49da00ac0150022028c833804f005e) (ReplayFast.packedGroup 6 0x20c8400083a90002000c0028009017202cc9a8800680130cd4006400580020014001800d0172396a002c00500020034115858d0002000c05c83ec800b00042c68003001a001405c8a0c800b000400283a90006003400b849b001600243d987b50f1a1cfc73182e7066a18dc69240098002001400680170936002c00480b900950016000858d0006003400b849b00160044025811d133625fc1cc92791f29000e0fa80d700061114001800106de001413e906701ae063c00b800f013e37bc6758e371ae600dc13180131bc1003e1b7800520ce003c675807300ea018413e8d731c6e0dac154818f002a14147748f7f16f23bec917893f01220dd40038f010da60a8420e8751025a01a41f381b91dfe10cc1bc401580920012007c00500162c4c000836f000a09f4833836b0552063c00b800f0027052c0d883a92291003e2828f7f245e24fc003806516f2003c03a83d31c663b9c6ee8eef083a06f41508144801f32ec6738c6f193e010c0de8530800b003c1b7836b000a09d404281a9035e05ac0878330800b0dac0078015024e035c02684450016004c1458045235e0e8c04983250a0a00142cb40138002002c00b836b001e0054093801301ae0134222832304da1a1405d80e30a0900560db80150361003e000836b002e057c83d800f036e0056193810a8027000400d836b025605ac1d4940e801f41ec5a4400d80560002005c1050001002653191f2800b000433780b100ee039a001c0b90003006400e80030012065400f804d002a000401184e1001a008444b80050a5e046c00780b700261e6c005400f8cc6424400788048047034c004804d066a00ba009c05101fa4abc01e400d8002166a004c0130029000e00180130032008401286130b3600440048335004603fc01d802d015a0b4c0538047000a172c020800d003e0e54865400d8a76172c0128271001a009c11182e7087a46b2012c001012a0cd400480a28017495c0058e6c8033006400f8003066a002406282c705960d248ad80f90146029c01780bf2226440c0ba84e90b9a03340ed805f065e098407040198b8a00d400c806a8043008433b83a9001200741a18e2b05ae0c6c09a8313027a4d82010c31b07520d0c8a180091c56466c09f830f027a4d8400ec01d0002014c041401d8006004e0048080801f03442a980c08013002400780f90b3900260268001001e0014014801f0a5e008402a8093009e38ac9628013066e002402b806d09d2113c326869b066209846af800305a60072004c013066e00840498055015207e47158029003e013c1f0808b1cde389c7e38a830222018c21780250012191432480c924761622009c029003e008402a8093009e456c196864d00da004c01283e109d23e9c0884029807e00860008059009e008400f80b521220392010c61300421714138913d00520cbc32580ec8043019c007804f02ee000402c8005016a01f407280210922403400f889b0221009602a80a903f201ec715806d002639bc7139249085e00c42a28fe10a11003e02d8825009a01c40078025003e043401980b5072a012a019c0b5020e0f8c94087750f2e01f425a400f8b96132403c91130b9613241a480c500ba01e48ad8175156200cc01c800e80b7015444b405781260154037404180a601aa01cc34703b603dc139832e80230224020849b00fe013405c8023007200bc0088053014e0e547ca878b05ca225c3d885550009004602680b900fe010424d8011014e008c0178113087a0e5402d8f9502221e2c3bd9281080a002e00f83e10a86002a020c04d017201fc0448023011e029c1ca8011022610f4029868f0232021c07f808d0636015c10180970076010404c801f264609c42a185fd0f2a17346c9861707c21f543bb840481334a043ee90dc808304440208e0f003d025e03c80e924820d2401a82c717d1023e026807f017204640088113011203fc046831b00ae080c29184e9009a01fc44b80fb0212036c002801f047e490401d408d8172080c68c836f1956419c867868f2515022605c83350005021e06f80ac810b0dbc140806a80ff04645158cfd01e501f6081804e80ef12bc231401389a6004a037c4d5002501b626b801280c70fbc009405f89fe004a02ac4df0025014e26d80128093157c4ae403581f201f2019ccdd05e9000e0018033000a033c01a801f002a03e404a848100260f8c02481110b9e0e5c434404981d20052019c0150066044407480028067033c0198015009201e407c8095006a007c2e5805300fe383c00980f10005014e2b280f9010d01262e590c30005005602480cf0c2601540028035002a014a02ac071006a005401a801f012a033c2e5843d23aa1f543bb800301e2430c009806f072a4a0201ac0350093000404a40358202184c02f938d00fa01fc0248033006a010630981110082235a01ac5c504e2184c080807d0092009c9c6807f0cca00d4009854300160f8402a88030d2e13ac069405f809a000a02ac6130202015403e804880ab1e6401a80131cda034a029c43d009247543ea8777072e0c2400f89690446152c0638052801b171413887270f2a026c0068809192d014e690808e806b017c09d85c51a96014c393827100aa00d404680af000a150c055811080bf018c029805e80c7184c031808500f9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31964 : (runProg 6 (evenMask 217) (s31964,get4 s31964 0) p31964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h48 h64 h76 h84 h86 h90 h93 h96 h100 h102 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u22 := (R u86 Z1076 86)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31964 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z802 76),(R (R Z5160 u84 84) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1931,Z6074,Z1931,Z1931⟩,⟨Z2866,Z7303,Z2866,Z2866⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4337,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u86 Z1118 86),(R (R Z5388 u90 90) u107 107),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2187,Z6735,Z2187,Z2187⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7578 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4703,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1375,Z5503,Z1375,Z1375⟩,⟨(R Z2448 u107 107),Z6860,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3441,(R Z7762 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z629,(R Z5023 u107 107),Z629,Z629⟩,⟨(R u65 Z1695 65),(R Z5805 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2647 116),Z7018,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4087 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R Z5180 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1996 7),Z6350,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2914,(R Z7413 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z304 7),(R Z4561 u48 48),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z5404 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2250 36),Z6756,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3257,Z7607,Z3257,Z3257⟩⟩,⟨⟨(R Z461 u12 12),(R Z4917 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R Z5732 u48 48) u102 102),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R Z2501 u128 128),Z6887,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3503,Z7803,Z3503,Z3503⟩⟩,⟨⟨Z679,(R Z5039 u48 48),Z679,Z679⟩,⟨Z1758,Z5827,Z1758,Z1758⟩,⟨Z2731,Z7078,Z2731,Z2731⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4150 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z942,(R (R Z5320 u48 48) u90 90),Z942,Z942⟩,⟨Z2064,Z6522,Z2064,Z2064⟩,⟨(R u121 Z2953 121),Z7465,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4602 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u22 22),(R (R Z5457 u48 48) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2325,Z6788,Z2325,Z2325⟩,⟨Z3335,Z7668,Z3335,Z3335⟩⟩,⟨⟨Z531,(R Z4955 u102 102),Z531,Z531⟩,⟨(R Z1578 u32 32),(R Z5756 u107 107),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2542 121),(R Z6922 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,Z7843,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z714 7),Z5056,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5849 u48 48),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 Z2800 126),Z7147,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4286 u48 48) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R (R Z5372 u90 90) u102 102),Z1023,Z1023⟩,⟨(R u121 Z2128 121),Z6674,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3029 57),Z7518,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4663 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u30 Z1294 30),(R Z5480 u107 107),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u126 Z2386 126),Z6832,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,Z7723,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z588 76),(R Z5007 u102 102),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u96 Z1638 96),Z5782,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2605,Z6967,Z2605,Z2605⟩,Z3649⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5141 u48 48) u84 84) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,Z5958,Z1871,Z1871⟩,⟨Z2849,(R Z7252 u28 28),Z2849,Z2849⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z5164 u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6178,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2873,Z7324,Z2873,Z2873⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4360,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5392 u90 90),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2198,Z6740,Z2198,Z2198⟩,⟨(R Z3120 u128 128),Z7584,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4719,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,Z5507,Z1381,Z1381⟩,⟨(R Z2452 u107 107),Z6865,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3447,Z7769,Z3447,Z3447⟩⟩,⟨⟨(R u93 Z641 93),(R Z5027 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1703 65),(R Z5812 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,Z7054,Z2665,Z2665⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4099,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z873,(R Z5184 u84 84),Z873,Z873⟩,⟨(R u71 Z2012 71),Z6374,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z2923 116),Z7427,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z312 7),Z4566,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1163 71),(R Z5408 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u76 Z2284 76),Z6761,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7613,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4937 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u93 Z1490 93),(R (R Z5737 u48 48) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2506 u128 128),(R Z6891 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3517,Z7814,Z3517,Z3517⟩⟩,⟨⟨Z687,Z5043,Z687,Z687⟩,⟨(R Z1762 u100 100),Z5834,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7097 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4162 u48 48) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,(R Z5324 u90 90),Z958,Z958⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6554 u28 28),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u121 Z2961 121),Z7470,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4623 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 Z1217 96),(R Z5464 u107 107),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2332,Z6802,Z2332,Z2332⟩,⟨Z3351,(R Z7692 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z575 76),(R Z4959 u48 48),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5761 u48 48),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u121 Z2551 121),Z6932,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3609⟩,⟨⟨(R u7 Z722 7),(R (R Z5080 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1822 36),Z5855,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 (R u86 Z2813 86) 126),Z7154,(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4295 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 (R u86 Z1051 86) 93),(R Z5376 u90 90),(R u93 (R u86 Z1051 86) 93),(R u93 (R u86 Z1051 86) 93)⟩,⟨Z2151,Z6715,Z2151,Z2151⟩,⟨(R u57 Z3033 57),(R Z7527 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4674,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R Z5489 u48 48),Z1341,Z1341⟩,⟨Z2401,(R Z6841 u28 28),Z2401,Z2401⟩,⟨Z3390,(R Z7743 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z592 76),(R Z5011 u102 102),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5789 u48 48) u107 107),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2630,(R Z6982 u28 28),Z2630,Z2630⟩,Z3658⟩,⟨⟨(R (R (R Z783 u12 12) u32 32) u48 48),(R (R Z5146 u84 84) u102 102),(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,⟨Z1894,Z5978,Z1894,Z1894⟩,⟨Z2853,Z7265,Z2853,Z2853⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3915,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z825 1),(R Z5170 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1981 7),Z6246,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2877,Z7377,Z2877,Z2877⟩⟩,⟨⟨Z269,(R (R Z4526 u48 48) u102 102),Z269,Z269⟩,⟨(R u7 Z1132 7),(R Z5396 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2208,Z6745,Z2208,Z2208⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7591 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4905 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,(R Z5716 u102 102),Z1389,Z1389⟩,⟨Z2484,Z6874,Z2484,Z2484⟩,⟨Z3471,Z7777,Z3471,Z3471⟩⟩,⟨⟨Z653,Z5031,Z653,Z653⟩,⟨(R u36 Z1714 36),(R Z5818 u48 48),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u116 Z2703 116),Z7060,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4114,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z909 86),(R Z5189 u84 84),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u71 Z2019 71),Z6422,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z7439,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4575,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5412 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,Z6774,Z2310,Z2310⟩,⟨Z3319,Z7619,Z3319,Z3319⟩⟩,⟨⟨(R Z491 u90 90),(R Z4944 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5747 u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 Z2515 57),Z6895,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3545,Z7822,Z3545,Z3545⟩⟩,⟨⟨(R Z699 u94 94),Z5047,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1767 36),(R Z5838 u48 48),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2749,Z7106,Z2749,Z2749⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4172 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5364 u90 90) u102 102) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2086 57),Z6610,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4647,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z5469,Z1235,Z1235⟩,⟨(R Z2342 u125 125),Z6812,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3357,Z7707,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z579 76),Z4963,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u96 Z1589 96),(R Z5768 u48 48),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6939,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3620⟩,⟨⟨(R u71 Z736 71),(R (R Z5084 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1829 36),Z5861,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2827,Z7195,Z2827,Z2827⟩,Z3825⟩⟩,⟨⟨⟨Z141,(R Z4303 u90 90),Z141,Z141⟩,⟨(R u93 (R u86 Z1058 86) 93),(R Z5380 u90 90),(R u93 (R u86 Z1058 86) 93),(R u93 (R u86 Z1058 86) 93)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6723,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z7546,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4686,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1361,(R Z5493 u48 48),Z1361,Z1361⟩,⟨(R Z2426 u48 48),(R Z6847 u28 28),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3417,(R Z7748 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z596 76),Z5015,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1659,(R Z5795 u107 107),Z1659,Z1659⟩,⟨(R Z2637 u52 52),(R Z6995 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3668⟩,⟨⟨(R u76 Z791 76),(R (R Z5150 u48 48) u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1914,Z6002,Z1914,Z1914⟩,⟨Z2857,Z7275,Z2857,Z2857⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4049 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R (R Z5174 u48 48) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1990 7),Z6298,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7404,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4539 u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u7 Z1141 7),(R (R Z5400 u48 48) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2213,Z6750,Z2213,Z2213⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7596 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4912 u84 84) u107 107),Z440,Z440⟩,⟨Z1393,(R (R Z5724 u102 102) u107 107),Z1393,Z1393⟩,⟨Z2491,Z6880,Z2491,Z2491⟩,⟨Z3495,Z7798,Z3495,Z3495⟩⟩,⟨⟨(R u30 Z658 30),Z5035,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u36 Z1726 36),(R Z5822 u48 48),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7069,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4125 u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,(R (R Z5316 u90 90) u102 102),Z924,Z924⟩,⟨Z2030,Z6502,Z2030,Z2030⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7453,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4594 u48 48) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5416 u90 90),Z1182,Z1182⟩,⟨(R (R Z2319 u46 46) u61 61),Z6782,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3325,Z7631,Z3325,Z3325⟩⟩,⟨⟨(R Z518 u12 12),(R Z4948 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1571,(R Z5751 u102 102),Z1571,Z1571⟩,⟨(R u57 Z2525 57),Z6900,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3564,Z7827,Z3564,Z3564⟩⟩,⟨⟨Z705,Z5052,Z705,Z705⟩,⟨Z1791,(R Z5844 u48 48),Z1791,Z1791⟩,⟨(R Z2767 u125 125),(R Z7133 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4183 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z976,(R (R Z5368 u90 90) u102 102),Z976,Z976⟩,⟨(R u121 Z2115 121),Z6634,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),Z7497,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4655 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R (R Z5474 u48 48) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2347 u125 125),Z6822,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3376,Z7713,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5003 u102 102) u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u93 Z1595 93),(R Z5772 u48 48),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u116 Z2590 116),(R Z6961 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3639⟩,⟨⟨(R u71 Z745 71),(R (R Z5093 u84 84) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5868,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2836,Z7222,Z2836,Z2836⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4311 u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u86 Z1108 86),(R (R Z5384 u90 90) u107 107),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2180,Z6727,Z2180,Z2180⟩,⟨(R Z3069 u107 107),Z7551,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z386,Z4692,Z386,Z386⟩,⟨Z1369,Z5498,Z1369,Z1369⟩,⟨Z2435,Z6852,Z2435,Z2435⟩,⟨Z3425,(R Z7753 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z620 u29 29),Z5019,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1680,(R (R Z5799 u48 48) u107 107),Z1680,Z1680⟩,⟨(R u116 Z2643 116),Z7009,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3674⟩,⟨⟨(R u96 Z798 96),(R Z5155 u84 84),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z1922 u102 102),Z6026,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2862,Z7294,Z2862,Z2862⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 (R u76 Z803 76) 96),(R (R Z5161 u84 84) u107 107),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨Z1937,Z6078,Z1937,Z1937⟩,⟨Z2868,Z7312,Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4342 u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u86 Z1121 86),(R (R Z5389 u90 90) u107 107),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2188,Z6737,Z2188,Z2188⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7581,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4707,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,Z5504,Z1376,Z1376⟩,⟨(R Z2449 u107 107),Z6862,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3443,(R Z7763 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u93 Z631 93),(R Z5024 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1698 65),(R Z5806 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2648 116),Z7027,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4093 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R Z5181 u84 84),Z864,Z864⟩,⟨(R u7 Z1997 7),Z6358,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2916 116),Z7415,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4562 u48 48),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R Z5405 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2256 36),Z6757,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7608,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4918 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z5734 u48 48) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2503 u128 128),Z6888,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3505,Z7808,Z3505,Z3505⟩⟩,⟨⟨Z680,(R Z5040 u48 48),Z680,Z680⟩,⟨(R (R Z1759 u100 100) u102 102),Z5829,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2735,Z7088,Z2735,Z2735⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4154 u84 84) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R Z5321 u90 90),Z943,Z943⟩,⟨Z2076,Z6530,Z2076,Z2076⟩,⟨(R u121 Z2955 121),Z7467,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4603 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5461 u102 102),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2326,(R Z6796 u28 28),Z2326,Z2326⟩,⟨Z3337,Z7672,Z3337,Z3337⟩⟩,⟨⟨(R Z545 u107 107),Z4956,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5757 u107 107),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u121 Z2544 121),Z6924,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3574⟩,⟨⟨(R u7 Z716 7),(R (R Z5073 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1817 u107 107),(R Z5850 u48 48),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2803 126),Z7148,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4287 u48 48) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5373 u90 90) u107 107),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R Z2131 u107 107),Z6678,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3030 57),(R Z7523 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4666 u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1296,(R Z5481 u48 48),Z1296,Z1296⟩,⟨(R u126 Z2390 126),Z6834,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3385,(R Z7734 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z589 76),(R Z5008 u102 102),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u96 Z1640 96),Z5784,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2611,Z6975,Z2611,Z2611⟩,Z3651⟩,⟨⟨Z758,(R (R Z5142 u84 84) u102 102),Z758,Z758⟩,⟨Z1879,Z5962,Z1879,Z1879⟩,⟨Z2850,(R Z7253 u28 28),Z2850,Z2850⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3898,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R (R Z5165 u48 48) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6202,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2874,(R Z7357 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4363,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5393 u90 90),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2202,Z6741,Z2202,Z2202⟩,⟨(R u126 Z3204 126),(R Z7588 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4723,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,Z5508,Z1384,Z1384⟩,⟨(R Z2453 u107 107),Z6866,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3449,Z7771,Z3449,Z3449⟩⟩,⟨⟨(R u93 Z644 93),(R Z5028 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1704 65),(R Z5814 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2693 116),Z7055,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4103,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z879,(R Z5185 u84 84),Z879,Z879⟩,⟨(R u71 Z2013 71),Z6406,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2928 u128 128),(R Z7434 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4567,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R Z5409 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2287 76),Z6764,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3263 u125 125),Z7614,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4941 u90 90) u102 102),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5741 u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2507,Z6892,Z2507,Z2507⟩,⟨Z3519,Z7818,Z3519,Z3519⟩⟩,⟨⟨Z689,Z5044,Z689,Z689⟩,⟨(R Z1763 u102 102),Z5835,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7100,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4166 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),(R Z5325 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2081 u100 100),Z6574,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2962 121),Z7471,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4627,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5466 u48 48),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2334,(R Z6808 u28 28),Z2334,Z2334⟩,⟨Z3352,(R Z7693 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z576 76),Z4960,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u96 Z1585 96),Z5764,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2560,Z6933,Z2560,Z2560⟩,Z3610⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5081 u48 48) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1823 36),Z5858,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u126 (R u86 Z2816 86) 126),Z7155,(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4298 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u86 Z1053 86),(R Z5377 u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6716,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),(R Z7528 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4675,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1353,(R Z5490 u48 48),Z1353,Z1353⟩,⟨Z2413,(R Z6843 u28 28),Z2413,Z2413⟩,⟨Z3412,(R Z7744 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z593 76),(R Z5012 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5791 u107 107),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2632,Z6985,Z2632,Z2632⟩,Z3661⟩,⟨⟨(R u96 Z787 96),(R (R Z5147 u84 84) u102 102),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1895,Z5986,Z1895,Z1895⟩,⟨Z2854,Z7267,Z2854,Z2854⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3947 u48 48),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z827 1),(R Z5171 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1984 7),Z6258,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2878,Z7378,Z2878,Z2878⟩⟩,⟨⟨(R Z270 u22 22),(R Z4530 u102 102),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1135 7),(R (R Z5397 u48 48) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2209,Z6747,Z2209,Z2209⟩,⟨Z3211,(R Z7592 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z430 65),(R Z4906 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,(R (R Z5717 u102 102) u107 107),Z1390,Z1390⟩,⟨Z2485,Z6875,Z2485,Z2485⟩,⟨Z3472,Z7778,Z3472,Z3472⟩⟩,⟨⟨Z654,Z5032,Z654,Z654⟩,⟨(R u36 Z1715 36),(R Z5819 u48 48),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7061,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4115,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5190 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),Z6434,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),(R Z7445 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4587,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5413 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2313,Z6775,Z2313,Z2313⟩,⟨Z3321,Z7623,Z3321,Z3321⟩⟩,⟨⟨Z493,(R (R Z4945 u48 48) u90 90),Z493,Z493⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5748 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u57 Z2516 57),Z6896,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3547,Z7823,Z3547,Z3547⟩⟩,⟨⟨(R Z701 u94 94),Z5049,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1768 36),(R Z5841 u48 48),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2761,Z7121,Z2761,Z2761⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4174 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R (R Z5365 u90 90) u102 102),Z969,Z969⟩,⟨(R u57 Z2089 57),Z6614,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7494,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4650 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),Z5471,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2344 u125 125),Z6813,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3372,Z7708,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z580 76),Z4964,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u93 Z1591 93),(R Z5769 u48 48),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6941,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3627⟩,⟨⟨(R u71 Z739 71),(R (R Z5085 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1831 36),Z5862,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2828,Z7210,Z2828,Z2828⟩,Z3826⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4304 u90 90),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u86 Z1103 86),(R Z5381 u90 90),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2164,Z6724,Z2164,Z2164⟩,⟨(R u121 Z3055 121),Z7547,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4687,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1363 u28 28),Z5495,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2429,Z6848,Z2429,Z2429⟩,⟨Z3418,(R Z7749 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R u76 Z597 76),Z5016,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u1 Z1663 1),(R (R Z5796 u48 48) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2638 u52 52),(R Z6996 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3670⟩,⟨⟨(R u96 Z794 96),(R Z5151 u84 84),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1919 u102 102),Z6010,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2858,Z7283,Z2858,Z2858⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4079 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R (R Z5175 u48 48) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1992 7),Z6306,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7406,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4546 u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u7 Z1143 7),(R (R Z5401 u48 48) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,Z6751,Z2242,Z2242⟩,⟨(R (R Z3234 u61 61) u64 64),Z7598,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z450,(R Z4913 u84 84),Z450,Z450⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z5725 u48 48) u102 102),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2493,Z6884,Z2493,Z2493⟩,⟨Z3498,Z7799,Z3498,Z3498⟩⟩,⟨⟨Z663,(R Z5036 u48 48),Z663,Z663⟩,⟨Z1729,Z5824,Z1729,Z1729⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z7072 u28 28),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4131 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R Z5317 u90 90),Z926,Z926⟩,⟨(R u36 Z2036 36),Z6506,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2949 121),Z7454,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4595 u48 48) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1189,(R Z5417 u90 90),Z1189,Z1189⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6783 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3326,Z7636,Z3326,Z3326⟩⟩,⟨⟨Z519,(R Z4949 u90 90),Z519,Z519⟩,⟨Z1572,(R Z5752 u102 102),Z1572,Z1572⟩,⟨(R u121 Z2535 121),Z6910,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,Z7829,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z707 7),Z5053,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5845 u48 48),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2769 u125 125),(R Z7134 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4186 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z982,(R (R Z5369 u90 90) u102 102),Z982,Z982⟩,⟨(R u121 Z2117 121),Z6638,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),(R Z7512 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4656 u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R Z5475 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2377 126),Z6824,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,Z7714,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z584 76),(R Z5004 u102 102),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1597,(R Z5773 u48 48),Z1597,Z1597⟩,⟨(R u116 Z2598 116),Z6963,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3644⟩,⟨⟨(R u71 Z746 71),(R (R Z5095 u48 48) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5869,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2838,Z7241,Z2838,Z2838⟩,Z3830⟩⟩,⟨⟨⟨Z194,(R Z4325 u102 102),Z194,Z194⟩,⟨(R u86 Z1109 86),(R (R Z5385 u90 90) u107 107),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2183,Z6731,Z2183,Z2183⟩,⟨Z3071,Z7557,Z3071,Z3071⟩⟩,⟨⟨Z387,Z4695,Z387,Z387⟩,⟨Z1370,Z5500,Z1370,Z1370⟩,⟨Z2437,Z6856,Z2437,Z2437⟩,⟨Z3427,(R Z7754 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z621,Z5020,Z621,Z621⟩,⟨(R u65 Z1689 65),(R (R Z5800 u48 48) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2644 116),Z7011,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3675⟩,⟨⟨Z799,(R Z5156 u84 84),Z799,Z799⟩,⟨Z1923,Z6030,Z1923,Z1923⟩,⟨Z2863,(R Z7297 u28 28),Z2863,Z2863⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z804 96),(R (R Z5162 u84 84) u107 107),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6138,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2869,Z7316,Z2869,Z2869⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4343 u48 48),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z5390 u48 48) u90 90),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2194,(R Z6738 u28 28),Z2194,Z2194⟩,⟨(R u116 Z3105 116),Z7582,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4711,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1377,Z5505,Z1377,Z1377⟩,⟨(R Z2450 u107 107),Z6863,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3445,(R Z7765 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z632,(R Z5025 u107 107),Z632,Z632⟩,⟨(R u65 Z1700 65),(R Z5807 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2649 116),Z7028,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4094 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,(R Z5182 u84 84),Z866,Z866⟩,⟨(R u71 Z2007 71),(R Z6362 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z2917 116),Z7416,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4563 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z5406 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2280,Z6759,Z2280,Z2280⟩,⟨(R (R Z3259 u125 125) u128 128),Z7609,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4919 u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5735 u48 48) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2504 u128 128),Z6889,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3506,Z7809,Z3506,Z3506⟩⟩,⟨⟨Z682,(R Z5041 u48 48),Z682,Z682⟩,⟨(R (R Z1760 u100 100) u102 102),Z5832,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7090,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4158 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z954,(R Z5322 u90 90),Z954,Z954⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6538 u28 28),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u121 Z2956 121),Z7468,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4607 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1207 u32 32),(R Z5462 u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2328,Z6799,Z2328,Z2328⟩,⟨Z3339,(R Z7689 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z573 76),(R Z4957 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5759 u107 107),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u121 Z2547 121),Z6925,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3575⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1819 36),(R Z5851 u48 48),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 (R u86 Z2807 86) 126),Z7149,(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4288 u48 48) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u22 22),(R Z5374 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2136,Z6706,Z2136,Z2136⟩,⟨(R u57 Z3031 57),(R Z7524 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4667 u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u30 Z1305 30),Z5485,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2393 126),Z6835,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,(R Z7741 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z590 76),(R Z5009 u102 102),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u96 Z1649 96),Z5785,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2613,Z6976,Z2613,Z2613⟩,Z3653⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5144 u84 84) u102 102),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1883,Z5970,Z1883,Z1883⟩,⟨Z2851,(R Z7254 u28 28),Z2851,Z2851⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3899,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z819 1),(R Z5167 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6206,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2875,Z7370,Z2875,Z2875⟩⟩,⟨⟨Z247,(R Z4514 u102 102),Z247,Z247⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5394 u90 90),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z2204,Z6743,Z2204,Z2204⟩,⟨(R u126 Z3205 126),(R Z7589 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4724,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,(R (R Z5710 u48 48) u102 102),Z1387,Z1387⟩,⟨Z2481,Z6868,Z2481,Z2481⟩,⟨Z3469,Z7772,Z3469,Z3469⟩⟩,⟨⟨Z647,(R Z5029 u48 48),Z647,Z647⟩,⟨Z1706,(R Z5815 u107 107),Z1706,Z1706⟩,⟨(R u116 Z2694 116),Z7057,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4107,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u22 22),(R Z5187 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u71 Z2016 71),(R Z6410 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),Z7436,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4570,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z5410 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6771,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3317,Z7615,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z479 76),(R Z4942 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5742 u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z6893,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,Z7819,Z3521,Z3521⟩⟩,⟨⟨Z693,Z5045,Z693,Z693⟩,⟨(R (R Z1764 u100 100) u102 102),Z5836,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R Z2745 u61 61),Z7102,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4168 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R Z5326 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6602,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u121 Z2963 121),Z7473,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4631,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5467,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2336,Z6810,Z2336,Z2336⟩,⟨Z3353,Z7698,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z577 76),Z4961,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u96 Z1586 96),Z5766,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6936 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3611⟩,⟨⟨(R u7 Z725 7),(R (R Z5082 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1825 36),Z5859,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2825,Z7163,Z2825,Z2825⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4299 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 (R u86 Z1054 86) 93),(R Z5378 u90 90),(R u93 (R u86 Z1054 86) 93),(R u93 (R u86 Z1054 86) 93)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6719,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),Z7532,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4679,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1355,(R Z5491 u48 48),Z1355,Z1355⟩,⟨(R Z2423 u48 48),(R Z6844 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3413,(R Z7745 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z594 76),Z5013,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5793 u107 107),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R Z2634 u52 52),(R Z6993 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3663⟩,⟨⟨Z788,(R (R Z5148 u84 84) u107 107),Z788,Z788⟩,⟨Z1897,(R Z5990 u28 28),Z1897,Z1897⟩,⟨Z2855,Z7273,Z2855,Z2855⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3955,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R Z5172 u48 48) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1986 7),Z6270,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,Z7398,Z2888,Z2888⟩⟩,⟨⟨(R Z272 u22 22),(R Z4531 u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u7 Z1137 7),(R (R Z5398 u48 48) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,Z6748,Z2210,Z2210⟩,⟨Z3231,(R Z7593 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4910 u84 84) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R (R (R Z5718 u48 48) u102 102) u107 107),Z1391,Z1391⟩,⟨Z2487,Z6877,Z2487,Z2487⟩,⟨Z3475,Z7779,Z3475,Z3475⟩⟩,⟨⟨(R u30 Z655 30),Z5033,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u36 Z1723 36),(R Z5820 u48 48),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7064,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3722⟩⟩,⟨⟨⟨Z35,Z4116,Z35,Z35⟩,⟨Z919,(R Z5191 u84 84),Z919,Z919⟩,⟨(R u71 Z2022 71),Z6438,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),(R Z7446 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4590 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5414 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6779,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3323,Z7627,Z3323,Z3323⟩⟩,⟨⟨(R Z514 u12 12),(R Z4946 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5749 u102 102),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2518 57),Z6897,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3548,Z7824,Z3548,Z3548⟩⟩,⟨⟨(R Z702 u94 94),Z5050,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1770 36),(R Z5842 u48 48),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2764,Z7124,Z2764,Z2764⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4176 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,(R (R (R Z5366 u48 48) u90 90) u102 102),Z971,Z971⟩,⟨(R u57 Z2095 57),Z6618,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7495,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4651 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1244 57),Z5472,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2345 u125 125),Z6814,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3373,Z7709,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z581 76),Z4965,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u93 Z1592 93),(R Z5770 u48 48),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6942,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3632⟩,⟨⟨(R u71 Z740 71),(R (R Z5086 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1833 36),Z5864,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2829,(R Z7217 u28 28),Z2829,Z2829⟩,Z3827⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4307 u90 90),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u86 Z1105 86),(R (R Z5382 u90 90) u107 107),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2173,Z6725,Z2173,Z2173⟩,⟨(R u121 Z3057 121),Z7548,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4688,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1364 u28 28),Z5496,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2430,Z6849,Z2430,Z2430⟩,⟨Z3422,(R Z7750 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z598 76),Z5017,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u1 Z1666 1),(R (R Z5797 u48 48) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2640 116),Z7002,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3671⟩,⟨⟨(R u96 (R u76 Z796 76) 96),(R Z5153 u84 84),(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨(R Z1920 u102 102),Z6014,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,Z7289,Z2859,Z2859⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4082,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R (R Z5176 u48 48) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1993 7),Z6318,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2910 116),Z7407,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4554 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1145 7),(R (R Z5402 u48 48) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2244 36),Z6753,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3255,Z7605,Z3255,Z3255⟩⟩,⟨⟨Z459,(R (R Z4914 u48 48) u84 84),Z459,Z459⟩,⟨(R u96 Z1427 96),(R Z5728 u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2495,Z6885,Z2495,Z2495⟩,⟨Z3500,Z7800,Z3500,Z3500⟩⟩,⟨⟨(R u30 Z664 30),(R Z5037 u48 48),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1737,Z5825,Z1737,Z1737⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z7074,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4146 u84 84) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z938,(R (R Z5318 u90 90) u107 107),Z938,Z938⟩,⟨(R u36 Z2042 36),Z6514,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2951 121),Z7461,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4596 u48 48) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1201,(R Z5454 u102 102),Z1201,Z1201⟩,⟨(R Z2321 u61 61),Z6785,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3327,(R Z7647 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z522 76),(R Z4950 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5754 u48 48) u107 107),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u121 Z2538 121),Z6918,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3569,Z7831,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z710 7),Z5054,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1814 u100 100),(R Z5846 u48 48),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2770 u125 125),(R Z7136 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4271 u90 90) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5370 u90 90) u102 102),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 Z2119 121),Z6642,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z7515,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4659 u48 48),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5478 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2380 126),(R Z6829 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3380,Z7715,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5005 u48 48) u102 102),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1598,Z5777,Z1598,Z1598⟩,⟨(R u116 Z2599 116),Z6964,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3645⟩,⟨⟨(R u71 Z748 71),(R Z5099 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u36 Z1843 36) u52 52),Z5870,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2842,(R Z7249 u28 28),Z2842,Z2842⟩,Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4334 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u86 Z1114 86),(R (R Z5386 u90 90) u107 107),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2185,Z6732,Z2185,Z2185⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7568 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4699,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,Z5501,Z1372,Z1372⟩,⟨Z2441,Z6858,Z2441,Z2441⟩,⟨Z3428,(R Z7759 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z625 u29 29),(R Z5021 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1692 65),(R (R Z5801 u48 48) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2645 116),Z7016,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3677⟩,⟨⟨(R u96 Z800 96),(R (R (R Z5158 u48 48) u84 84) u107 107),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1925,Z6038,Z1925,Z1925⟩,⟨Z2864,Z7299,Z2864,Z2864⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z811,(R (R Z5163 u84 84) u107 107),Z811,Z811⟩,⟨(R Z1946 u46 46),Z6142,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2872,(R Z7322 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4347,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5391 u90 90),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2196,Z6739,Z2196,Z2196⟩,⟨(R u116 Z3117 116),Z7583,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4715,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,Z5506,Z1379,Z1379⟩,⟨Z2451,Z6864,Z2451,Z2451⟩,⟨Z3446,(R Z7767 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u93 Z635 93),(R Z5026 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1701 65),(R Z5809 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,Z7030,Z2658,Z2658⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4095 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z868,(R Z5183 u84 84),Z868,Z868⟩,⟨(R u71 Z2010 71),Z6370,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2920,Z7418,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z309 7),(R Z4564 u48 48),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R Z5407 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2281 76),Z6760,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7612,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4920 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u93 Z1487 93),(R (R Z5736 u48 48) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2505 u128 128),Z6890,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3512,Z7812,Z3512,Z3512⟩⟩,⟨⟨Z683,Z5042,Z683,Z683⟩,⟨(R (R Z1761 u100 100) u102 102),Z5833,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7091,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4161 u48 48) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z956,(R Z5323 u90 90),Z956,Z956⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6542 u28 28),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z2957 121),Z7469,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4619 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5463 u102 102),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2330,Z6801,Z2330,Z2330⟩,⟨Z3341,(R Z7690 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z574 76),Z4958,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5760 u107 107),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u121 Z2550 121),Z6928,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3579⟩,⟨⟨(R u7 Z720 7),(R (R Z5078 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1820 36),(R Z5852 u48 48),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u126 Z2809 126),Z7153,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u29 29),(R (R Z5375 u48 48) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2145,Z6713,Z2145,Z2145⟩,⟨(R u57 Z3032 57),(R Z7526 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4671 u48 48),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5488 u48 48),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2396 u102 102),(R Z6840 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3388,(R Z7742 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z591 76),(R Z5010 u102 102),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5786,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2625,Z6977,Z2625,Z2625⟩,Z3656⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z5145 u84 84) u102 102),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1893,Z5974,Z1893,Z1893⟩,⟨Z2852,(R Z7256 u28 28),Z2852,Z2852⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3903 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z5169 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,Z6214,Z1977,Z1977⟩,⟨Z2876,Z7372,Z2876,Z2876⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4525 u48 48) u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1129,(R Z5395 u90 90),Z1129,Z1129⟩,⟨Z2207,Z6744,Z2207,Z2207⟩,⟨(R u126 Z3207 126),(R Z7590 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4731,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,(R Z5715 u102 102),Z1388,Z1388⟩,⟨Z2482,Z6869,Z2482,Z2482⟩,⟨Z3470,Z7773,Z3470,Z3470⟩⟩,⟨⟨Z652,Z5030,Z652,Z652⟩,⟨Z1712,(R Z5817 u48 48),Z1712,Z1712⟩,⟨(R u116 Z2697 116),(R Z7058 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4111,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z897 86),(R Z5188 u84 84),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u71 Z2018 71),Z6418,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z7437,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4571,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R Z5411 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,Z6772,Z2295,Z2295⟩,⟨Z3318,Z7617,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4943 u90 90) u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5746 u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z6894,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,Z7820,Z3524,Z3524⟩⟩,⟨⟨Z696,Z5046,Z696,Z696⟩,⟨Z1765,Z5837,Z1765,Z1765⟩,⟨Z2748,Z7103,Z2748,Z2748⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4170 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z967 u84 84),(R (R Z5363 u90 90) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,Z6606,Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u125 125),Z7479,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z334,Z4635,Z334,Z334⟩,⟨(R u96 Z1228 96),Z5468,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2339,Z6811,Z2339,Z2339⟩,⟨Z3355,Z7705,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z578 76),Z4962,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u96 Z1588 96),Z5767,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6938,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3613⟩,⟨⟨(R u71 Z733 71),(R (R Z5083 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1827 36),Z5860,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2826,Z7167,Z2826,Z2826⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4300 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u86 Z1056 86),(R Z5379 u90 90),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6721 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z7541,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4683,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,(R Z5492 u48 48),Z1358,Z1358⟩,⟨(R Z2425 u48 48),(R Z6845 u28 28),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3415,(R Z7747 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z595 76),(R Z5014 u48 48),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5794 u107 107),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R Z2635 u52 52),(R Z6994 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3665⟩,⟨⟨(R u96 (R u76 Z790 76) 96),(R Z5149 u84 84),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨Z1908,Z5998,Z1908,Z1908⟩,⟨Z2856,Z7274,Z2856,Z2856⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3967,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R (R Z5173 u48 48) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1987 7),Z6294,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7400,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4535 u102 102),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u7 Z1139 7),(R (R Z5399 u48 48) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z6749,Z2212,Z2212⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7594 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R Z4911 u84 84),Z436,Z436⟩,⟨Z1392,(R (R Z5723 u102 102) u107 107),Z1392,Z1392⟩,⟨Z2489,Z6878,Z2489,Z2489⟩,⟨Z3489,Z7797,Z3489,Z3489⟩⟩,⟨⟨Z657,Z5034,Z657,Z657⟩,⟨(R u36 Z1724 36),(R Z5821 u48 48),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7068,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4119,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,(R Z5192 u84 84),Z922,Z922⟩,⟨(R u71 Z2023 71),Z6450,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),(R Z7448 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4592 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5415 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6780,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3324,Z7629,Z3324,Z3324⟩⟩,⟨⟨(R Z515 u12 12),(R Z4947 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1553,(R Z5750 u102 102),Z1553,Z1553⟩,⟨(R u57 Z2524 57),Z6898,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3550,Z7826,Z3550,Z3550⟩⟩,⟨⟨(R Z704 u94 94),Z5051,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1773 36),(R Z5843 u48 48),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2766 u125 125),(R Z7130 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4182 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,(R (R Z5367 u90 90) u102 102),Z973,Z973⟩,⟨(R u57 Z2097 57),Z6626,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3018,Z7496,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),(R Z4654 u48 48),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5473 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2346 u125 125),Z6821,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3375,Z7712,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z582 76),(R Z5002 u102 102),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u93 Z1594 93),(R Z5771 u48 48),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u116 Z2589 116),Z6954,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3637⟩,⟨⟨(R u71 Z742 71),(R (R Z5087 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1836 36),Z5866,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2830,Z7220,Z2830,Z2830⟩,Z3828⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4308 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u86 Z1106 86),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨Z2177,Z6726,Z2177,Z2177⟩,⟨(R u121 Z3059 121),Z7549,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4691,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1365 u28 28),Z5497,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2431,Z6851,Z2431,Z2431⟩,⟨Z3424,(R Z7751 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z599,Z5018,Z599,Z599⟩,⟨(R u1 Z1672 1),(R (R Z5798 u48 48) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2642 116),Z7004,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3672⟩,⟨⟨(R u76 Z797 76),(R Z5154 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1921 u102 102),Z6018,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2860,Z7293,Z2860,Z2860⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4086 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R (R Z5177 u48 48) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1995 7),Z6322,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2911 116),Z7412,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4556 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),(R Z5403 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2245,(R Z6754 u28 28),Z2245,Z2245⟩,⟨Z3256,Z7606,Z3256,Z3256⟩⟩,⟨⟨Z460,(R Z4915 u84 84),Z460,Z460⟩,⟨(R u76 Z1430 76),(R Z5730 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2498,Z6886,Z2498,Z2498⟩,⟨Z3501,Z7802,Z3501,Z3501⟩⟩,⟨⟨(R u30 Z669 30),(R Z5038 u48 48),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1746,Z5826,Z1746,Z1746⟩,⟨Z2719,Z7075,Z2719,Z2719⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4147 u84 84) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R Z5319 u90 90),Z940,Z940⟩,⟨(R Z2054 u48 48),Z6518,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2952 121),Z7463,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4599 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5455 u102 102) u107 107),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2323,Z6786,Z2323,Z2323⟩,⟨Z3328,Z7667,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z525 76),(R Z4951 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5755 u107 107),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u121 Z2541 121),Z6919,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,Z7834,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z713 7),Z5055,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5848 u48 48),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2771 u125 125),Z7145,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3801⟩⟩,⟨⟨⟨Z88,(R (R Z4285 u48 48) u90 90),Z88,Z88⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5371 u90 90) u102 102),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2126 121),Z6650,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),Z7517,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4662 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5479 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2384 126),Z6831,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3382,Z7717,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z587 76),(R Z5006 u102 102),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u96 Z1637 96),Z5778,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u116 Z2602 116),Z6966,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3647⟩,⟨⟨(R u71 Z749 71),(R (R Z5138 u84 84) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5872,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2848,(R Z7250 u28 28),Z2848,Z2848⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4335 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u86 Z1115 86),(R (R Z5387 u90 90) u107 107),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2186,Z6733,Z2186,Z2186⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7571,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4702,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,Z5502,Z1373,Z1373⟩,⟨Z2443,Z6859,Z2443,Z2443⟩,⟨Z3430,(R Z7760 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z5022 u48 48) u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1694 65),(R Z5802 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2646 116),Z7017,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3689⟩,⟨⟨(R u96 (R u76 Z801 76) 96),(R (R Z5159 u84 84) u107 107),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨Z1928,Z6046,Z1928,Z1928⟩,⟨Z2865,Z7300,Z2865,Z2865⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31964 ok31964)
