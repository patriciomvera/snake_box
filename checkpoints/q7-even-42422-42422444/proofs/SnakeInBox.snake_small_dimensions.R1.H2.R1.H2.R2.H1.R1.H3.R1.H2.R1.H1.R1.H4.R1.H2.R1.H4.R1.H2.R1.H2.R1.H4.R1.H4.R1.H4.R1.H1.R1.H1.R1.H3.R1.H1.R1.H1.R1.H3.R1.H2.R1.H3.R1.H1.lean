import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s38084 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424565) (lf 7305703368091958116372) (lf 155653)) (node (lf 35736342732825) (lf 900805692213133336) (lf 7969930297422576746566) (lf 35736342732825)) (node (lf 1144019320927797406) (lf 918833285802065972) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1826911) (lf 11006705700) (lf 1826911) (lf 1826911))) (node (node (lf 1138699) (lf 3359079) (lf 891813891356016662) (lf 1138699)) (node (lf 10847144912193109417990) (lf 1035940071326973976) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486430125394151096454) (lf 1144040761403949110) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369535652) (lf 7969687068957837836296) (lf 15369535652) (lf 15369535652))) (node (node (lf 11879587985) (lf 11543085067) (lf 747685506053357600) (lf 11879587985)) (node (lf 4228243499) (lf 9150449837458353291292) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082829) (lf 119859653034048) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856913489) (lf 936823496263729160) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1270031589472165898) (lf 2080779) (lf 7305703380186586021930) (lf 1270031589472165898)) (node (lf 1499191) (lf 900814489246040108) (lf 1499191) (lf 1499191)) (node (lf 1794259) (lf 1080989262411497558) (lf 1794259) (lf 1794259)) (node (lf 3227913) (lf 7969786150348663422988) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3473729) (lf 7969885233938512265236) (lf 1335431)) (node (lf 123705863938193) (lf 1026915279751708696) (lf 1071978764487688286) (lf 123705863938193)) (node (lf 869299194305118384) (lf 1080983769416859700) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1008928926708908190) (lf 5534653800828964536328) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 95118293082253) (lf 3473785) (lf 8781541974282720559126) (lf 95118293082253)) (node (lf 12416589989) (lf 1080987063388209176) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874309) (lf 125357748158536) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365720846534) (lf 6272631650169745866760) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12013756563) (lf 864790093561856052) (lf 7969885240535582031904) (lf 12013756563)) (node (lf 62126769446959) (lf 1116978477548617756) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989319) (lf 1144040762075037760) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 8781316788803793485836) (lf 2023603) (lf 2023603))) (node (node (lf 1279039888305635348) (lf 1035937874518523976) (lf 972874283515314224) (lf 1279039888305635348)) (node (lf 105015642742935) (lf 139652607868972) (lf 105015642742935) (lf 105015642742935)) (node (lf 120960373522580) (lf 139654621511800) (lf 120960373522580) (lf 120960373522580)) (node (lf 3195157) (lf 909804097522712588) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 693636812966674454) (lf 2483200005)) (node (lf 15235063971) (lf 139650190983192) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 105565330604086) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 6493920521460625080328) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1187975) (lf 94567060045848) (lf 7453223280784909303834) (lf 1187975)) (node (lf 11745468587) (lf 8486276978811053899804) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 15435874390) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282196226605860044872) (lf 7969759126551875895304) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1237015) (lf 900819990092513334) (lf 7674638258362913259556) (lf 1237015)) (node (lf 132504104607917) (lf 1144046257217339420) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395977) (lf 8855473093253559795784) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307046488) (lf 7010456379322219577356) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 103914386137229) (lf 131950455947350) (lf 111063023288394) (lf 103914386137229)) (node (lf 12953526453) (lf 981884786404933684) (lf 12953526453) (lf 12953526453)) (node (lf 66526426882073) (lf 1144050660229972070) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326235) (lf 8781325800401094754324) (lf 3326235) (lf 3326235)))) (node (node (node (lf 319495) (lf 3277151) (lf 8781388851895389683734) (lf 319495)) (node (lf 99517413499043) (lf 1080969471201902616) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758931077) (lf 1035927976699150390) (lf 13758931077) (lf 13758931077)) (node (lf 1892579) (lf 7231799291609604079624) (lf 1892579) (lf 1892579))) (node (node (lf 2214731789) (lf 819740903148535836) (lf 972878684917268506) (lf 2214731789)) (node (lf 103915460059277) (lf 1144014371379658780) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980291) (lf 131956697071716) (lf 13758980291) (lf 13758980291)) (node (lf 17114734831) (lf 7969849198544423469064) (lf 17114734831) (lf 17114734831))) (node (node (lf 13745439023113) (lf 13690830859) (lf 7305766428382346068006) (lf 13745439023113)) (node (lf 169328347742228) (lf 9150404810258172526636) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085556937) (lf 1144037464345411660) (lf 123709085556937) (lf 123709085556937)) (node (lf 1148553160883421374) (lf 6272640659568023879692) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375596055) (lf 1080989264223535204) (lf 8781541996272953114686) (lf 6375596055)) (node (lf 1432179870104207390) (lf 7379562419573154644020) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 122610245001371) (lf 91269531746326) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 7969714097152671875092) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286731) (lf 3359031) (lf 882806691967041556) (lf 286731)) (node (lf 53328528744465) (lf 1008892084880637976) (lf 8191327255104513048646) (lf 53328528744465)) (node (lf 175926223028256) (lf 8855355988668131672116) (lf 175926223028256) (lf 175926223028256)) (node (lf 1576312652513853470) (lf 13289062470) (lf 1576312652513853470) (lf 1576312652513853470))) (node (node (lf 614411) (lf 3285391) (lf 101165136936982) (lf 614411)) (node (lf 15503515811) (lf 14630436888) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 112163071557696) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 6125039683181291503624) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1204243) (lf 119858311290924) (lf 855785095008075808) (lf 1204243)) (node (lf 11879702699) (lf 8265042150715703230492) (lf 11879702699) (lf 11879702699)) (node (lf 990906280989769924) (lf 1008926176184107072) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1657386792662138928) (lf 999873891047030792) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 120407060603027) (lf 1008911876090232843) (lf 101166479114282) (lf 120407060603027)) (node (lf 170427993604118) (lf 981896880496148524) (lf 170427993604118) (lf 170427993604118)) (node (lf 14698569875) (lf 1117024657037197398) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 891813890684928012) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3195205) (lf 909808495569223700) (lf 1597579)) (node (lf 1008894837821505680) (lf 139649519812632) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 869298094524989600) (lf 8855446060660679245876) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1144036915530023070) (lf 6272523563778688778248) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 112710479093893) (lf 3219847) (lf 936831192845123606) (lf 112710479093893)) (node (lf 828759099600830600) (lf 1080989262411497496) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259970569) (lf 17047289928) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720617126) (lf 7969732104954111623176) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 29138736029715) (lf 119858848161844) (lf 936836690403262496) (lf 29138736029715)) (node (lf 11215908654132681342992) (lf 139652607737884) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448519) (lf 1008916274136924232) (lf 14027448519) (lf 14027448519)) (node (lf 135255098540210) (lf 6493929530858903093260) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 88521223397525) (lf 139651399606344) (lf 891820490707484740) (lf 88521223397525)) (node (lf 7010591510958326464662) (lf 9150593961442522431532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 8855473106447699329120) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 1071933684510949388) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074084997) (lf 3440973) (lf 7010483406417541988374) (lf 11074084997)) (node (lf 12013887651) (lf 704536) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 125356540198966) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890961569) (lf 7305577260705321746440) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1302667) (lf 105562176487448) (lf 6494019610548032061466) (lf 1302667)) (node (lf 1417261) (lf 6715425576528734748700) (lf 1417261) (lf 1417261)) (node (lf 119311039013001) (lf 15034171488) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040681643) (lf 7969786148149640167432) (lf 16040681643) (lf 16040681643))) (node (node (lf 47832446984211) (lf 1026920779659116598) (lf 101166076461092) (lf 47832446984211)) (node (lf 16174686353) (lf 981883686356418604) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 1144046260170129480) (lf 62128917192777) (lf 62128917192777)) (node (lf 136905708208312) (lf 7969687071156861091852) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 8117414157133615939724) (lf 126458468032614) (lf 1071971072872398928) (lf 8117414157133615939724)) (node (lf 1116998273120780468) (lf 1144014372990271540) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526426767385) (lf 87970057289736) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490077) (lf 828747003763834900) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1368199) (lf 3375457) (lf 7969741119849947774998) (lf 1368199)) (node (lf 15369347237) (lf 109956934729752) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 1035947773277290550) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 7969669054559328321544) (lf 1859747) (lf 1859747))) (node (node (lf 3288473609) (lf 918820094950866972) (lf 7453376403172240179226) (lf 3288473609)) (node (lf 103915460010125) (lf 14631010332) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504387) (lf 136354877866086) (lf 14698504387) (lf 14698504387)) (node (lf 132507192058031) (lf 7969876220142187741192) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48929945346057) (lf 1785867) (lf 7674728331454972461094) (lf 48929945346057)) (node (lf 103915996995749) (lf 112161729380396) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709085556881) (lf 8855473095452583051340) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227907) (lf 7674593209172499939340) (lf 3227907) (lf 3227907))) (node (node (lf 12819112095) (lf 139653278654564) (lf 1071961172301643838) (lf 12819112095)) (node (lf 106115691372719) (lf 8412580087702768582708) (lf 106115691372719) (lf 106115691372719)) (node (lf 990912328639266970) (lf 118757322850326) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260715) (lf 7010501419716539875348) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548899) (lf 3162431) (lf 101165002719252) (lf 548899)) (node (lf 87046200935750735069642768) (lf 1116978477548142616) (lf 8781650087062056714310) (lf 87046200935750735069642768)) (node (lf 106115691421857) (lf 1026919677798563892) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025195727) (lf 114362497499206) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1663115) (lf 3457393) (lf 7305793441184017317910) (lf 1663115)) (node (lf 127005875298467) (lf 136347495612440) (lf 127005875298467) (lf 127005875298467)) (node (lf 40136939708425) (lf 125357211287616) (lf 40136939708425) (lf 40136939708425)) (node (lf 1612345848116068390) (lf 7231844327605877866504) (lf 1612345848116068390) (lf 1612345848116068390))) (node (node (lf 1234000593027235859) (lf 1035922481355735084) (lf 936849888300892192) (lf 1234000593027235859)) (node (lf 11745452199) (lf 981896879422406684) (lf 11745452199) (lf 11745452199)) (node (lf 990906280989720716) (lf 8412724209487914467392) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132507191877809) (lf 6124985642184786214924) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 981871590655615114) (lf 1035933476472012864) (lf 936849889374634032) (lf 981871590655615114)) (node (lf 105015777091751) (lf 1008900880974135340) (lf 105015777091751) (lf 105015777091751)) (node (lf 14161584277) (lf 139653010899040) (lf 14161584277) (lf 14161584277)) (node (lf 3326221) (lf 101164465848332) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 972858890352525332) (lf 7158066364012550996100)) (node (lf 1008911880453062800) (lf 918833285130780696) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13624713411) (lf 9150611980239078457396) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 7453115184498247565320) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7526974222789667537028) (lf 94567060045835) (lf 999881587628425238) (lf 7526974222789667537028)) (node (lf 101166882275464) (lf 139653412601880) (lf 101166882275464) (lf 101166882275464)) (node (lf 57730333745161) (lf 125358016593996) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273498697) (lf 7231871349203642138632) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 99516339626131) (lf 1116991672963498036) (lf 999887085186564128) (lf 99516339626131)) (node (lf 132503030849709) (lf 9150593952646429409308) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966972619) (lf 8412724213885960978504) (lf 14966972619) (lf 14966972619)) (node (lf 17114783975) (lf 7969669056758351577100) (lf 17114783975) (lf 17114783975))) (node (node (lf 103914386186389) (lf 139651667558407) (lf 107764488405060) (lf 103914386186389)) (node (lf 9076653869361651826838) (lf 8855473077860397006892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1540279456911376406) (lf 8855473108646722584676) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3408153) (lf 6124994653782087483412) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 8191075027137100775446) (lf 13221601413)) (node (lf 29140078338083) (lf 15435874328) (lf 29140078338083) (lf 29140078338083)) (node (lf 13758931139) (lf 981890284097372214) (lf 13758931139) (lf 13758931139)) (node (lf 1013431976714764448) (lf 8191020976244990836744) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1433735) (lf 123154362794008) (lf 7453250302382673575962) (lf 1433735)) (node (lf 26941055082509) (lf 981883685282676764) (lf 26941055082509) (lf 26941055082509)) (node (lf 972888033719779464) (lf 16644784248) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15973564586) (lf 891813890416492552) (lf 15973564586) (lf 15973564586))) (node (node (lf 84023517546408279781031942) (lf 1116992772206690358) (lf 936838889426518052) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 9150395803058917769260) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298487312) (lf 1117004865827684428) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140204310388959) (lf 7231844329804901122060) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214846491) (lf 1026943867054456843) (lf 122058139566174) (lf 2214846491)) (node (lf 12685058221) (lf 12080300084) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 87970325725196) (lf 16711885001) (lf 16711885001)) (node (lf 3244321) (lf 7969687075554907602964) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 828759098526138390) (lf 79791760533807327459983364)) (node (lf 99517413499013) (lf 1035937872303685656) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687883331) (lf 8486511180285328752694) (lf 56630687883331) (lf 56630687883331)) (node (lf 1603338648727093284) (lf 5903651732698609958920) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 5436219409) (lf 1008892084880637963) (lf 936833391868379162) (lf 5436219409)) (node (lf 846771849111306380) (lf 136349911810076) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388921869) (lf 17047683192) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 7674737322161552801800) (lf 16040911055) (lf 16040911055))) (node (node (lf 48930482233353) (lf 15301640203) (lf 8191246172719034187814) (lf 48930482233353)) (node (lf 103916265447573) (lf 125355869110316) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178546321) (lf 1144050658485141580) (lf 132505178546321) (lf 132505178546321)) (node (lf 3318163) (lf 828755799320117260) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 139653412872294) (lf 891820485338775620) (lf 14966579355)) (node (lf 140200686117023) (lf 7527172400960118521908) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832853197) (lf 12349341728) (lf 14832853197) (lf 14832853197)) (node (lf 3178801) (lf 6494001592850987663380) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 855765300040679444) (lf 1204357)) (node (lf 106113677910173) (lf 900814488306286616) (lf 999913473465630800) (lf 106113677910173)) (node (lf 106115557171377) (lf 139650057027636) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202833862815) (lf 14496366680) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 7674737329858134196246) (lf 80999653353768227677749252)) (node (lf 11208532105) (lf 136354072559640) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745223) (lf 112163608428616) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805726941383) (lf 7969714090555602108424) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14161191059) (lf 139649520590892) (lf 855771897110446112) (lf 14161191059)) (node (lf 16040452263) (lf 9150503880653881835548) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 1144037463540105280) (lf 7449747535) (lf 7449747535)) (node (lf 132507124760752) (lf 7010429357724455305228) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 18143888236565) (lf 109960223178824) (lf 7674737344151785357360) (lf 18143888236565)) (node (lf 135802102669479) (lf 1116987273641639980) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832672917) (lf 139653279334500) (lf 14832672917) (lf 14832672917)) (node (lf 3260687) (lf 7674737324360576057356) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630585349) (lf 3424585) (lf 828747003898052630) (lf 4630585349)) (node (lf 2886000675) (lf 139650056749080) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 1144040761269731380) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738332016672) (lf 5682263782215928414216) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 385055) (lf 126452897726475) (lf 7010483408616565243930) (lf 385055)) (node (lf 10994466657705893576714) (lf 7527046286976412385308) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119310502125765) (lf 17047322700) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642341) (lf 747672311913824264) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10537312389) (lf 12214255623) (lf 7674611236765148987428) (lf 10537312389)) (node (lf 12953460909) (lf 1144039660147474460) (lf 12953460909) (lf 12953460909)) (node (lf 16040845519) (lf 8486529204579442917448) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 6125012663782550487052) (lf 2039929) (lf 2039929))) (node (node (lf 103914654638229) (lf 125353386082390) (lf 108864000032838) (lf 103914654638229)) (node (lf 136901614297269) (lf 1144050656337657900) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769431) (lf 1144046262049177700) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162395) (lf 7674521155976508391444) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862349700968775702) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 105558888153112) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840344261) (lf 9150503894947532996662) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504023779) (lf 6051207670890045292552) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695919) (lf 131950455947288) (lf 8781415875692177211418) (lf 1695919)) (node (lf 1351106279510409228) (lf 8855247889082935050268) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12175202411205714526218) (lf 131956428636256) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129856897103) (lf 999900281473581064) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 100065692762246) (lf 13422362631) (lf 972878685722574886) (lf 100065692762246)) (node (lf 819754100241744018) (lf 981884785868062764) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 132505178595533) (lf 8412724216084984234060) (lf 132505178595533) (lf 132505178595533)) (node (lf 140204243271902) (lf 7305649320498383061004) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2080595991) (lf 1035953267681312868) (lf 7674737351848366751806) (lf 2080595991)) (node (lf 1564735) (lf 126455917625396) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 84672327663636) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162407) (lf 828750302298767380) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9731907717) (lf 3424613) (lf 792716004769005590) (lf 9731907717)) (node (lf 30239724199971) (lf 112155958018072) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217821735768159698950) (lf 8855464076158700388406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369781444) (lf 7010456377123196321800) (lf 15369781444) (lf 15369781444))) (node (node (lf 14026940557) (lf 1080949681536499740) (lf 828753601639006240) (lf 14026940557)) (node (lf 3288719399) (lf 981890282352541724) (lf 3288719399) (lf 3288719399)) (node (lf 1495237412451287052) (lf 8486421113790339317824) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203773452495) (lf 8781541966586139164680) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10330573015638421438472) (lf 16644104312) (lf 8191327237512327004198) (lf 10330573015638421438472)) (node (lf 846777897163571348) (lf 981890283426283564) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 8855378520966094717072) (lf 1080987063388209238) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3514795) (lf 765688909446594572) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104918) (lf 774704900767711256) (lf 972885278631592004) (lf 8191210140627843104918)) (node (lf 1144019871287656622) (lf 8486403092794760036404) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101304989) (lf 10738270240) (lf 15101304989) (lf 15101304989)) (node (lf 3309873) (lf 8781397857995132813332) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3473717) (lf 7674638249566820237332) (lf 286725)) (node (lf 53328528777241) (lf 918820090991050776) (lf 8191291226307494019142) (lf 53328528777241)) (node (lf 1581121) (lf 981896881033019444) (lf 1581121) (lf 1581121)) (node (lf 53332690001999) (lf 12349390886) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 106507) (lf 3457383) (lf 936849887629803542) (lf 106507)) (node (lf 88859811120685952352403462) (lf 1080976068271767576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035937878814244998) (lf 9150666024534118629430) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 8191047997842755108872) (lf 1892455) (lf 1892455))) (node (node (lf 14027071633) (lf 864785690750451723) (lf 7305676353091263610912) (lf 14027071633)) (node (lf 4228243495) (lf 1144019868937879580) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 1026926274868330560) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 8191327221019652587528) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1270031589404983306) (lf 2080907) (lf 7969786166841337839658) (lf 1270031589404983306)) (node (lf 34638307581975) (lf 9150485875051465343020) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728707) (lf 1117018059967332438) (lf 1728707) (lf 1728707)) (node (lf 3260681) (lf 792710507210866700) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3506497) (lf 8191246162823429537812) (lf 1597575)) (node (lf 123708011454621) (lf 1035922479140667416) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194305118368) (lf 139652607934516) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1144037465621479582) (lf 5682227753418909384712) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 112710479126669) (lf 3506553) (lf 8191264178321450680342) (lf 112710479126669)) (node (lf 11879620745) (lf 1117015860944044056) (lf 11879620745) (lf 11879620745)) (node (lf 44535120437257) (lf 126457259802696) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720846502) (lf 7231862342004387381256) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14161240211) (lf 864790088797028363) (lf 8191246169420499304480) (lf 14161240211)) (node (lf 35737416605713) (lf 139648446414876) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449731143) (lf 9150666030031676768320) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 5682272791614206427148) (lf 1859795) (lf 1859795))) (node (node (lf 1279039888305635340) (lf 1080973870792310856) (lf 936853188446388286) (lf 1279039888305635340)) (node (lf 135802505322663) (lf 8412724198492798189612) (lf 135802505322663) (lf 135802505322663)) (node (lf 120960776175764) (lf 8486529217773582450784) (lf 120960776175764) (lf 120960776175764)) (node (lf 3227925) (lf 936825695286984716) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630814725) (lf 3293515) (lf 6125039690877872898070) (lf 4630814725)) (node (lf 11476983971) (lf 12885426200) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 109963377180726) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 828743704423596040) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1302673) (lf 98965106622488) (lf 6272640667264605274138) (lf 1302673)) (node (lf 11611234467) (lf 8855211860285916020764) (lf 11611234467) (lf 11611234467)) (node (lf 119311039013061) (lf 16107044950) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282196226605860028488) (lf 765686710423339016) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 47830433718291) (lf 918834388602028086) (lf 7969786163542802956324) (lf 47830433718291)) (node (lf 132503030833297) (lf 1144050655263916060) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843418185) (lf 9150620998433449492552) (lf 62127843418185) (lf 62127843418185)) (node (lf 136905775325369) (lf 7305604284502109274124) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6936696433977169445004) (lf 136348502523990) (lf 972891881070067792) (lf 6936696433977169445004)) (node (lf 136902151184565) (lf 8264961099116549947444) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526963769417) (lf 1144050660901060720) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391773) (lf 6051225691885624573972) (lf 3391773) (lf 3391773)))) (node (node (node (lf 581639) (lf 3293535) (lf 6494001593950499291158) (lf 581639)) (node (lf 125906229436579) (lf 1116998268757737496) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 139650191245366) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 7305586267904576503816) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288473613) (lf 10470088732) (lf 101165405372442) (lf 3288473613)) (node (lf 103915728511141) (lf 105563585773596) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698520779) (lf 136354743648356) (lf 14698520779) (lf 14698520779)) (node (lf 16175194319) (lf 855758702970912776) (lf 16175194319) (lf 16175194319))) (node (node (lf 48929945346069) (lf 1106006) (lf 855775195645329446) (lf 48929945346069)) (node (lf 103916265447603) (lf 1144014372453400620) (lf 103916265447603) (lf 103916265447603)) (node (lf 132505178579145) (lf 8486529206778466173004) (lf 132505178579145) (lf 132505178579145)) (node (lf 3162371) (lf 6494001588452941152268) (lf 3162371) (lf 3162371))) (node (node (lf 6375858207) (lf 1117018060974129252) (lf 936853183077679166) (lf 6375858207)) (node (lf 1432179870104141854) (lf 7527136372163099492404) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 999920078253867210) (lf 12349259798) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162411) (lf 8191075026037589147668) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548875) (lf 3408183) (lf 891813891221798932) (lf 548875)) (node (lf 53330676293657) (lf 1026906483658555416) (lf 972886378143219782) (lf 53330676293657)) (node (lf 175926222913568) (lf 9150503893848021368884) (lf 175926222913568) (lf 175926222913568)) (node (lf 1576312652513787934) (lf 13960151120) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 1155211) (lf 3309935) (lf 1071957876451164182) (lf 1155211)) (node (lf 12282355879) (lf 123151745466392) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453701) (lf 12885606464) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 6493974564656153624584) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1543675923) (lf 1008900880973791243) (lf 882806692772347936) (lf 1543675923)) (node (lf 11879702695) (lf 8486403079600620503068) (lf 11879702695) (lf 11879702695)) (node (lf 936861435992506508) (lf 1026940574693621824) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657386792661942320) (lf 1071931485487693832) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 120407194820755) (lf 1026926277217255488) (lf 7674737340853250474026) (lf 120407194820755)) (node (lf 1396149973036613654) (lf 8265060173910305767468) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 14564352197) (lf 139654083772502) (lf 14564352197) (lf 14564352197)) (node (lf 3195149) (lf 909828289194442764) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3162439) (lf 7969930269934786052116) (lf 1335443)) (node (lf 1008911880453079196) (lf 12080021528) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4765294659) (lf 1144037462734798900) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 828739306377019400) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 3416479) (lf 8191327228716233981974) (lf 112711552835717)) (node (lf 101166882275492) (lf 1117018059967332376) (lf 101166882275492) (lf 101166882275492)) (node (lf 57730333810761) (lf 13690912844) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870067985174806694) (lf 738665112659066888) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 29139004465171) (lf 1035926879402246196) (lf 8191327234213792120864) (lf 29139004465171)) (node (lf 11216124826914795126800) (lf 8412724189696705167388) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966989007) (lf 1080973869248593992) (lf 14966989007) (lf 14966989007)) (node (lf 17114800375) (lf 828744804203675660) (lf 17114800375) (lf 17114800375))) (node (node (lf 88521223397517) (lf 139651399090187) (lf 909834889216999492) (lf 88521223397517)) (node (lf 9076653869361651925158) (lf 1144037462197927980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641372183) (lf 1144040764222521440) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 5682272796012252938260) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 7305631311597431685142) (lf 13221568645)) (node (lf 15235113123) (lf 1785880) (lf 15235113123) (lf 15235113123)) (node (lf 55530505150469) (lf 131953610063926) (lf 55530505150469) (lf 55530505150469)) (node (lf 123709890896033) (lf 7453151213295266594824) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1433739) (lf 109960223064088) (lf 828755800259641370) (lf 1433739)) (node (lf 26941055131685) (lf 98966515908636) (lf 26941055131685) (lf 26941055131685)) (node (lf 972891882211819716) (lf 15302606948) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15235375275) (lf 792708308187611144) (lf 15235375275) (lf 15235375275))) (node (node (lf 84022336846697872777953286) (lf 1026920779927552054) (lf 7674737337554715590692) (lf 84022336846697872777953286)) (node (lf 132504104607889) (lf 8412526040109193527340) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750363153) (lf 1144050658216706120) (lf 53331750363153) (lf 53331750363153)) (node (lf 16711876792) (lf 8781343810401557757964) (lf 16711876792) (lf 16711876792))) (node (node (lf 8117414155484147122316) (lf 131956026204272) (lf 999917876880851032) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 105565196386356) (lf 12953559221) (lf 12953559221)) (node (lf 12691792317210438467608) (lf 108860778528776) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3522845) (lf 7010456383720266088468) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1630343) (lf 3408225) (lf 8191102048734865047574) (lf 1630343)) (node (lf 12148056197) (lf 119860189790232) (lf 12148056197) (lf 12148056197)) (node (lf 47833655337027) (lf 1080983769551077430) (lf 47833655337027) (lf 47833655337027)) (node (lf 1876069) (lf 8191029983444245594120) (lf 1876069) (lf 1876069))) (node (node (lf 5435957257) (lf 85770967367708) (lf 7674737332057157451802) (lf 5435957257)) (node (lf 846773498580123812) (lf 123155772080156) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8043708269824413548682) (lf 17047535718) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203907735759) (lf 8191237149027105013768) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 18143619751945) (lf 1785995) (lf 882796793409601574) (lf 18143619751945)) (node (lf 103915996995733) (lf 11543429164) (lf 103915996995733) (lf 103915996995733)) (node (lf 132505178579089) (lf 9150621000632472748108) (lf 132505178579089) (lf 132505178579089)) (node (lf 3252619) (lf 7969741114352389636108) (lf 3252619) (lf 3252619))) (node (node (lf 14966595743) (lf 139653278367755) (lf 7674737355146901635140) (lf 14966595743)) (node (lf 106115691372703) (lf 8486367063997741006900) (lf 106115691372703) (lf 106115691372703)) (node (lf 999919527894007962) (lf 10067181590) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391789) (lf 7305649324896429572116) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 1071957876316946452) (lf 77978150488493595035746308)) (node (lf 87046201075363972919820304) (lf 139648445939736) (lf 1071965570348154950) (lf 87046201075363972919820304)) (node (lf 106115691389105) (lf 1035926877187522612) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862875) (lf 118760544075846) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1155085) (lf 3482023) (lf 7674728322658879438870) (lf 1155085)) (node (lf 8486322024707295297670) (lf 17046355992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 131954281152576) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526599) (lf 7305631303900850290696) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10134659219) (lf 1080958476085461003) (lf 972878685319921696) (lf 10134659219)) (node (lf 12819226795) (lf 8412634117704157593628) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 8486511185782886891584) (lf 1695823) (lf 1695823)) (node (lf 16175186128) (lf 6272559594774731063308) (lf 16175186128) (lf 16175186128))) (node (node (lf 981870491076804746) (lf 1080969472745799744) (lf 972878686393663536) (lf 981870491076804746)) (node (lf 105015777091735) (lf 1026915279752052780) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832836805) (lf 1035953273251348580) (lf 14832836805) (lf 14832836805)) (node (lf 3162383) (lf 7969849200743446724620) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3293511) (lf 999880488116797460) (lf 872488965)) (node (lf 1335331) (lf 98961818288152) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 1144039661758087220) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 7969624018563054534664) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7527046280383705464964) (lf 1105931) (lf 1071939182069088278) (lf 7527046280383705464964)) (node (lf 101166882259080) (lf 1117024657037197336) (lf 101166882259080) (lf 101166882259080)) (node (lf 99135754527527676485877828) (lf 126457528238156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642343) (lf 7305658325498614562824) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10537312403) (lf 139650056749063) (lf 1071944679627227168) (lf 10537312403)) (node (lf 12953460911) (lf 1144037461124186140) (lf 12953460911) (lf 12953460911)) (node (lf 16040714443) (lf 8855446071655795523656) (lf 16040714443) (lf 16040714443)) (node (lf 17114783927) (lf 675616916899020812) (lf 17114783927) (lf 17114783927))) (node (node (lf 103914386186381) (lf 139651667558411) (lf 936857586492899398) (lf 103914386186381)) (node (lf 9076653868811560468630) (lf 1144040760732860460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12617996333166656798742) (lf 9150621013826612281444) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3424537) (lf 828744804740546580) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074183301) (lf 3342673) (lf 720658410730946582) (lf 11074183301)) (node (lf 55528357404707) (lf 16107044888) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907840311491) (lf 8855301946572114755638) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976714698912) (lf 666607518621007880) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1695879) (lf 125353386082328) (lf 7674611231267590848538) (lf 1695879)) (node (lf 1351106279510458404) (lf 8264952078723155656732) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 972891882211819656) (lf 2080986) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15168258218) (lf 909828288926007304) (lf 15168258218) (lf 15168258218))) (node (node (lf 100615985488019) (lf 139650191646774) (lf 972867686445547556) (lf 100615985488019)) (node (lf 12148170899) (lf 1144013272941756460) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298454544) (lf 139651667640396) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140204310388927) (lf 7305631306099873546252) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214846487) (lf 1035951068658057312) (lf 130854232637544) (lf 2214846487)) (node (lf 12685058205) (lf 14631206964) (lf 12685058205) (lf 12685058205)) (node (lf 136904298930377) (lf 90169349013516) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277089) (lf 8191048004439824875540) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 7305703369191469744150) (lf 9740205138888510980100)) (node (lf 125906229436549) (lf 1080973869248479256) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687948871) (lf 9150593966940080570422) (lf 56630687948871) (lf 56630687948871)) (node (lf 195719848296484) (lf 6125012661583527231496) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 9731940489) (lf 1026906486007955484) (lf 972862188887408666) (lf 9731940489)) (node (lf 846773498580074636) (lf 17046929436) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 42336231399437) (lf 8265042170506912530496) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 7969885227341442498568) (lf 16040911023) (lf 16040911023))) (node (node (lf 10330573015638421454868) (lf 15436144742) (lf 891803992664358950) (lf 10330573015638421454868)) (node (lf 101716973625493) (lf 126455380754476) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353681) (lf 123159932829782) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326211) (lf 7305676342096147333132) (lf 3326211) (lf 3326211))) (node (node (lf 12819095703) (lf 1117024658043895920) (lf 7969930296323065118788) (lf 12819095703)) (node (lf 140200551833775) (lf 900818887292551220) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832853149) (lf 108862389141536) (lf 14832853149) (lf 14832853149)) (node (lf 3211569) (lf 828753600833699860) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 7305793440084505690132) (lf 1335429)) (node (lf 123705863954589) (lf 94563771711512) (lf 1071971067906293840) (lf 123705863954589)) (node (lf 106115557171361) (lf 1008926175378800692) (lf 106115557171361) (lf 106115557171361)) (node (lf 140202699612367) (lf 14899019870) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 7969885235038023893014) (lf 81000833945388945089052676)) (node (lf 12416589991) (lf 17047437336) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964745) (lf 13422477384) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941351) (lf 8191075019440519381000) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10403111059) (lf 819754097288069172) (lf 7305793446681575456800) (lf 10403111059)) (node (lf 16040583343) (lf 1144026466007744540) (lf 16040583343) (lf 16040583343)) (node (lf 5302214727) (lf 8486529200181396406336) (lf 5302214727) (lf 5302214727)) (node (lf 16174940336) (lf 7305577262904345001996) (lf 16174940336) (lf 16174940336))) (node (node (lf 18143888236557) (lf 119860190306376) (lf 7969885249331675054128) (lf 18143888236557)) (node (lf 135802102669463) (lf 139649520156716) (lf 135802102669463) (lf 135802102669463)) (node (lf 120960776290500) (lf 139653413552230) (lf 120960776290500) (lf 120960776290500)) (node (lf 3293455) (lf 7969885229540465754124) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 7010456384819777716246) (lf 1409392645)) (node (lf 11208532131) (lf 12214255640) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 9150666023434607001652) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401054597152) (lf 5903624711100845686792) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 647199) (lf 136348502523915) (lf 7305631313796454940698) (lf 647199)) (node (lf 10994466657705893576714) (lf 981879287236100124) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 110514274869385) (lf 1785942) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454227529) (lf 8781397851398063046664) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12147990677) (lf 12214919222) (lf 7969759141945038684196) (lf 12147990677)) (node (lf 11879686289) (lf 8855473069064303984668) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 8855464086054305038408) (lf 1712209) (lf 1712209)) (node (lf 206716307046488) (lf 6272586616372495335436) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 121506840682645) (lf 125351037157387) (lf 1071965575314260038) (lf 121506840682645)) (node (lf 12953526455) (lf 100067638165556) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348761) (lf 1144050660095754340) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195163) (lf 7969669061156398088212) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3227993) (lf 7305649325995941199894) (lf 1105927)) (node (lf 11611185315) (lf 119859652853784) (lf 11611185315) (lf 11611185315)) (node (lf 15369576645) (lf 1144026467752575030) (lf 15369576645) (lf 15369576645)) (node (lf 1876195) (lf 6493929528659879837704) (lf 1876195) (lf 1876195))) (node (node (lf 7600842271574581133446) (lf 136348502523928) (lf 7453277323980437848090) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 1144013271868014620) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416455883) (lf 136354475212896) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856897071) (lf 101164197412872) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 100066162565254) (lf 13422878792) (lf 999900283486847014) (lf 100066162565254)) (node (lf 20669964324) (lf 8264961094718503436332) (lf 20669964324) (lf 20669964324)) (node (lf 123709085573321) (lf 8486511192379956658252) (lf 123709085573321) (lf 123709085573321)) (node (lf 140204243271870) (lf 7674584201973245181964) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 4228112411) (lf 1035953267949748324) (lf 7969885257028256448574) (lf 4228112411)) (node (lf 35738356211759) (lf 131953475846196) (lf 35738356211759) (lf 35738356211759)) (node (lf 121510733373595) (lf 108861583835156) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211559) (lf 7010483405318030360596) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13490004101) (lf 3457381) (lf 8781442895090918227990) (lf 13490004101)) (node (lf 56628540203047) (lf 119860458258456) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007083520195) (lf 9150611981338590085174) (lf 127007083520195) (lf 127007083520195)) (node (lf 15369781412) (lf 7305604282303086018568) (lf 15369781412) (lf 15369781412))) (node (node (lf 10805715081) (lf 1116978478555529244) (lf 7305658338692754096160) (lf 10805715081)) (node (lf 4228259887) (lf 8412580074508629049372) (lf 4228259887) (lf 4228259887)) (node (lf 1495239061920055308) (lf 8855355995265201438784) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203773452463) (lf 7969903241739952013320) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269787) (lf 16643981323) (lf 972868785957175334) (lf 1269787)) (node (lf 828761849185206420) (lf 8412580083304722071596) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8855446076609906966672) (lf 1117015860944044118) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3547567) (lf 828759097855049740) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 810733698323546136) (lf 999906876395864132) (lf 1318945)) (node (lf 1144019871287656606) (lf 8855337974269622157364) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1810637) (lf 130852622024736) (lf 1810637) (lf 1810637)) (node (lf 3326257) (lf 828755799856988180) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 548869) (lf 3506485) (lf 792714905257377812) (lf 548869)) (node (lf 53330676293661) (lf 85767678558232) (lf 936857581124190278) (lf 53330676293661)) (node (lf 35738356162593) (lf 8265060178308352278580) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690001951) (lf 11812012080) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 221195) (lf 3309929) (lf 972878684648833046) (lf 221195)) (node (lf 11745419427) (lf 1117004865827602456) (lf 11745419427) (lf 11745419427)) (node (lf 1035941177416278150) (lf 1144046258962169910) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61029942616135) (lf 693629116385280008) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14027202705) (lf 900814492534374444) (lf 7969786161343779700768) (lf 14027202705)) (node (lf 7449468967) (lf 900805693153017884) (lf 7449468967) (lf 7449468967)) (node (lf 121510062301381) (lf 1035933474257289280) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856716849) (lf 972852293282758664) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 87421711769747) (lf 900825487650652224) (lf 792726999885283370) (lf 87421711769747)) (node (lf 170428463505446) (lf 1144024268058198060) (lf 170428463505446) (lf 170428463505446)) (node (lf 1728659) (lf 139653278367830) (lf 1728659) (lf 1728659)) (node (lf 3293449) (lf 8781442889593360089100) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3522881) (lf 891794097059708948) (lf 1204363)) (node (lf 123708011454609) (lf 1080958476085461016) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194305052832) (lf 8412724202890844700724) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9371954918371161129118) (lf 5903588682303826657288) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 112711552868493) (lf 3539321) (lf 7969930271034297679894) (lf 112711552868493)) (node (lf 12416491657) (lf 139653009899544) (lf 12416491657) (lf 12416491657)) (node (lf 57730333745221) (lf 131954818023496) (lf 57730333745221) (lf 57730333745221)) (node (lf 1071983720075411622) (lf 7305649318299359805448) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7748434236364146507923) (lf 900818890580885556) (lf 891800694129475616) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 1008926173768187932) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449862223) (lf 1144046259633258560) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 5903633720499123699724) (lf 1859763) (lf 1859763))) (node (node (lf 1279038238836817932) (lf 1117002667811340360) (lf 972881985465417790) (lf 1279038238836817932)) (node (lf 135802505322647) (lf 8486511174787770613804) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232775721031) (lf 8855464099248444571744) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162391) (lf 8781587004781436207116) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 6493974572352735019030) (lf 9463472261)) (node (lf 12013854883) (lf 13422362648) (lf 12013854883) (lf 12013854883)) (node (lf 42336097181763) (lf 112162400469046) (lf 42336097181763) (lf 42336097181763)) (node (lf 123710025113761) (lf 7010429355525432049672) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1433745) (lf 100064618266648) (lf 7305658335394219212826) (lf 1433745)) (node (lf 11745452195) (lf 9150359765465805717532) (lf 11745452195) (lf 11745452195)) (node (lf 114912455598217) (lf 16643981398) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040878283) (lf 7231916385199915925512) (lf 16040878283) (lf 16040878283))) (node (node (lf 47830836387863) (lf 100064618528822) (lf 792723701350400036) (lf 47830836387863)) (node (lf 12953460881) (lf 98967589650476) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192781) (lf 1144040762611908680) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712122584) (lf 7453178237092054122508) (lf 16712122584) (lf 16712122584))) (node (node (lf 8117288054694580748428) (lf 17046757462) (lf 999913478834339920) (lf 8117288054694580748428)) (node (lf 16711622837) (lf 8855256909476329340980) (lf 16711622837) (lf 16711622837)) (node (lf 53332287234073) (lf 81372987424776) (lf 53332287234073) (lf 53332287234073)) (node (lf 3440925) (lf 6272586620770541846548) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122439) (lf 3318163) (lf 828753600967917590) (lf 1122439)) (node (lf 12148121765) (lf 139650862153752) (lf 12148121765) (lf 12148121765)) (node (lf 15369543813) (lf 1008926175513018422) (lf 15369543813) (lf 15369543813)) (node (lf 15504007331) (lf 7453160220494521352200) (lf 15504007331) (lf 15504007331))) (node (node (lf 5435957261) (lf 10469212171) (lf 7453340374375221149722) (lf 5435957261)) (node (lf 97318390243469) (lf 109961632350236) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198019) (lf 17047519332) (lf 13893198019) (lf 13893198019)) (node (lf 16175194287) (lf 7305793433487435923464) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143619768329) (lf 704523) (lf 8781505954281794551846) (lf 18143619768329)) (node (lf 101716973740197) (lf 105564659515436) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912724066449) (lf 8855464088253328293964) (lf 114912724066449) (lf 114912724066449)) (node (lf 3187075) (lf 7305658327697637818380) (lf 3187075) (lf 3187075))) (node (node (lf 10805829787) (lf 1117018061242564708) (lf 8191327250706466537534) (lf 10805829787)) (node (lf 11732417495893667069982) (lf 981890283963154484) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999920078253867162) (lf 104463671476246) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195179) (lf 720657311219318804) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 936849887495585812) (lf 286739)) (node (lf 53330676293649) (lf 1035913683047514136) (lf 8781623065464292442182) (lf 53330676293649)) (node (lf 106115691421881) (lf 1144026467618357300) (lf 106115691421881) (lf 106115691421881)) (node (lf 12913153249393488019486) (lf 14497022040) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1269899) (lf 3408241) (lf 7305766419586253045782) (lf 1269899)) (node (lf 15503581351) (lf 125351037157400) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964805) (lf 14631305280) (lf 48933166964805) (lf 48933166964805)) (node (lf 1612349146718330950) (lf 828750301493461000) (lf 1612349146718330950) (lf 1612349146718330950))) (node (node (lf 1812111379) (lf 1026915279751708683) (lf 891813892027105312) (lf 1812111379)) (node (lf 12819243183) (lf 9150485866255372320796) (lf 12819243183) (lf 12819243183)) (node (lf 990906280989769868) (lf 1035947773948379200) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13577312605488242360368) (lf 5534689831825006821388) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 711654513434574986) (lf 1026926274868150283) (lf 7969885246033140170794) (lf 711654513434574986)) (node (lf 105015777091763) (lf 8855355984270085161004) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564352149) (lf 139654620708950) (lf 14564352149) (lf 14564352149)) (node (lf 3244301) (lf 936849886958714892) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3211591) (lf 936830093333495828) (lf 1597587)) (node (lf 8265006124671624773776) (lf 864790088797028376) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033746499) (lf 8486529193584326639668) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 7231754255613330292744) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 112711552966797) (lf 3383707) (lf 972859989864153110) (lf 112711552966797)) (node (lf 96768164659336) (lf 139653278367768) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933703852041) (lf 14631403596) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454243941) (lf 6272640657369000624136) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 29139004497941) (lf 1080962874132037643) (lf 972865487422292000) (lf 29139004497941)) (node (lf 11216124835161333678096) (lf 8486511165991677591580) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040730831) (lf 1117002666804428872) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 7305586270103599759372) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914654638235) (lf 139651399639112) (lf 936856486981271620) (lf 103914654638235)) (node (lf 9076653869361651925142) (lf 8855464070661142249516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1540282755513507910) (lf 9150666047623862812768) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3293463) (lf 5903633724897170210836) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 7674566193072293806102) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 15033171992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953832472922519257092) (lf 136351656640566) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709622460577) (lf 7674512142180183867400) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1695883) (lf 9060401176) (lf 7010528444612839030810) (lf 1695883)) (node (lf 26941055131661) (lf 7084360458003596869660) (lf 26941055131661) (lf 26941055131661)) (node (lf 7969930299079227113608) (lf 15436824678) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15973761226) (lf 855785093397463048) (lf 15973761226) (lf 15973761226))) (node (node (lf 84023517438318590189256710) (lf 1035927978913873974) (lf 7969885242734605287460) (lf 84023517438318590189256710)) (node (lf 8855301943827497320592) (lf 8486313016404165951532) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 101553310987325458780586000) (lf 1026932871938097228) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1810621) (lf 828750301761896460) (lf 1810621) (lf 1810621))) (node (node (lf 8117414157133615890572) (lf 136354072682616) (lf 118759604682840) (lf 8117414157133615890572)) (node (lf 12953559213) (lf 109963242962996) (lf 12953559213) (lf 12953559213)) (node (lf 15101272265) (lf 9127657480) (lf 15101272265) (lf 15101272265)) (node (lf 3178785) (lf 7305604288900155785236) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122313) (lf 3440993) (lf 747680008495218710) (lf 1122313)) (node (lf 15369412773) (lf 1008916274136809496) (lf 15369412773) (lf 15369412773)) (node (lf 47834058006599) (lf 139652607950902) (lf 47834058006599) (lf 47834058006599)) (node (lf 195720049893444) (lf 675614717875765256) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 3288604689) (lf 1008892084880637959) (lf 7969885237237047148570) (lf 3288604689)) (node (lf 792728653582860428) (lf 125354795368476) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679437) (lf 136355548954736) (lf 1679437) (lf 1679437)) (node (lf 140203907735727) (lf 882780300735184904) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 48930482233365) (lf 15033491552) (lf 7674737338654227218470) (lf 48930482233365)) (node (lf 99517816152213) (lf 14631141420) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353737) (lf 9150666036628746534988) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260675) (lf 747674510937079820) (lf 3260675) (lf 3260675))) (node (node (lf 10671579287) (lf 1080990363466727526) (lf 7969885260326791331908) (lf 10671579287)) (node (lf 140200686117047) (lf 8855301945472603127860) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305051) (lf 130851950936086) (lf 15101305051) (lf 15101305051)) (node (lf 3440941) (lf 7674584206371291693076) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1106053) (lf 3277119) (lf 7305766418486741418004) (lf 1106053)) (node (lf 87046201075363972919787536) (lf 819749693805658136) (lf 972888577166475338) (lf 87046201075363972919787536)) (node (lf 106115691389089) (lf 1080962874132316212) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195679) (lf 13288407110) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 42333143965709) (lf 3539313) (lf 7969876227838769135638) (lf 42333143965709)) (node (lf 11879637157) (lf 123159932829720) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874311) (lf 136352327729216) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526567) (lf 7453205256490795139080) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10403094675) (lf 1116987274648551468) (lf 999900283084193824) (lf 10403094675)) (node (lf 16040452267) (lf 8486421093999130017820) (lf 16040452267) (lf 16040452267)) (node (lf 5436465223) (lf 8855446067257749012544) (lf 5436465223) (lf 5436465223)) (node (lf 16175186096) (lf 6493920523659648335884) (lf 16175186096) (lf 16175186096))) (node (node (lf 981871590588432522) (lf 1116998269764829248) (lf 101166881767472) (lf 981871590588432522)) (node (lf 135802505339063) (lf 1035922479141011500) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832836757) (lf 1080989269525135460) (lf 14832836757) (lf 14832836757)) (node (lf 3211535) (lf 882782499758440460) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1071938082557460500) (lf 1409359877)) (node (lf 2617548835) (lf 1008905279020367896) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 8855473082258443518004) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 630578721601978376) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 7527046286980976582794) (lf 9060401163) (lf 6272613645666841002010) (lf 7527046286980976582794)) (node (lf 1400875) (lf 139654083772440) (lf 1400875) (lf 1400875)) (node (lf 99135754527523827993837576) (lf 131955086458956) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129454243913) (lf 7674593206973476683784) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12147925139) (lf 139650057429044) (lf 7674593222366639472676) (lf 12147925139)) (node (lf 16174686383) (lf 8486529180390187106332) (lf 16174686383) (lf 16174686383)) (node (lf 14966972615) (lf 9150593976835685220424) (lf 14966972615) (lf 14966972615)) (node (lf 16577781943) (lf 8781325796003048243212) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572230797) (lf 14630838358) (lf 972886383511928902) (lf 121506572230797)) (node (lf 106115288719541) (lf 9150666019036560490540) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777753) (lf 1144040764490956900) (lf 1777753) (lf 1777753)) (node (lf 3490073) (lf 7010438369321756573716) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 8781370837496880168982) (lf 13221666949)) (node (lf 55528894275619) (lf 16643981336) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369543875) (lf 1144019870682710070) (lf 15369543875) (lf 15369543875)) (node (lf 1013431976446263456) (lf 5682272789415183171592) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1433759) (lf 125351036649483) (lf 8191120065332397817882) (lf 1433759)) (node (lf 1351106279510458380) (lf 8412526031313100505116) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 972891882211803272) (lf 125359358771296) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 130857051963562) (lf 936849886690279432) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 819742003734659206) (lf 12886007872) (lf 7969786164642314584102) (lf 819742003734659206)) (node (lf 12282388643) (lf 100067101294636) (lf 12282388643) (lf 12282388643)) (node (lf 114912858317001) (lf 1080983771027472460) (lf 114912858317001) (lf 114912858317001)) (node (lf 140204310257855) (lf 7674566187574735667212) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 4228128799) (lf 1080987063388209163) (lf 7305793463174249873470) (lf 4228128799)) (node (lf 12684992669) (lf 123157382692916) (lf 12684992669) (lf 12684992669)) (node (lf 136354476007624) (lf 9396092940) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293473) (lf 693635713455046676) (lf 3293473) (lf 3293473)))) (node (node (node (lf 9740205143286557491204) (lf 3539297) (lf 7674638250666331865110) (lf 9740205143286557491204)) (node (lf 8412526040113556504708) (lf 1117002666804314136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 1144037462869016630) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603338648727093284) (lf 6272586614173472079880) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 10805715085) (lf 1026906483658555403) (lf 7231862355198526914592) (lf 10805715085)) (node (lf 1433647) (lf 7379562406379015110684) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1144024269400375360) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 8191246156226359771144) (lf 17114718415) (lf 17114718415))) (node (node (lf 10330573011789929414664) (lf 15435874315) (lf 936839988938145830) (lf 10330573011789929414664)) (node (lf 103915996881045) (lf 136350985551916) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855446076609906966728) (lf 125358956118102) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3449251) (lf 7453250294686092181516) (lf 3449251) (lf 3449251))) (node (node (lf 14966579351) (lf 139654083960944) (lf 936856481612562500) (lf 14966579351)) (node (lf 140200551833759) (lf 981894682009731124) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843421) (lf 114359947362336) (lf 1843421) (lf 1843421)) (node (lf 3244337) (lf 7305658332095684329492) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 882786897804951572) (lf 1597573)) (node (lf 123708011454623) (lf 119858310512664) (lf 999917871512141912) (lf 123708011454623)) (node (lf 106115557105825) (lf 1026940573888315444) (lf 106115557105825) (lf 106115557105825)) (node (lf 140202699612319) (lf 15972810856) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 8191246163922941165590) (lf 81000834017446539126980612)) (node (lf 11879637129) (lf 1026943867054456856) (lf 11879637129) (lf 11879637129)) (node (lf 57729259986953) (lf 14631370824) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143297191) (lf 720650714149552136) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013723795) (lf 12080701492) (lf 882793494874718240) (lf 12013723795)) (node (lf 1450033) (lf 1008892084881113116) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 8855464081656258527296) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 7674512144379207122956) (lf 2023651) (lf 2023651))) (node (node (lf 15944730714125) (lf 1008916276754251848) (lf 891809490222497840) (lf 15944730714125)) (node (lf 105015642841255) (lf 1008926174841929772) (lf 105015642841255) (lf 105015642841255)) (node (lf 120960776290452) (lf 1117024663613931632) (lf 120960776290452) (lf 120960776290452)) (node (lf 3522835) (lf 891789699013197836) (lf 3522835) (lf 3522835)))) (node (node (node (lf 2483134469) (lf 3490121) (lf 7305604289999667413014) (lf 2483134469)) (node (lf 11476967587) (lf 918834384642424856) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1144046258827952180) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212113) (lf 6124985639985762959368) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 81605370723245044590002182) (lf 17046757387) (lf 7453205266386399789082) (lf 81605370723245044590002182)) (node (lf 1342097980676988938) (lf 8264916049926136627228) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 119311039013063) (lf 15033172054) (lf 119311039013063) (lf 119311039013063)) (node (lf 66527500738633) (lf 7231889363602151653384) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12147925125) (lf 12214255627) (lf 765702103586127908) (lf 12147925125)) (node (lf 16174686381) (lf 1144040759659118620) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412365) (lf 9150611991234194735176) (lf 53331750412365) (lf 53331750412365)) (node (lf 25233924200) (lf 6493947545257412608012) (lf 25233924200) (lf 25233924200))) (node (node (lf 103914654638221) (lf 125353654517846) (lf 936859785516154954) (lf 103914654638221)) (node (lf 136902151184567) (lf 7084369478396991160372) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882121) (lf 9150666050922397696102) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244315) (lf 8191029990041315360788) (lf 3244315) (lf 3244315)))) (node (node (node (lf 73735) (lf 3162463) (lf 7674584207470803320854) (lf 73735)) (node (lf 12148056227) (lf 1026926274868150296) (lf 12148056227) (lf 12148056227)) (node (lf 13490495621) (lf 119858981945398) (lf 13490495621) (lf 13490495621)) (node (lf 15369789635) (lf 828744803935240200) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187857) (lf 17046757400) (lf 7969786158045244817434) (lf 1187857)) (node (lf 103915728511147) (lf 981884784794320924) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893214411) (lf 17047486560) (lf 13893214411) (lf 13893214411)) (node (lf 13503521126143398363182) (lf 7305766411889671651336) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 819742003734659206) (lf 13422362635) (lf 101166210678822) (lf 819742003734659206)) (node (lf 20669964308) (lf 8412535047308448284716) (lf 20669964308) (lf 20669964308)) (node (lf 132505178595529) (lf 8855446073854818779212) (lf 132505178595529) (lf 132505178595529)) (node (lf 140204243140798) (lf 7969732107153134878732) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6375596059) (lf 1080989263955099748) (lf 8191246185913173721150) (lf 6375596059)) (node (lf 35738356211743) (lf 136351522422836) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245066955) (lf 114359142055956) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 7305631310497920057364) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13490069641) (lf 3506533) (lf 855785094336987158) (lf 13490069641)) (node (lf 10846928735012479320070) (lf 1008918473160097816) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127007486189767) (lf 1144039661892304950) (lf 127007486189767) (lf 127007486189767)) (node (lf 125909249589412) (lf 7453178234893030866952) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 11879456905) (lf 810742494416699403) (lf 7969741125347505913888) (lf 11879456905)) (node (lf 7449485359) (lf 8486367050803601473564) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 9150503900445091135552) (lf 114912724082885) (lf 114912724082885)) (node (lf 9372026984762097385646) (lf 7969930263337716285448) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10404098780955983101962) (lf 2080775) (lf 999890383721447462) (lf 10404098780955983101962)) (node (lf 846776247694688404) (lf 8486367059599694495788) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8855446076609906933904) (lf 139653009899606) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3178761) (lf 7305703363693911605260) (lf 3178761) (lf 3178761))) (node (node (lf 18144022470681) (lf 819740897712504856) (lf 7969903275824812474438) (lf 18144022470681)) (node (lf 1144019871287591070) (lf 9150485879449511854132) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1810589) (lf 12349374500) (lf 1810589) (lf 1810589)) (node (lf 3375413) (lf 7305676346494193844244) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155659) (lf 3522869) (lf 8781442893991406600212) (lf 155659)) (node (lf 35736342700049) (lf 119857236639768) (lf 8781587036667273412678) (lf 35736342700049)) (node (lf 175926223028272) (lf 8412634130898297126964) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393488019486) (lf 13154844740) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 352267) (lf 3342697) (lf 999900282413105174) (lf 352267)) (node (lf 12282290339) (lf 139651667558424) (lf 12282290339) (lf 12282290339)) (node (lf 1035941177349128326) (lf 109964048269376) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029942616103) (lf 6051252706886319079432) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7674638256168252833928) (lf 94567060389932) (lf 792721502327144480) (lf 7674638256168252833928)) (node (lf 7449600047) (lf 981894680399118364) (lf 7449600047) (lf 7449600047)) (node (lf 114912724033677) (lf 1080969471202082880) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792662138960) (lf 8781623031379431981064) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 120407194837147) (lf 105562176667712) (lf 972878685991010346) (lf 120407194837147)) (node (lf 170428463505430) (lf 918828887755554860) (lf 170428463505430) (lf 170428463505430)) (node (lf 14698569923) (lf 1080990361923141718) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 882806691430170636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3547567) (lf 8781541973183208931348) (lf 1335435)) (node (lf 864779649745649808) (lf 1116987273641295896) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 869299194036617376) (lf 8486511179185817124916) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1144037465621381278) (lf 6051162634893771505672) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 95118293049477) (lf 3187075) (lf 8191291199919214952470) (lf 95118293049477)) (node (lf 12416589961) (lf 1035953265466703896) (lf 12416589961) (lf 12416589961)) (node (lf 48933166948361) (lf 136352864600136) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108012517094375590) (lf 7453223270889304653832) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1220629) (lf 98965106901044) (lf 7969930276531855818784) (lf 1220629)) (node (lf 62126769446929) (lf 1026940572277702684) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027448523) (lf 9150503904843137646664) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 6124994649384040972300) (lf 1728691) (lf 1728691))) (node (node (lf 1279039888305586188) (lf 139651399090183) (lf 104465953521726) (lf 1279039888305586188)) (node (lf 135801968320663) (lf 8855446056262632734764) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775720983) (lf 1144039664710877280) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211543) (lf 972854492306014220) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 828750302432985110) (lf 10000343173)) (node (lf 15235080355) (lf 13690830872) (lf 15235080355) (lf 15235080355)) (node (lf 55530505150531) (lf 123157516910646) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709890961617) (lf 7231790284410349322248) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1695889) (lf 1105944) (lf 7453232287984164061210) (lf 1695889)) (node (lf 783720904639398026) (lf 1144008873821437980) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119310502109321) (lf 2080854) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040878251) (lf 7305703361494888349704) (lf 16040878251) (lf 16040878251))) (node (node (lf 47832447000599) (lf 1008906381149601846) (lf 972878685588357156) (lf 47832447000599)) (node (lf 16174817457) (lf 7527082324569524437036) (lf 16174817457) (lf 16174817457)) (node (lf 53331750395921) (lf 9150666034429723279432) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712122552) (lf 7674539165976971395084) (lf 16712122552) (lf 16712122552))) (node (node (lf 8117414157133615939732) (lf 125358956118027) (lf 114361558171728) (lf 8117414157133615939732)) (node (lf 16711688377) (lf 9150404814656219037748) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769369) (lf 82472499068936) (lf 66526963769369) (lf 66526963769369)) (node (lf 3473693) (lf 6493947549655459119124) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1237127) (lf 3342687) (lf 7305658333195195957270) (lf 1237127)) (node (lf 11611185285) (lf 918844280247222296) (lf 11611185285) (lf 11611185285)) (node (lf 8412634141899923931268) (lf 1026940574022533174) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 7674521149379438624776) (lf 1859779) (lf 1859779))) (node (node (lf 2214731785) (lf 900805696441352220) (lf 7969849208440028119066) (lf 2214731785)) (node (lf 103915728511117) (lf 10469687324) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698537163) (lf 131956831289446) (lf 14698537163) (lf 14698537163)) (node (lf 140203907735783) (lf 7674728314962298044424) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 48930482233367) (lf 1785991) (lf 7305793449980110340134) (lf 48930482233367)) (node (lf 101716973740181) (lf 109962706092076) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353741) (lf 9150611993433217990732) (lf 132506252353741) (lf 132506252353741)) (node (lf 3195139) (lf 7453232280287582666764) (lf 3195139) (lf 3195139))) (node (node (lf 10805829783) (lf 139653278367751) (lf 972881980096708670) (lf 10805829783)) (node (lf 1432179319744348190) (lf 8265006135112823734324) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 999920078253801626) (lf 114359276273686) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244331) (lf 6493992585651732906004) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548883) (lf 3522871) (lf 972878684514615316) (lf 548883)) (node (lf 87045020344130017658339344) (lf 1080949679992307736) (lf 999907975907491910) (lf 87045020344130017658339344)) (node (lf 106115691421873) (lf 1008905279020646452) (lf 106115691421873) (lf 106115691421873)) (node (lf 1576312102153994270) (lf 1507432) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 1400971) (lf 3441009) (lf 855766399552307222) (lf 1400971)) (node (lf 15503646887) (lf 131948912230424) (lf 15503646887) (lf 15503646887)) (node (lf 57729259987013) (lf 123158187999296) (lf 57729259987013) (lf 57729259987013)) (node (lf 1612349146718330918) (lf 7010483398720960593928) (lf 1612349146718330918) (lf 1612349146718330918))) (node (node (lf 1812127763) (lf 1026915282369413164) (lf 909828290536620064) (lf 1812127763)) (node (lf 16040468655) (lf 1144024266984456220) (lf 16040468655) (lf 16040468655)) (node (lf 990904631520952460) (lf 1080983770222166080) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657386792259289136) (lf 5682263784414951669772) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 8043492070650799079562) (lf 1026926277485690944) (lf 891806191687614506) (lf 8043492070650799079562)) (node (lf 101717107957927) (lf 1144026467081486380) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832787605) (lf 1026943874973335648) (lf 14832787605) (lf 14832787605)) (node (lf 3260685) (lf 972878683977744396) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3227975) (lf 8781587009179482718228) (lf 1597603)) (node (lf 1008911880453079184) (lf 900818886352863256) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13356277955) (lf 8855464075059188760628) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 7305541231908302716936) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 6346382602072256233604) (lf 9059893259) (lf 8781623039076013375510) (lf 6346382602072256233604)) (node (lf 101166211170440) (lf 1080990361923141656) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874249) (lf 123158993305676) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755045) (lf 828753600028393480) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10182728842672787832836) (lf 1116991672695062580) (lf 8781623044573571514400) (lf 10182728842672787832836)) (node (lf 11879702701) (lf 8855446047466539712540) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 139652608098376) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 7674521151578461880332) (lf 16712130743) (lf 16712130743))) (node (node (lf 86322065875085) (lf 1117004866834595916) (lf 972885284000301124) (lf 86322065875085)) (node (lf 9076626847213796245654) (lf 9150611975841031946284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1540282755513507862) (lf 1144046261780742240) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3326231) (lf 6051207677487115059220) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 7969714098252183502870) (lf 11074117765)) (node (lf 1351717) (lf 15301640216) (lf 1351717) (lf 1351717)) (node (lf 13490495683) (lf 17047142454) (lf 13490495683) (lf 13490495683)) (node (lf 1013431976714764496) (lf 7969660047360073564168) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1302663) (lf 14630838296) (lf 7305676349792728727578) (lf 1302663)) (node (lf 24741897609229) (lf 7527082315773431414812) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 16107913328) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15973761194) (lf 882806691161735176) (lf 15973761194) (lf 15973761194))) (node (node (lf 84023517546408279848181766) (lf 1080963975187660854) (lf 891802893152731172) (lf 84023517546408279848181766)) (node (lf 12282405043) (lf 8855247897879028072492) (lf 12282405043) (lf 12282405043)) (node (lf 101553901283135817486237712) (lf 1035940071327055948) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1802428) (lf 7010483400919983849484) (lf 1802428) (lf 1802428))) (node (node (lf 1302559) (lf 1026943869403299936) (lf 1071975470918910040) (lf 1302559)) (node (lf 12953559197) (lf 112162266251316) (lf 12953559197) (lf 12953559197)) (node (lf 16711950553) (lf 81373255860236) (lf 16711950553) (lf 16711950553)) (node (lf 3211553) (lf 7674539170375017906196) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9739988966106397196292) (lf 3473761) (lf 8781397859094644441110) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 1026930672914726936) (lf 15369281669) (lf 15369281669)) (node (lf 56630687899719) (lf 8412724203990356328502) (lf 56630687899719) (lf 56630687899719)) (node (lf 195720049893412) (lf 8781325793804024987656) (lf 195720049893412) (lf 195720049893412))) (node (node (lf 5436088337) (lf 1008892087498440732) (lf 909811794104107034) (lf 5436088337)) (node (lf 846773498580123788) (lf 131951865233436) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535388921925) (lf 17047617648) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718439) (lf 8781532959386884407304) (lf 17114718439) (lf 17114718439))) (node (node (lf 48929945329673) (lf 15301640199) (lf 7969885243834116915238) (lf 48929945329673)) (node (lf 103916265447589) (lf 123156845821996) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085524113) (lf 1144046260438564940) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293443) (lf 8781397853597086302220) (lf 3293443) (lf 3293443))) (node (node (lf 12819095707) (lf 1117019160485757030) (lf 8191246189211708604484) (lf 12819095707)) (node (lf 140200686117039) (lf 1144019870548492340) (lf 140200686117039) (lf 140200686117039)) (node (lf 1810651) (lf 91270202834976) (lf 1810651) (lf 1810651)) (node (lf 3522861) (lf 8781388850795878055956) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138821) (lf 3309887) (lf 8191210134026410508308) (lf 1138821)) (node (lf 87046201075363972785569808) (lf 11543085080) (lf 972891875701358672) (lf 87046201075363972785569808)) (node (lf 106115691323553) (lf 1116991671688151092) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202833862863) (lf 13959495760) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 42334217805837) (lf 3252619) (lf 882787997316579350) (lf 42334217805837)) (node (lf 12416508069) (lf 125358956118040) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453641) (lf 17047224384) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 7674566185375712411656) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12013707411) (lf 1116987274916986924) (lf 101165808025632) (lf 12013707411)) (node (lf 12819226791) (lf 8855355975473992138780) (lf 12819226791) (lf 12819226791)) (node (lf 6376005711) (lf 9150593972437638709312) (lf 6376005711) (lf 6376005711)) (node (lf 132507124760752) (lf 828743704692031500) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1286173) (lf 139650862735424) (lf 7969849220534656024624) (lf 1286173)) (node (lf 101717107859607) (lf 1080958476085805100) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564237461) (lf 1117018066544164964) (lf 14564237461) (lf 14564237461)) (node (lf 3244303) (lf 7453376395475658784780) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3408201) (lf 6272586621870053474326) (lf 2483101701)) (node (lf 2885984291) (lf 1026919677798285336) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 9150620987438333214772) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457250336) (lf 5534689829625983565832) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 7527046286980775231620) (lf 123154362793995) (lf 828750302701420570) (lf 7527046286980775231620)) (node (lf 25841543503907) (lf 94568469331996) (lf 25841543503907) (lf 25841543503907)) (node (lf 114912455614661) (lf 136353133035596) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500755017) (lf 7969741112153366380552) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 99516339626117) (lf 139650056749067) (lf 7305676355290286866468) (lf 99516339626117)) (node (lf 132504104607919) (lf 8855464061865049227292) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040714439) (lf 1144037464076976200) (lf 16040714439) (lf 16040714439)) (node (lf 1144050661371723958) (lf 6051225687487578062860) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 88521223348365) (lf 123154362794070) (lf 999907981276201030) (lf 88521223348365)) (node (lf 12416639157) (lf 1144046258291081260) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348809) (lf 9150666049822886068324) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522841) (lf 7305586274501646270484) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 6493992586751244533782) (lf 13221798021)) (node (lf 55528894341157) (lf 2080792) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758963909) (lf 8265060179407863906358) (lf 13758963909) (lf 13758963909)) (node (lf 1013430876934635680) (lf 5903633718300100444168) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1695903) (lf 126452897726488) (lf 765696606027989018) (lf 1695903)) (node (lf 1351104630041640972) (lf 8486313007608072929308) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1663051) (lf 126458870415456) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 972878683709308936) (lf 1957999) (lf 1957999))) (node (node (lf 86871553228934) (lf 12885426187) (lf 936849888703545382) (lf 86871553228934)) (node (lf 12282388627) (lf 7527091331768779194412) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573325) (lf 139652608131148) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773386943) (lf 7969714092754625363980) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375612447) (lf 1117015861950873696) (lf 7674728344649111994430) (lf 6375612447)) (node (lf 864795044384964764) (lf 125356405981236) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 122610379350219) (lf 82473304375316) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195173) (lf 6125039689778361270292) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205143287027277830) (lf 3391845) (lf 7969786155846221561878) (lf 9740205143287027277830)) (node (lf 1368103) (lf 139651399090200) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 8486529194683838267446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909316706469) (lf 828747002958528520) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11879456909) (lf 1035913685262712860) (lf 738678306798600224) (lf 11879456909)) (node (lf 3288719403) (lf 864776896133988380) (lf 3288719403) (lf 3288719403)) (node (lf 1495239061920104516) (lf 8265060184905422045248) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 17114718383) (lf 891787499989942280) (lf 17114718383) (lf 17114718383))) (node (node (lf 10330573015638421454856) (lf 16107044875) (lf 8781587019075087368230) (lf 10330573015638421454856)) (node (lf 846777897163571364) (lf 17047060524) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8265082710607389065360) (lf 1026943867054456918) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3482023) (lf 7969759128750899150860) (lf 3482023) (lf 3482023))) (node (node (lf 14966841503) (lf 139654620831864) (lf 8191327254005001420868) (lf 14966841503)) (node (lf 864796144030826654) (lf 8412616116499787612212) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305037) (lf 118757993938976) (lf 15101305037) (lf 15101305037)) (node (lf 3260721) (lf 747678908983590932) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 7674737328758622568468) (lf 1204359)) (node (lf 106113677893777) (lf 1008900880973791256) (lf 1071975465952804952) (lf 106113677893777)) (node (lf 106115288670369) (lf 1035947773143072820) (lf 106115288670369) (lf 106115288670369)) (node (lf 1144037465621479630) (lf 5460866824533992112136) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 95117487743109) (lf 3449251) (lf 891795196571336726) (lf 95117487743109)) (node (lf 12416508041) (lf 1035951066443415576) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852101) (lf 123158724870216) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805189808295) (lf 8781370829800298774536) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161207443) (lf 12080021515) (lf 7674737335355692335136) (lf 14161207443)) (node (lf 35737416622125) (lf 1026906483659030556) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731147) (lf 8855473088855513284672) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 666609717644263436) (lf 2023635) (lf 2023635))) (node (node (lf 18143888187405) (lf 1026930675263766600) (lf 7969930285327948841008) (lf 18143888187405)) (node (lf 100617327796375) (lf 1035947772606201900) (lf 100617327796375) (lf 100617327796375)) (node (lf 118761350267028) (lf 139654084640880) (lf 118761350267028) (lf 118761350267028)) (node (lf 3178773) (lf 8781541968785162420236) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 7969687076654419230742) (lf 4630618117)) (node (lf 12013838499) (lf 1026920777309929496) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 1144050656874528820) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212065) (lf 6272559592575707807752) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1187979) (lf 85770966892568) (lf 7674566195271317061658) (lf 1187979)) (node (lf 1342097980609806346) (lf 8412490002516081475612) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912455614601) (lf 15301640278) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642313) (lf 7305676339897124077576) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 810733704834072708) (lf 864791193073483830) (lf 7305703376888051138596) (lf 810733704834072708)) (node (lf 106114751766673) (lf 9150666010240467468316) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750412361) (lf 1144039663100264520) (lf 53331750412361) (lf 53331750412361)) (node (lf 25233924184) (lf 828747003226963980) (lf 25233924184) (lf 25233924184))) (node (node (lf 121506840682637) (lf 126452897726550) (lf 972888582535184458) (lf 121506840682637)) (node (lf 16711622839) (lf 819754093999734836) (lf 16711622839) (lf 16711622839)) (node (lf 48934106505241) (lf 1144046262183395430) (lf 48934106505241) (lf 48934106505241)) (node (lf 3277083) (lf 675621314945531924) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3211615) (lf 738672809240461334) (lf 188423)) (node (lf 15369281699) (lf 1035933474257109016) (lf 15369281699) (lf 15369281699)) (node (lf 15369609413) (lf 1026920777310191670) (lf 15369609413) (lf 15369609413)) (node (lf 15369789603) (lf 7010438362724686807048) (lf 15369789603) (lf 15369789603))) (node (node (lf 1140957193) (lf 774704900767711243) (lf 891813891624452122) (lf 1140957193)) (node (lf 103915460059301) (lf 8264961085922410414108) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410282221763) (lf 126459138850916) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194343) (lf 7674701293364533772296) (lf 16175194343) (lf 16175194343))) (node (node (lf 18143619768341) (lf 13422911560) (lf 1071957877524906022) (lf 18143619768341)) (node (lf 169328347742228) (lf 8855256905078282829868) (lf 169328347742228) (lf 169328347742228)) (node (lf 132506252353743) (lf 9150593979034708475980) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203706269886) (lf 738667311682322444) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 4228112407) (lf 1080989262411497483) (lf 891817186803892286) (lf 4228112407)) (node (lf 11732417495893667069982) (lf 17047126068) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245066907) (lf 87970996813846) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 7674566191972782178324) (lf 3260711) (lf 3260711)))) (node (node (node (lf 900799099506311300) (lf 3539301) (lf 882806692101259286) (lf 900799099506311300)) (node (lf 10847144907794593103878) (lf 1026932871938015256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 927851487757353094) (lf 8855473083357955145782) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 125909249589412) (lf 7674539163777948139528) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 14026940553) (lf 819749699241558060) (lf 8191102054232423186464) (lf 14026940553)) (node (lf 3154468903) (lf 8855301932278463594524) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301387) (lf 1144026468423663680) (lf 121510062301387) (lf 121510062301387)) (node (lf 1974385) (lf 8191291192222633558024) (lf 1974385) (lf 1974385))) (node (node (lf 10404098780955983101962) (lf 2080903) (lf 8781650069469870669862) (lf 10404098780955983101962)) (node (lf 846777897163456660) (lf 9150449846254446313516) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8855446076609772716176) (lf 1035953265466703958) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3211529) (lf 7674638245168773726220) (lf 3211529) (lf 3211529))) (node (node (lf 53328528793625) (lf 10469212184) (lf 909835983359918150) (lf 53328528793625)) (node (lf 9371810785588483047582) (lf 1144024268595068980) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14832738461) (lf 114360215797796) (lf 14832738461) (lf 14832738461)) (node (lf 3391797) (lf 828759098391920660) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p38084 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76c3df817c8fc71f8c15f47e58fe61f92930c64524c14e0e326822a890f01ac243538183d618a23dfc7bf057d4dfe321937d83d6189a9bdd2770c4d1fa6370875e8f7f1fa43df5379820615e240bc865102d4b46181806103b60f7c3ee92d0a6ef1d34210537587ce1f763ee889710254dce38f875c908b206442253338ac614223dcc8a70f711f8600993330fc14dc6085815f02954dbe04681f126cd4db608a8030a597079c06d52478096491a05ec0bd0e0a4b2a9b5c2d126d3038c967427f80c209fa997c0bd265e21823ccc79901794d9e08293658a56036a9b1c33301b54d8619a80daa6bf20ac3be4895912a209c412840aa5e74bcc05e535d85fe4b429abc82d108322a442052f5811e0c2406d43438686036a417c10104511e5e05e92f502991e4e05e87930f2e229c44b877d105e4d5c23a535b874210029acc0690616036a98ec1db010a4c729abc00500e54d561c187aca6a714e4314531d821e0e0c98e484f806602723b5c0e90a421a243b5454f909e153a9a8c0bd0f26229c3be8072a69f01740b2814c8ed7127402e876aa69b1e4c05e52cba5960cb2969d2d304fd4d2e0a38cc6a6931e043fa407780ba01da9a3c16501ce0be43d652ff80ba4b2296dc40506591eb602e87ad10ca1f8413e800d00064b6a3d6c05d0f0a1eb497f52f3a5e60a0240ac88910294b7e05e92df04294d163d487bca5c7004c05e92e30ecd4d0e089933ea68303642be533f80ce07d40ab41558226055241ac81910691e563ca80bca67b0c3c389533ba66a102a99cd31f041d4cde3c0878c8573021c15c47e991121fa2982c08b01ee0b949825335913a207a999c8650edd4cc69708212a65f22243cc532d8afe18d244ec89f11391e6e3cd80bca4f7057c1ae47e38fc649ec194532b852a0eaa994c6af246d4b1e07a92c68f431e84454877ea64f14b406d5325863a0ac23b8c0f30ee1055603381f307260552991c8a70fc54c8644b87dca63f1f443c0c8970f014c560309314a63b017c05e92f502a14c6e081864d045d4c661ad92b1a5621cf298bc04724e54c5601a806e8f1722a43c552cda59a0caa982c04f015d0aee043806104724c1415d87db262722a43f252f3a5e61f72988c22308514c3e0309304a5df07440cd80bd01361e4c45387888fb3038c168832a8ee3022c02280ae8ecb1f643f087650ee21df441992eea61b1e5c05e476b817a1e4c3cb87650ed61df441792efa5de01ca985c897105d4c260f980670726056a983c7e110ca20ca982c23904fd4c0e21685ab08f14c0608792f0a5ff01bc000814aa5fb026497dc3290f161fce45487f2a5f3024429380daa5ef4bd405e52f1a5e202f23d4c8970f514bd63d492f3912e1e5a978c7990f56052a3fcc7710ff14bbe0028476a58f022c0db92c68f4b229c3d252ed80be00dc0738165259301bc05e92c90ef94bae44487bea5d312dc23352e783b2052a972c8a70fb11eee45487ba9057229c41552e391521e52970c0bd25bf4b243e64191811a064296ec11302a94b6e0a5806f25b31e94453877ca5af1f3c45487a0a5ab1dc43f052d38fc202f43b8879aa5a308e413e52cf86524b3605e92cb8fe24b264538792a58f013405752c58186224606284008eef1ddc44852c384da4a0a0cac08d03290fee29a862887f30fec06a83f8a5831b9c3ad52bf88ae203e2fd859a8ef71dec4074245848a091c39450a1a142419c343909ea57b1cac95dc3c70e8d4ae62e88744a56f01f426752b5840618d2959c0a30a214ac644d87ff91561ffa3bac89d0eea207c20352af863a101a956c34f06f14aae11f80308ef321c43bc882308114aa610584089037206c404c8ad10114a9e1028408a54b17c43a752a3828e0e1a950c56b0e2d4a7e395875aa53b040c21447b58ef21ed242ac8ad10a94a6e3e28801913e200294cc34b066e036a94bc5bb028e16ba94ac3cf0e9d0c9e18982c6840f0c9c103840aa5271c74948c5cf0e894a3e2f884e30a114a3639d928b8c6615fe44e889f10d915d62ba80c70afd4a2611e82df058d4a1e3a685f5045608a40f48420a50b0db408b813ea49f10dc9275283878235ae1e583769acf044c09f4d639ac6359c35686b91ad5359e6b686af1ad1358e6b38d650d66358a940d2811dfa12547795281a4ea3c0424c8ef0a4ff0cac93ec7d924f7229c3f84811914e204293cc3cd0e9d49de06380d7045149d625584931ded11fe035847ea4e7019407d807ea4e320c43d5c8890f5549be06680d3006108fe11f82410e5149b6035852f08fd49ae395861ea4d30dcc09f52678e261c6c18792658a72036a931c5f70a194986295925f83d6188292ec0fb03ce08a292dc0fb00ca131c03f485d914e2172118c5f70a2108ae11880c3045549662e9874aa4af14ac2be525581aa08b2929c1010699494618786fca49f024429784eaa49b192c3a7524b8c7a1d3a924c26d0d0118fe0f582290c7e1d3a922c09108624912311c52900d612dc21784808c3f188c06b861ea48f019407f84c500fd491627e852709d5490e2e3873ea48317fc91fc3d50e9d48f61e7923b8bfe1d3a91cc243058d48de39e92358cde48ce44d8877915621da918c55b0ade036a917c5c10e7d48b6091818ea457160c2c28030a4530c94387522784860c4414942d3864a0b4a912c5430a92357a911c46f0965) (ReplayFast.packedGroup 6 0x4a22a49c5cf290d524607c857aa91f10dc240548d81f202caa45c7450e3a19eaa44c80706b5521e2f785810b39521622184f8a90721dc33654818b021682a3fc45f0b4151f61a38714a8f70d1c213547988b6168aa3bc3cb04da0dfaa3ac56d0cad51ce1e5874ea8e30d3c1bd546f87960de2a36c45f0cfd51ae30085e4a8d3196c36654678446108aa1dc5f12875519631d857f0e7d518e22d8678a8c3228c39f545f868e10a2a2ec20b0c75516e221866ca8b304e42d054578cbe197401854558b721cfaa29c5810bc50d0e38f85e286630cc41a154518dda1bac06d9445289f15cc329544d8dda036aa25c6e10eb1512639f9447a66a1022a22c2210436036aa21c101044d51062de873ea87f04ec1be543d864a0b52a1dc4e30bc550e61ec8408a86f196c33d54358dc21c4aa19c339084150c60428083034708140d152d58bde1d3a419c52b0ae6036a3e3c84b0f8d0026030883326164b54986800904fd50be04580f501b550b62f885e8a85710bc25c847ea853014405853d382064f4a416c78b10594d7e23b935f00e549c60f5810326c9054602f85ab111649c40a854258076017c0709425110e1e943c45427a0f212748395425833e0262a11c6610d9950862fc81cca83f0114058541d83da046c0c6541b8bbe48b2a0cc1210319505e20281d5267150560ef83830295504e08a81e503520632a08c0e5007e13d404e540f831a064409185e2a81b1df4039540ba49a08aaa04c1f302ad501e9db86fca70b19a49c247e78a56189a349c6930d321ca215fc23905fe0afc3f3932107064d72a02c5fd0e9d500e186834ca8031ccc3ac53ff887610e439453fd87a60dda9fdc5f70a114fe620e874ea7ef06fc9fac1bd0e9d4fce2948480a7e317f40e443df902a0f7a9f7c6eb0eb14fb61a78376a7d71df428b883ea7d3191411753e788321d3a9f2c053022649a29f1c6f50eb14f8632d8678a7bf1b8436853dd821e05fa9e1d32127854b2e03392caa7b713b404d53d981be4f5e019806ea7ab03642bb53d38c8a08b29e8c1f707ed4c8e18087b926464f3c00682bea79f076c0bf53cd861a07dc9b3526583ee49929e5c6fd2793198436953c7885611d29e2c6e301b54f0e1c0935ca783084404d878b0f9d4efe019819b26714e8629c93a0a77b14d42435265863649929ddc53509094ee632d86d2a76f198435353b5a63e08429d9c42f276314d423f53a18eae4e829d7c52927494eb61c083f69f4317ec2ce4f979f2e1a247d053ab8a5211fa9d4c5290aed4e9e174874ea74b10bc23f53a3805e119a2a7c83f0a9d4e8618d86fca73f00ac13a5345829a4d140bf539d83ee18829c6d38d07ed4e6e369865b0cd209d29ccc42f090d4e5e0f9815aa72b17ec3a75393847e09d29c8c78100e54e3e29b842f09014e3618d8758a71714a424353718ada1c6a9b5c5630e354d3e3ab8626a69b1d5c18d83fea68f00ac08e837904e94c763c0806e8fc703e428380b2846f021c16582370fc54b6696c806ea60f17dc1164433886a10cc394530383ba20fa973c06f25b24b9a97ec2f924eb038c01e82d124e94bce0818576a5df044c0ab52ed8912175296dc7b902fd0ec6990827c87530ea439083b0a5a74c1c23b52878f7605fa3f1c2f70fc549d604192fc915b020c9b548ab80c24b4a454c06125e5229e07092ee8ed70be43b5476580c61d9244fc1d325d905f6180817c912f0bec96d489386064c72445c51d260522262fe9286910f074c9b8488583a64d3a441c1d3268d213e041884e85770bfc15d4879895a49d2039c05d00e501be02e806e80eb017403a407180ba01c213ec06104f90276041809c82ff02140bf4183810a060a23bc06308ed0266041809888eb018c23a447980c611e20c0c08503010a0e030828285030184140415180be05420a6c05f0299053e02f814e8297017c0a544d98112136204dc08301350afe04382be857b021c15e4857913e215a41cc89f1071203644f880c8f67227c3d94873913e21e2423c8ab108d1fae45587ea8f8722ac3e14769912e1da242dc89710b51e8e44b87a2907f229c9a64763914e1d8a413c8a7107d04464138110904b209c4124807904e201a3f7c8270fdd1f2e41387ca8f6f209c3db487190e621c242cc87310b12136439884c907b21cc41e47c990e61f22440c8931105212e449884a9077224c41d487b912621ea433c8ad1101206640c888690cb206443348539032214a430c865111520a643288848faf222443047d391121f4a3b3c8a90ecd1e7645488288ee722a43eb41118f3a0442009c77300251dbe3b780128edb1db400947698ed2004a3b3c76700251d8e3b18012a673039c02e933887bf076c18083dea6bb01849ae52e7821e017c97353898e5a4ae2193c08f064d4a160299284a513023c94444eb812213aa05bc08b016d02ce04580b2852701a414942c7811e0b1a91cc08f24711206035848082bb019c0ae407f80ca01fa058c08b016102be04580ae816b022c05a415780ce055a916c08d2459063e046818e831b02340c64193811a064a241c06b090512160358484a70f1cb43a2526d886e49b292dc04b24b5489e0349226a6734ce403752dd80ce4b729c2c66700614c56089815980ce05623f9c0e9262907161e682ea82b7019c0ad41c3838a1d340e147bf80ce079c0ad417d810e)) (q (ReplayFast.packedGroup 6 0x251c4c8806b00ce01942e88987130a051cacf4947ab1e1cac95d83bf2b5a24fcac987a11316264c06980c100ce17444c389850afa051c35d90a8927f251c105893eab5b052406780c10e56563c95d822f077e034c035806900ca3a2474e8e971d261a24ad6894d0f4217442be55ad8e56563c1df80cf01824aec117814900ca3a6cad6806b1d263a740348e890d12019c72b8383028e3a3c3ab86a9137d56b6032806b1d263a740348e890d12019c72b88c511ae0e0c35487571d1d56ae3ff835cab530c741564fb180d601a4033816502d63ec47db86891f7d56964ce88cb0416261288cc383223142360b2816b1f713f6e1ae880110d9052606780c10e56563c95d822f077e034c03580670ba205242be87a12b4a3f6c4e988d7132225344df820b028e414c24e904a9fb7569406980c10aee15f4067822f00d6019c8468fdb20a6427c23795972b4f26dc10589869fb7569406780c1045e034403580691fb60594462959722e60e0c1fb91de9fb701ac034913122024494345849108de565c899911d128a05843ab859707063f6a846c0cf018208bc03586b1093a12a484695a72236165c22f8fdd02c2234aad3c0d1019e01ac0348165118a234c22f9167284f0e0c1fb91d4a11b12a424e86b100d601a4033909d2096428484887110eae117ca13908d080a262aad2c0cf018208bc035806900ce26744658985128226644d0820b2b47051c82190532b431a2482547a180d601a437386a88293033c060822f00ce1e840a4899d119626144a089990416051c82647a180d601a4033921922ea4814854912902ca2314acb83830d521d5c8f14149819e0304117806b00ce12742549099223e47ac07381650b2e234446488c5119a407c1028149006a04bc3d0806eab3f11bc731559d87a648eaacdc5f30e9d5666035806700ca420476881652219565e46b88cb08de2332acac06900ce0d3c1d7559380d601a4ac8c6590d4d563e3958746ab1b01a403383ed0751562e36486cb0d41562617c8008ab0f0be445555858eca09faac1c2352b030c1413f48518a9a4e44428557f808a03cc03f557d8a6e1202abdc6610da955e637886610d414d6e18b935aaaef140cabac43109d52186086819d02fd210e399875a8bbf177c0ca46dd89b21b744308842aae7078c18383e6aae310fc394556f818202fc218805500610a0e17f8282aadb0154233859709a54d160ec810f0332057c9a2556b88ca014c33f55698416511c3a055678362527aab2c2250ad2194a50ad4452ab127f650a809713f9520ea41889aaac71cac3a255618dce557e3988758a71713449c584d4aabb1cbc1df8748aab7201c1af55598bf2194aaabc73307da1d72aaac4490d7a19b2aa9c87b0cdd55462c086450c9a1794a099486aa9f07a4a6154958cb64ee4a4a86ccaa9b138c287554b8cb219e2aa4c4f7109b213443e554786a604d41be554580a202da9e4c091011e4f22439c873111d5226a44887eaa871ffc1af554184ca0dfaa9fc091011e4ee2a9ec7310dde1d6aa9dc45b09a154e68c48f91059a4652a9bc091011e1c7436952c18e624b02a9ac3d90eb554ce048808d0be6179a9dfc1d1277d54c639687468bd703340648091011a1c7c39586270bd5545e2fb9516aa5f17fc286552d868e1c6aa95c6210ebd54a636f8714aa4f3f647e4819b1e2d54562f69514aa4b0d74a91c8072a43229439f551f8b9a166aa8ec6b9246d546e096835caa270f3c045808d2a255466a87896a9e83095c91b4f399e463ce41c18f40aa2f024404585670a195456048808d0c26179aa89c5f904460722a87c091011a17bca8755119f563c340cd8faca7e3022c04693f0aa1f16042f44fcb87a23f2aa80c7770e0d42e6048808f27bd3f2e13282f09e9f3f2ca808fdb033a3d3a7e5cfcb21710e1e1c3950d8e7e1dec452550b88be09d2a84c57d0a19541e0cf81991e8d52ae1e694aaaa0b1d3421455038dc21c5a91ad2350e753f2e7e5819f1e8154060cc819b1e3153fe02880b2a9fb092412587288f37021c17b879aa9f752341ea80b0a9f3189c061857aa9ef04142bd476380c208d43b1451f8a3e10b43458478a9eb022428e883ea9e7038c0768e248c6318b43188efea9e307bc0c654ef820253b60f480daa9d717dc3a754e9a48a164c2f254e7820253960f580daa9c714dc24254e186120b6ca6fc23d058d53760f4830d082e0fdaa6dcf9100764042a6cc04900fd535e35e86b91a8134ee35986b70d5e34eaa6ac6b729a7487c8bd868b2415534635c867524661cf2a67d2270559533638494cb8eee2282a64c2f905fa3fe284ac4ad09464252a63c2f705f23d82380c7011a814f760ec93dca98b0c341fb53dba63a1e329e9c0df00664f4c3228577032e4f6aa61c08f0626036aa60c5f303953c3e085810f1e1d1e5e02f8796a97f015c01854bd8cc61f9639a872885730bdc19487e5057152ee382832ca91f07b408d815ca5ef14bca47414f83a64bdc0a754b9869e0f4c1bc47c783de0c4c1fb44fb812e13ec3e381a4a96f03dc05954b59002207aa59c5ff015a0732a57d4af085152c62379204a95f4f3432b54ad90ee19baa55c339085152a61e3874aa94f09941bb54a58bea1d3aa51c5f50b3552863978746a93f04540c6549d8f8621aaa4dc7230cf152662c092bea92f16042cd5495862a) (q (ReplayFast.packedGroup 6 0x59446d86b711ad4a363b295c900d6019c84f8765241616549a7912502ca4a3446d414f89121d94248849d0936053c2ea91f8829f126c24e86dd25da122406980c10b2e485c2bb8505029e44b49a7d2210e9d053e24d876509121b742cb849d01a6030497692170aee141c7d380df09fa485428d808900d245ec90e806709224b24067805b02ca575c237868b029e487c9a791e6abaf4a344f752c9a15a165c84b46ddabae4bb424480d3018201a4af28491093a126c8168ff7206640742be857709fa141c28286ff09da40a478f80890a3610b401980df2bce4b2481a83050d161b72964c0671f7e01a47fb87650e2240143a782f92bd23ec67d892211fc93ec602d8fb103a64b22af4c06900ca27bc1568741049e0dbc44d95431255579e06980cf0d5157960358dda8d531e8431346a58d521c7435255e3819e030411755d780d6575caf0d00b093a4042aebd5d72bbf01acaec55dd8eca5722aecd5d90962576e24d91b8a21741fc0b2910aabb346d424e91ccabaf01ac2cb95d5abaa12a424891b8abab46a424e91b0aba7070405755d180664f6c04d55cf8e82226442a85acab8f571c85d819d1ea5571e0cf81991e854bb6ae384af095a4bb4244876500d6175490555cd82c23f72a3fc5fb28fd572e27186cc829f0e0c181814eab93170c2db89c2ab8f4bb46e5c06500d6372aae0c4892b8157160568510ab87160431055c18eca1752adfc2352b0d4bb63b28065092a125c24992ed1e091e8639887a0ab7b4cb43a05357a6ae1362addc42d09b156de067801f032956ce06880cf081a0ffa9a4c371079e0f228eec915125e095c4f151b7913639c63ff835a9c3f388c71d8e1f033638e2711ce231c4a06747384e23833e0664711506b84ae19d2824c0cf018208bcacf493f80d6019476884951db51e1603580651ca612547244765a0d646dc49f87650f0a051c2e88941130f0efca504785927e4d248db47658f0a24fc0678987018208bc8db814923ba03ac06980cf00d601a4033905120a6412c82186270a2a1a243b2935f209209fa9afc01100064d7a824c305060641543ab90488f0b1e1403380651b8d1e1649f906b236e1e140a393498ba226623c2c93f019e261c060822f236e01949a48e9b0f0a1d1cad3c3bf0ba225029a4c93f130e46dc8eec5d12b4924fe0678987018241ac11781492b661e143a3934923ba569cada8147077e24faadac06b00ce019473684951cc54d260358067095e125c84f81652249477603580651d3a1254749506ba0d605248ee853b286a4d22835c14923ba41acad951dda36e17444654987878e47743a3872d0f0a235c4c380692b6a456aad8c3cd068210a2acfc06700ca567a415c77d105611d28eed1b7077a17448ee43bd8e5e0ef43a351dda3ba0f1cad855b380d601948f2920f095e3bd2ad8c14900ca1d1c3c2898723cb125c24a8f08a3bb25048ee806725760f1c3c29086a36f46dc0a491e52b6201ac0328f03092e4822ad8c7850e8956be0358067092e426c0b29120a69323442a488d8a3cb052429d9179236e033c0608067119656bc1e383bf045e56944a0904f23bb051c4cc51b7829214ec414917980d601942695171a91219ba895c06b00ca3c1c3458ef2a14f4d24195414982921e14ad9506b81a6033c313499d80d2019c0328eb720d2059487e4829905226744db85c5133126762dd85bf133920a646888cb0b6e23323c2c0d3019e56c20a4d1b7078e0524034878522f2019c85595b72b7246dc06880cf018208bc8958165077e23141c195bb23c91e160a495b700ce45c485391dd2b72019c035909d0936033c060822f20a2039c0b895a500ce01ac84e806920d61ce406980c100ca01dc26890b10f0a115c34488290af61bfc36051dd878e46da8b8d1b7078e56dc2d481492b7205a48db83bf00d6033c034917101a223141c191dd2b77558c1ff55b980d6019c0328f031cd616a477a55b7938a1cacad9c1490e8946de0a495b300ce01ac03491cb236e421c8ad85a90e921cb44df95b58d124742ad9c0d3019e56caad7c0d3019e019cad795b502d256cc84355b581a6033c8e595b38e9256c63958626ab5f034c06780650e921cac3138ed8930b3b5c0b38e5c8293034c06781490c4e2612acfd1c52b3e390c03380652b5b057c72e559f80ce47140328e8ca38b47140b2816b1f6547167ec8161208d38fe03380651c6e01a471e80d1019e007c0108403079a0f3c20682c7031a391471f8e3907064b428bfce6702be39328bec0d301824a942bb513182c2420a4c2c0cf018247148be89850ba247148bf9131132648462ca874ea2ff01ac032801f002a48848988ef51e123a6c4c9859706e23bac09f848f079e5692898d131078e45fa898c06b02ca44c4891849d1332051c1df8940a38b17444c280d30182019c8e285770bf61d3c9109211210e52ce0b29114a443033c060822f079e08a2908c0651db145fe035806721624274828849d2b49264e03380651cd6264c74d517d878e08ba4c9c15f1ca1262e4c5917d22e21a148bf498b9316483c343921093171a243459220930f01ac8db498591ba05260a488c6928f0f54a594149ab5a0524ac783bf0e564aec49f894704161cac06980c100d6019c03285d1136e26740a38e671cc615f423787a113a5251e395958f25760efcad6893f0292) (ReplayFast.packedGroup 6 0x1a2c00348b180ca019c73685a91d9622c47548ead9d860b344834ea981a2008416348b180ca191474e80671cda16a406783d52ace3a140cd88ea891b0b44966400f9dee123477640078f2e001c007847884a3019431e80c10912034c2bc8e271c663c1431e874f06e2007c00a8e2900d2019475b806b1de61a243228e9901c2020c0338e6903a63ab445887110d4a3c1c150891112560c142918ea904a222aa756c06900ca3adc0358ef301c2020c0338e6903a6034401082f91d5a0b341638ec09d5b1bfc02d95e52599389e060801529f61d3a04ed1ef00d6019404e8e271d4f3bcc743cee9091e3c1272cc0c1002a574a13fd32104fd389e04e806b00ca389c77284a51ded389e032848d09323bb204ec8b7041a47bcae1924b06e2027400f80150042542c09f409d829e083445b91ef2b8613b427e8507013a492c1b8856701a2030400f80151c4e22c4718c34d1c530f5409f48b180d601944584e2780d20194ad4409d8c8a389c04e8373003e0054aee924a9c4f01ac032924b083222c67658ec709323b2204ec403063a02741e682f2813b389c03294f301a201ac033805b00420b1c4588e291c6202747528e591d523a1c75381d31d42146c970409d807a4bec04e4ea182ce074c10a4e3180d2019417c82f71d5938a603294f300d601a4033805b1c5e38947188e21298e074c28d92ce9c4f0344032802105920b1c7508e27059638a2958d2b106b93a8616682d11d41570e03580651e063bd424c8f08a3df22dc106806b00ca47bcae186411dea3c2424785971dd5570e10691ef2b86573caf9848b2be93af60688065003e00540108371027e165c1ea82c71d7957d603285971dd957ce10691ef2b86573caf3c0651e0157962368906ab9f019424a848f0b2e3b9aae1d1ef041a01ac0328ef12b8612842cb8ee4ab8747bc032806b1ded47be2da88b700d6019c8f784a3095212442e795c324064264321911f02ca236cae788ccab8701ac320920ea3df083445b91ef0c82165c03595c323d612748fa55c380d6125cae0c4af23e147be03595c10b2e47baae0c49d0b2e47ea45bd5c1116d56e61b8874e939f3b6c2478ece916f273c0a788b713af125c24e95c32bca274a45bc14f0eca275c03295b913a61adc45b8f04ab731d944eb848901a6033c060806b00ca26dcadc85bd0c4e3c143d0857d2501570e23789b6a06b12a490549cfab8201ac03289cf116e3bca4e7c9cf0912034c06780c100d622dc90491ed094648042bb85fb2b86166a4e7c14f041a1d944eb903500d6165c22f89cf0d7a482c45bc14f0eca22dc4eb50358912034c060806b00ca15dc2cb95e7206a1aa477855e78912034c06085770b2e01ac03286a91de540d6035806510f11aa635484ad095e482a354d20109624812106c06b00ca083472486a9203e408e25790248d5308340a786a8906301ac7e68fdd038620c478d48b78b7a26da354c06500d63924811848901a6033c060902509624084320876513ae15f435b86a913a508360a7848901a603040348067041a125c248849d093640c4816901d1fee3efc8198641116e15f42bb84fd0a0e14148148f1f0a36579c01980df13a61a2c7d8d0350e221d3c80282f91f6157460cd95d09063066c45f420d80ca3944244820d0eca20a42ea8e4e841b01940338e37106238ecaf7820d1c9d57be0b395c98b522332418c6430c8a1eae72784931c99083632087851c99053e24480d3019e0304032862b25da053c3b2820d1c9a39442be85770c4217ec2c085a108be5722003c83126161eac98680070299572603280691c7a01ac7248e532bce1a2436e89ee841b57243158765029e12240358065041a175477955ed803e00543a794732bbb0f3c09f55c98c565772106c7652b9208324c8c6d700d601a434286a511ae082ca3e8990841b4bb40a7820d2bda12243b285d52bdd57c62478ee69ddf3c2c2478eeeabdf122406980c100ca007c00a80211dfa3aa4782857706e6123c09f85fb1dd21d3ca85c3d52a1557b63b2814f091201942ea8ed6841b053c9768765041a572431c886d113a1ecc0bc92c98e7e236a106c24f029e122406980c100d20194964857d041a1c4415654d58cb219ea106c4892592034c06085770afa093c03480652bda0abc034806b0d4a13b4127876500ca016c00f8015041a165c34085950e9e0dc409f833d036207048ee86dd1d723c2c7428e350a460c14042803d114d1b7635b86bd13b108369ca806900d61a94033806508321b742e194d51e0e39a475b88b91322148c18281d3046a083445555ed80d2093c03282acabd720f445155d791f608144ca52c9a5da1d9403292c92b923bf2964c06525da165c773848f1e01227e044889ea51b0c0c9aa46dd93de11bc4e1414f8dba4bb42448765029e575c96495e52b924a32af2c48901a6030424d9217243a579c2be52c9abae122406980c100ce16d42cb85952bd6124496491f50afa1e849a795e5223957ae03580d30182019c902909f0afa1e849a791252bcb059446e55d789121d94258849d0baa4a3606980cf018201ac90492010d5215f20a7c6dd25da122406980c100d6053c94684b10952575caf291ed24024484af4c577244214143a755e580d6165c88d8595269d575e254876500d6019caf285972bae4242af2c4b10eca01ac033909b2baf)))) (q (q (ReplayFast.packedGroup 6 0x34c060806900ce40b47fb8fbf0a0a13f4283857d20523c7c044842d0066037c9ab84790a3e3ec24dbc06509da1484034806700b6393471b88659c7a13f4725842d10ca394a4dac83100ca125c45ac4951ca520c60358065106222d480f90231c9122de11a827c916b165c10648318f5e083400388b50b2e191c03580650e9e193431580cf0182019c00f80151c923edc7ee81e102ca22dca7d85cf10620634032806b1c92019c7db816501ce01a47fa80d10042065c1ea83cf07a6084416383c90fa24f0c7fe48b780ca01ac72480671f6e059407381e10c56180406784ed09fa141c78d80330f563f34a07819727811eae0b287aa916b083424480070c02034c06085770b2e13f4282858b0bc6141c03580671f6e0194724874f2b6e488441881651fb9222e2f389b490cb1a249ab888a9083210426c47af80ca083403585972bc2390a316c7af10ca1832106c62d0bea18b4244820d01a603042fd85768f57039cae8420d8c5a001c03587ab0bea20a4128820d116a480489095af0c5e234245ac06b094e12b42cc91ea9053033c06081bb045118b60a78067116e3b1c24e849b215a001c31688b7136e20a4763849d093640d430090312342389c45a924d02ca44b281ac06922f53b1e45b806b00ce3b1c815d09b0962427a779d19b09624672763c0070c5a22dc4db88290c0201ac763816902ca40848908e2724993b1e45b80070c5a26dc41486011d8e169c4664ec780d63b1c81048b58a42016c0f085ab116a1e5e07482f9107e1e5c3be800100dd20a6414848901a603042bb84ed00d2019c032805b003e0054779849d0c6240c48d0917b215a13f428380e905f2078490a8fa729ea00cc156878901360dcc0cb813e9de720a424480d3018215dc276857d0dfe01ac034806700b6007c00a90212336426c8b7863d01d2078417c84fd0a0e47f47cd80890a3a53d401992cd0f12026c168819724d24532414c489105126deaef88b780d6019445b862d000e12244db88290912034c060857700d601a4033806500b63b247798e691d6e14840f08f05091e1a2477484fd0a0e3bec719888b01c656224dbc0070c0226dc763ce270e9d3aa624c84a51dc9389e04e8650936f01ac03289b6913f1d3c20d86508c5b01ac032862d113e26de7248e4f0932394a44fc62d113e127424d9030913f01ac81084b120491eae03587ab113e4084256901e913f126c24b902a8f5701ac03287ab1c9118b6003874f029e01ac31695d90c02122406980c100d601a403382a1013a19442be85770e221a9444f849d093645ec856921f0b561a2c4df489f80d601a4033863d09fa26dc258914d2242426c8b7920d113e47f24dbc06b00d2019c909914f22e6427c89291ff113f1494182889e8c5b180424480d3018201ac03380651c4e0274328857d0e223aa47798e631d26169c31689b69d5301a403586a500ce01947548e691d6e44ac2d589be9d5301942d28499136e18b474e4e2780d6019445bced11dae126476d4773895a46ca128c06b00ca38c4128463d8c7a47b425891f08c7b129c81a46318922127424d91f884b316ac4db420d8c0201ac03380651d263bcc3188e630b4e26da0a7c06b00ca053c43c820d1c4e3bc2106c49909363c020a7c14f0ee6389a0a7c06b00ca4a047824007829e083445b91ef000e096424b8491093a126c31e8ec7242e125c248849b0c7a1274035874f1d52454caec4e29803e00541e88e28a2a7034406780c100d2019c20c82a122a644b48bd90ad006e039c0b281d300de1df43c192e50fa608448c6834d0e22487c3459582a31b0b9cab38fa7033643ca31ec59923ee18f48f94ec7800e096424d8497041a22dc8f7874f1d8e470c04e86569d8f083445b91ef000e096424d874f1d52127406880cf00d601a403395d9225a45ec85691a101ce05940e9888305f24d541c08ec723cd3aa6322809d239538c624d8773893a125c90b4259a3de001c03586a9116e47bc0038ea9019e01ac03480670c7a191471891b5213645bc89080e702ca074c905874f04b2466c17c888326aa0e048ed840d269a1c54352920d0d0e1c0c4f6425980d61064150914d006e01ac034916f01a20304037877d0efe4b943b98259069a1c4490686872b05096611a82c905ba09648c686b105fe4c3a718d1ef000e01acaec8007096222dc10691ef1d52191431e806b224a38c43a793dd25c2477a9eec06700d6427c0e9816501ce01a497dd28d22e54b8606880cf1d8f10341fb4e3180ce01ac84f81d302ca039c034917301a2030400f80150702220c8ce8ec70e9e0dc420c8e309d8f01ac033909f00d245cc3889213060a1eb2761c0e700664b9a754c06b241212c49074e2780d61aa2458c1df26a9001e8f7806b00ca001c9408ef700d60194128d2811e0a01ac032928109263c0204ec01f002a0dc40dc813e800f22dc8f795c300d6019c0328645000e3b4472e8ed72bde3a32003c8b7041a47bcae186450c7a053c035806700ca027412880070932398c7498e2702ce38bc032806b24960dc43228e93003e00544588e7b036204fa458c0e100ca01ac0338e6303a6066c10887cf0f764f72003c63d000e01947138e34800f01a40328eb904a201ac0328ef70912030406985792496020c322806700ca016c7368e9d0b52059c0e980e111621c4478583050a46) (q (ReplayFast.packedGroup 6 0x49c24480d3019e0304035806900b61aa47778fb11c9612c48b991ff05f21fcc3be877f0f4a1e2ca0a91df082a4f4c714920e9c97058407480d3019e0304035806900b645bc72591fd05f21fcc20a877d0efe1e2c9e98e2924113ec6a4392449ddf3e742588f9a9c530784a7a48b180d6019c81547ad8912001c6e589911d7a06fc06880cf00d601a47148161115e22c420a95e30c863bbc257916d2332480c17c80e903c24eb43d64eef82c201ac034805b22e648148ce920f05f203ac3f981e127d522c6714806b00d23bbc8b99205233a477c17c80eb11613bbe0358069095e45b48cc91d905f203a44584e2980d6019c7144ec79322372c03584890c7a3af44324ec5864a102a75ec0d3019e030432682290aee17fc9a74e4b81d201ac0348067213645bc8ed82f91161219643284a3095248120dfc06b024e122406980c10046005472581bf0d5218f42bb84670c9616743918eb1854219ea0dfc41f2bc619240df4e4b883e3ab406780c1037e1d3c11383d500d61aa420f8ead01a203041a6874f0ace48820dfc1bf083e01ac06880cf0182019c01095e3044e19343a783d5058e0a8475884af2132452c7cc8e4b23153ac60358067213e453c8c78f9d1c97058416788c0837f107c03581bf1c963962756c0cf018217fc9834e598d52141c31e4e4b819e0304af182270c924fd20dfc0c1002a02c405981bf247d391e0ef928c932326440358df29c534264257909e8f5f18ac3d74e2783a64ce24e9c5f10a1926466e5800702d6231a42cc5ad10b25182477c7af11dd22e60e980e71c4d229e067801f03660632414d3db0a3d1f6e98e87d08f5f18bc976451f833e038404d44798076067409742e9825e1e8c3de420d819e007c0d6818c807f1cecaf584b4800f122406980c100d6019c032801f002a001c106851f0f5e0ba4714857709da392c23c8ee51cc639240f088291d2616543a783710fb604fc71781970362038401f809b1cf61e2408792da88f3122406980c10afa01ac034806700ca14844538e471d623984776882903c216ac3448e9108f23b1438886a51dde26444e944798d120be4076800908f2002c0089586914f122429080d3018215dc276857d00d2019c032805b003e0054215848f1ca639b42d5882903c23a7475c88b90e223b2c17c85950e9e0dc43ed813f1c6a06c4041803f114e3a1245cc06b00d201943528eef00b60c1434589d311ae22e423c930b04124c32725c7af0a3e11160358065088938a628f87af00d601944188e291dc920c67168eed09163c02174c7af0a3e0834035806505d220c47728e930c9a38a677884a11ded20c603288311d2219347168eec9063019424788310c9a3a72418c48f0916579a174c7af0a3e01ac03282e9088b273c76842e990621ebc28f820d00d601942fa82e91dca39240358065088a38bc3a787db9c523962222c06500d6019c73180d100b6008404180e1007e1d3c1b88e291ffa173c0cb81b126920b1c73d83811d7e043c17f823904fa1f6c3c58767088a026a174c5f5000e083428f87af10620ba43a74e3f80ce0194730848b1ccd38b624a95f09b9b01946e649079cc21e162478e6c85d314840eb806700ca1e141748e6c8f0b0194344848f1c8e0dc47fe8ebd03820f3c2e7808705fe38b41e480e10f090ba62d580d100ca008448382e91ca638d41508e291d960b1c75642e980ca0ba472c8e52920f16ac0328e531d561a041b88e29120e249c12b89b890631ebc28f806b00d201947598eb1091e3ae23d7c831007212a43d7820d000e033c03580671c7e392c31586470c9a3b1c07381d71fee402c840874f1f623ff41e895671cb2389c86f819b1f113ff600f8015027d3ec6033806b2102039c7d84ff781ce191c315806b00ce007c00a9025213e1d3c1b8813f1f63065c7134ec780d64492725c83109521ebc0358e4b204a20a48924e4b906212a43d7851f041a001c03595d500d64094300806b00ce007c00a909f02ca16342ca874f06e204fc46781b10bc938fe41884a909461ebc03592049c7b0e0c4414e2782ca26d69da806e90631ebc28f806b10622196ae091ea906301ac28f87af2352083480d8067212220c443281651052446a432c06b23e201a48b3806721220344067886511b61d0c95d83bf284e2312418c06b0a3e1ebc10680672122193488d8165106221942e788da90cb1adc35e88d72a96234a418c51f0f5e01ac8f847af893a125c248851f23ea0834418864d0f5e1274248851f0f2e059488e48318f5e1274248851f00ce40744188165212d20c688e882990524d3a3d7c0070a3e124424e87970f5716ac466479780ce425a3c2c3811151147e10680070912034c06080670f5e20c428f85970f0a125c24e8fbf205a16ac2bb864d119a05947f2478580ca122401180150b2e164c23380d3018201a40338e371c7a1e1472985ab1c9a1a242bb85cf137e1d3cac986591c7e1cd433d826d0791147e106859709da001c41885210f5e083430080d1019e0304034805b136a147c2fb8e2703c216ac432849d205a3fdc27e85070ace19348148f1f1fca02240b287ab0f2e3f5480293e7069a251ca07486589da1484034806500b621947264e2780ca019c713451f80ca20c400380670a3e16ac713ce37136f12747df451f936a001c4188489136e12744db84ed0a42) (ReplayFast.packedGroup 6 0x6ac058446b89120194418853b1d7a1e9c2478e9082a3052c0df848902a2111632385d482a305240a581bf00ca20c446686410b563bac2478f0882931114244814b029206fc003812701a6030403480650c5a11ac0b087a70f1205443d58e891d2e1a244f786dd08be15dc32089bf0b56264a3d5c593091201a40328ebd1d6a1a249a78643137e16ac77f415182c212243c48593019e030403480650046007c00a874f02a2119c32c95930cf61cc439a836f2b660f2420d83cf1d123a3c058818d0706388c4704151891205842c9874f0f12042c093806b00d24edc34180cf01821cc439a85d52b66054420d82272b3a0f220a8c06900ca3a2474b8e8f09fa19040ef83831d2a05444c947898e86122403480650b26173c3b285ab0f1226e43d386bb0d6227044df934f077e1e843a78e89128a56cc1c18e8e8f4f01947808ebd1d391e2606980c100d2019422f95930aee26fc78086891d6911ae0a581bf08d6173c323464b845a228a316c14b091218b431585d50c5a18ac003815f037e191e3d587648c5b001c0af814b11a2173c003815f08d7236c2358445029616d40df848900d601a422f959711a61a9435e86d70e7622843bb88dd0f421c1c46c446b837e1224011801508ce565cac9873111b911160df8495092e373213cd4cd0e75096636f86a484a317840c742118c8e1d3a0f0c1d3021607843d487d10422067c7ca420d81ce1d9c96c81e1910a47ea0a7c51f0a3610b43c4882709b1052e0df8251041a06fc24e8491093647e40df8007041a052c244849b093a1d9c896812702c2053ca4395b6829f049c0e188bf033e06647a4414b800e052c322862b037e08340b0810b03c206fc24e849b2439052e003820d02c206fc3d5814b041a001c0b0876511b5052e0df814b04b2275c106414b8912034c060814f0aee13b40df820d0936001c0b0849d092e049c034805b0e82228c438863122f63ec43b392151f4e146c216814b0c7508b6438863a841b001c10681632b9206fa106c1bf041a08b423688cc845b08340328007024e08b474c80691d6e05240df848901a6030402d827907020e0c77084451e0a123c7748fb10ece3bec719842d0296067c27688bf0aee4b84a10444580ca3a6477e87af11a217d432b4279915e074c032810b0912016c462827925e203bc0708efd0c5a38ca13cc06900ca3adc17c83051d923c1c0a787111e0a23641df86bf11b508b60df8251041a05240df800709121114116841b04f108b603281bf019e0304003820d088a08b424480d30aee3ab43258e33010600ec0348eb70216034402d80210e9e06b41ea8e81058e07644308ec10f7a4bac11c87a90eda11ac0a647a5881618ec3c6c8711045192e03284890c5b1d9c74344458216019431586451e0607860f085210b5618b4442420d80ca05240df8007024e122406780c102be3a641068ee909163bf43258445045d192e093841b04f2111632585a284f3034c06780c10aee48ec114420d837e12240038127029201940af8e9904a2019406780c11f6208342fa8645249a3c0c44f85ab044e06b4445420d81a60304af44149800e01940a4820d04f205840b18ed684f308340df806700ca397424d9084841b001c09381492b3e01940df848900ce09e472e8491092e41fc106913084f3001c0a48161088a01940a4800702c2049cacf848904f2083606980c10c9a57a20a4c0650292083413cc93f1da908360328149037e273c003806500ce052472e80691d5e06fc244805b0ece38ac3f984ed09fa1414769851b085a052c74688410f4e09e40ec8e77041a1d3a13cc14900ca016c00380691d5e019c72e84890ece38ac3f984ed037e13f4769851b085a052c74687a5021605342d58ed924c21604a16820d22f9052e01d80830216074c28f80e10f1a1e243d48769107e09e40a547a58f4a05240df80650f591fce0a481bf0912034c06080650aee1e943d6c64d0c8a3b5c76c85a511991e960328067029239740df8e8d2bde233476b85ab0c823b623b3c0d301820054283857729f652920a4c1bf0912034c060806b092e12740a480df01ce5754aec91c71f22445c283864d0aed0526003803500de06fc24e84970912034c060806b0efa209caea95d9238e0524326857709da13f48e0851b2b7505263be87a50efe001c01a81bf0936049c034806700b622bc3d68149222642148ac8fb1110e074c08591bf0a3610b43b347ad800e019c457877d0f4a1dfc0df8497006a01a402d91112106455c44381d302160534235846d0ecf1eb43b34149800e019c244877f0f1606fc24b80350936034c06088a70aee2344276850711621fcc300814925164b22458d0470a3e3caa453c7830fa6001c033862b0c8e19043a787f3208e421c0eb8211033e066479588a720711fce00388af0efa1e940df810b0fe64454442c1e10b5605323f9c00702161df43d2877f006a06fc034805b110a221c0e9846b0b5611b43b3915b0f5b09e441f41bf80d6372c0df95d50f5a372c003806700d606fc8408161132200d424480d3019e030400f91b9095e46cc326857709da141c7c480df00de1dfc3c5809b032e06740c690de8f5b372c03595d9037f26446e5800700d606fc3d68ef30f5a3b1c4c880071b961fcc035848901a6030400a8e590d5215dca7d924c8fe722c4085816101d2))) (q (ReplayFast.packedGroup 6 0x548e2fd80a908c21442862c2052189542e2888771099d4cb6996873ea46748cc39d54fb8bde16042cd948729f310c4a79c05508cd53be22187ff23de1682a6bc0970345531e32f825f0cf552ee93686a4a96b0a24332824c8047008c00e8dcca93b1cd43b354778b6a1672a30c5ef0b02015ca2cc0530b411dd63ba873ca6c30c749b0542b8e9a1442959c5ff2565509e5b18b9b028e28a2a0fc0f5015d47062fb91c0a8371c8439286a0a82b11bc35b85bd2829505e150871aa82b505439f486790ce2262a0ac8a111021a32a00c5b52ac54fd612b9328a7d70d2438d52af87b24aba9eec34708414cf699e871aa7b71cd41d753d381aa089a9e1c34726d54f0612b93b5a36e1cfa9d6c34901b54db62b38652a6c307ec205535f86924d829adc205040228d29abc5630e254d562b38712a69f1cac3ac484d89f22134339534d8ba61d129a4c04f016d4d1e12b835aa67710f4ab853358e8e0a6c38a530f8ada1c4a985c6d70d494c1e38f85e4a5db013c05852e1aab621fa96dc0f901614b66ad5881ca5930acc3d582f2a127149c849529b8d5e1cf2946c2270ca54a061028201153940ae1e6902aa4d30244915859b0b3a10c409980308fe71fcc39d52618d721af45fd5239aa460d7a6e6c091006204fc6e64fb19f622bea698d2391a62172454e52398b86171c53752218122166c2ce843126d9487e2fd846128b148761dd83a8a42b045409f5209a8261942900c007135147f600389a4a3f717ec22b813f0b4147de6a48dbf0d6236e28f8c1ef07f91e363c6840aa3df049c1ae51ed8aca036a8edd33b0e7d47062b3864ea3330cf4179515b8d721cf2898c567226110fe21f915aa047092c811518f8d661cea8c6c6bf0e7545f6081857ca2b710c433c51538d721c228a6c89b0e793fde19c8ff685b70ac416d82aea2971cb43505131867a1c5a3f9d54311351ef63f987bca2570d74a5a840a9a7734ec0d350c5881642c699a873ca12714cc38b433f867e0bca848c0d5045d40d631d857f8afe1d02815c33905e540a62b3871aa04708f433d501d83ca036a80dca5908de297a492c00712493ff6134867a9fef09a41794fb1840629727cac20503413d2610589fa9e13081431d949d03413c0e25e86a49df71cac3ae4ef3867a1c6a777c33b05e53bae356917090a303ac4284ee18b8e55a2769c113268d3b1e07894ba9c5b14aca7c48298a7620a223cc10d08f118f624e8e2c8c6318c431e4ec18be2553275ec5f52aa13ade35794d69d5b0c34a77489781da225a74ac5f52a3d14160f8850484a307c4128451f8076147a747c5ff2b893a1e0f381569cc307cc9ad4e5981d253ca725c6ad0cdd38fe07c94fa9c630f04a3b484f81be213a091c1f1024538ae18992889c5307c4a0d4e23862248e2710c04f04e9373621885a09b970a9c38c488b8d16222a6d9c5391a870c5406d4d3d8a6a50aa69dd29b06b934e62a2863294e3095c16b49d78b9a193a44ec89d0e79273e1119558936b1d1c3a286a30d4214d4a1582970cf91fb616b87ed10020d6a483c5cd120d264639692ba927f1c7c3a249078b02528a477c3ed1085234639286a6917f03a444548b18e4e0eba457c16b006a505a453c0f90169222e9af9584850708e414148878d721acc66f48798bea1672420c10502021952418c6bb0d6a1afc6d94829892e2192413ca750d6629c23f9c6a925011ef63548f0110f23c12354ce310d511ebe35686bb0d72350a2efcd3d1a7634e2091c1230bbd1eb611a830304f91eae079941e8f4f018403190c48f2f17b43c4c5810bc91e160f8949e8ecf1ca421986dd8cca00c2312c3fd28020fda282c5310bc21892235c66709c21b32222c09100ce0e9c1cf82450e5210fc01841e184760a4a0dfc051015d054693c8226829f1abc0a5d4830e7905263459580800f019c0df8149000e052c24d849d2159052e03380651cd21264736400780ce01940a481bf0912001c0a58e571d7a11120a5c489093a019c0a88ebd20a5001e0a781e1029206fc0038491092e12740a5874f00ce11ac282909688d7019c854414b8912127424b806701a603042bb90a8800f07ec0a781e1029206fc00381270912034c060806700ca11ac710819f0dba15dc0a58e6711de164c0e646dd800e0524033806508d638840cf81fb029e07840df81270c8e23bc733874f0a0a241a323c5ff039911ae032814900ce06fc222806500ce12243b38906829f05240df806700ca053c2488784829f0784910806700ca05240df80070912034c060846b1cae39843238e670aee1d9c27684fd1c42399401d814e8c8f0524ada446b80ce125c24e90a9093a019c2448ebd0f2e414c24480670ece034c060857709da127401a80e702d620a479941e1829206fc00381e108d61274320864d00ce191c36e81d721611b7603390528c8f1274326806720a61274248848900ce191c84b80670ece3cca323c16b01ce00d4315819f136911ae032814900ce371a0f0c06700ca05240f08445ab6a399a0f0c1bf029205460338497093a42a20a5c0671c7e124424b9092829306fc0a88491092e12740a491f50296122475e800702a205840df814b09120784222420d8bf616820f0c00702a205840df849d092200d40a4814b021612243158641223a039c10681e082a305240a58007037e05440af846a8c5b) (q (ReplayFast.packedGroup 6 0x5132b83c30f29cd5c161f883ef01b55c0e3098652867f403c76b816121090286050833eae031b3c71186aaa287450cb7fc45f27c15bf604580910a1d5bee04680910bd13a9e3188ea687670eb414b83b2872b0e543945675811a022c05f80c92ce95be615387bcabbf0cd4374871888c7118caef5143ace6450ab77c735051e565ab76c0f301655b5632e84550cf15ae61e7822328bd57161e79680a287450c9f0548d82d6057c72d514388aa5a848a196ef0e3652342b9855f0e2a531c32d969f0dca5bb4b5c5143ad4217f4b7794c722861c5438d969b0cb65a7c71f96d5020619e492292691eee165c0c481c2a28717f494a95c522855a8623295dea28717f432d86790cf61154232825f22864804b4680310b2e5a82b7bc29b07655bd61d482950cf65bce392871d07595bc6143824caddf0cd41a4865b0cf219ec22a846529fe097c8a196ab09ce5bb6900950f0bfa5a347bb80db0b2e5b2c0c481eb03855bae0648626add318a432856e78d361ca2b72c3cf04465082b71d5ad14ad5b860fb83fcadbf1cd435356dd81fe0ac2b49c4652d255b6e0629090adb307940ca56d783d2070ab6ac0c101a615dab69c6e52d921c5ab68d1491f220b3c8c455ada38a3a34ad68e42a5af4b5c0974bff98721adc5ff4d8d88de3632b67c8a50e755b3622f8510ad7f14ec91156bb88aa160c2d051838dbe1b3a8a1d6ab2d765ae411e96b4a277388ca5d4f7781225afa7aecf5d23063e0416791429ebb3d7416582d11eed3d767ae82cd22755b2e0c4966ead930c2418786cead8f538436756c586120b1ab06c0c32c1907b60f68156ad87015c33c56c183de0652b5fc43100615af6218909309d55ad606c82c69fc35ad47f08e4f02ca3eeab5dc65b0d9e1b4c37196b9887e13aab5bc34105e55ad6b598e6902d6413ab59c15f02c23a6221ec43d09d55ac62d0871f0e4e1614915823b28130ebca0483aaac93030cb24548d8ace5232b57d12d1e0a4684856888322f55ab60c281c703ce0492b55c65b28d21b4c11e969ead53061c2f2569b8e365a6c38a56a78e6a5a643944d29885e5a72534ca691a515a961d7811f823e1ca290cd20f23ca4862b51c495095e3b42b50c1892bc95a7e36986e5058d04c60988030ad3b0d441a98030ad270f4c22a9692ad330d54b4c47e380a21f8ab4dc52d0aed5a661ab8030ad2f14ac2bb569586320a4ab49c13b2d23551c1be835100615a3e09d837ead1b17f4915803102661672b45c0ad2a5d5a2639383aaad0f150c91156858e6e1ca2b41c5f3030e17a26a4cd490a8235bab40c5f90e9d59fe08b81190e5159f606380d7045d59ee1ab83aaacf307a41fe56778be6178ab3ac22f038559ce32d8ffcace348ec3a785f309d559be2c485e497f730242a08bfaacdb17e493c4b818a6a134a50cca191702172450d4a198b7a170450c551d84ae5472b35c3c91c1959a635786b9186924160038904accf1c7c2cd5665818a030c1ff566380fe0aa2b30c42f0905597e15894d9055536f63588dbcacbb15b4269565b8782517ab2cc1472109595e18683feacab4f045db5653ac660ddab28c3d92891593e221814eac9b1cbc1dc8746ac970f0c2115649818e18a2a28c5f928a21d62b23c5690aae036ab22c5fd0b392a7654e85c11aed590e2dc85c7151959060a38de2ac7f4a64214563d8e4658ee2c195968dbb198c36e533388ae4ccaaf7c6652bdd58e62e08aa4ac6f11442d056358416051c823563384ba09ac01856318e6a0a3c331847b0d4d1dd635c8774ac5f1b9cab08715279a1c4ab16c3490ae21c62b15c5d12ac5191e0548646ac5320f443e562782760de2b12c3252bcd588e4128ec4ac4355fc156561f80fe0ab23f7c7ef10fd587610587a4912b225438747b78f6e21d296cd2d925511ec63ff87b0ac374a7c29c8efaac330d3415651ed8a6218822aac55523d9585e358866eac2b082c5105613878a563ab08d3ff090d583e2bb81030385505e33c867b0986505a607cc0f0bd120863bb8820ac1b035c2bb49b58cb226d2b05c0d9062a54aab04c11f02b1581e398875aac0b035c2bd5603841618d2b00c3c50e8d57fe30083d91df557f6af295fb80a2072aafcc7210e8d0c8e1928708863f0c8c18f8798abef031c31355f58a76180431955f38dae1d62af8c6eb0aba1c4aaf7c2890d4d57ae14c84d0abd318043ae55e78416102a945d28b0e7d57960e381cb01ea02caaf0c04b05591f9632c87e4abbf09bc3404775864a1dd2aeec68b2b0d576629584db0a1154260458091017e0334a8455d5800e232aae9c15707512fc62a2854917e157462988533269d303e298862697e7303c51785bb17e5303e2e285b7146528d6ae78a350b82303aae7c5c70b7228caae4c53924bd29a62e385b90b8629a2ae2c0bf019208bc9f84d29ab8a17042e48d28ab8b29b42de8a8aab87023404581caab83152491455bb838e072c07a822eab6f143c07c857cab6b110401855b381b21882ad7c2970e8d4c0602f9300ab571744a5455a98e3e162c3a255019142150c35f9500ab2f1a9c35195938a6e11faac4c1272a491d9e39887669ba7025c6e95585824e16d4a925581809a02baab8c45f0cf155a61028634aab71cfc44d87ff06ba049c2ea9486aab317542cd5551860a22aa5cfc257173d553639a86650e51550e02680f7015d) (ReplayFast.packedGroup 6 0x24d627485e292570ed49564921876a4fb248ec0571eed23a6280949091931a2c34391b8917f0be445f48bd83ca063245dc05d26a122ce07f806503ee4d92188c08f0622036a409c4b727651fce08681d102fd092e163824b0d991ee607c85270a0202c400e84ea8ed71bbcb8e47638cb61b3a238d2af0e2d0e1e370871482871b8436740758bde1e2201cc96312fe00e4ab1896d070e01d40a18147118d0f8e8ac838323490e1e2dc847080eb25fc0a1838100ce00e484283c900d241a40328e6900d6426c03a896d215a0f8c3ae90ab07b2104c3029077070e22ec3b543e38072050c1c08067210a0f2406980cf0c42521c2f795ec807300e400385d112b500e64638039123907fe1ec95e88073050c01c814703fe468c4e641ff828625fc0a385b500ea25b4917838711320f6442a875d0c024a5a01cc1470b6a0e04003896d019e0304034806700ca08bc1e4959f208e39748328597041607fc104907f132a00e41c3830307c64e444094143828618043b2896d0ec6231c4bc85bb245e228c438960312a91d8e4bf893b077656320a1c97f117a231c4b688b312aa1d8c06080cf045e23244b6897f118e1fcc2dd8605000e01ac032801f002a23a42d581431d2656640b08fdd027e165c88d80392b4e1ee407491db12f11ee60cb806b00ca3a4c068802100e61df43bf87b925ca1e2c0bf935d2176440c0d782c71ea60b2404c48e98182033c11780671bbd2326035806900ce410c2d590fa8fe71fcc45ed55712751fce4b685bb019e030411787f31167082c4aa47f380d6019c82785ab22411d8e463876512fe25e448e896d0b761cfc49d889b0ffe033c0609557045e47bc13fc067132609fc7f181651f7909fe0b0816b20a101d64b6807504fe1cac46e85bb138909fe4b680750ec616e413f89c48ec701d44e1896d08e316ec46d407588e201d44e1872b138901d603a84710ec625b406780c100ce1fcc4fb873312a2236c11783c92c69218e2d58de28fe701d423887630e5e25b43958953019e0304033822f11ba082c0a390470e86413a3b1c9950e56265a238c07508e223244908739132e1ccc1e49589209111c6238896d0416231a238c471123a01d43b147dd92a61cc44a6476392da1cfc45288250812102c17d81e31166228c438800700ca016c31d851701e220fc3be93b52a4a010403995e31b9116c684394b31db111c639c807508e216c41e48763209223323b1c471024e549449345b18e662712238c0750182033c117896d01a601ac034806700ca16c439a873313e2265c3138935117a2374105800720a243fc8918e9b23b6050c344847102c203a43b187f28b6325b4463873f1132215494b893a8293148c11a814880eb01d44bf43e180d201ac985407580ea24ac4d2896d01a6033c13f85b10c421d443aa868d0fba1ccc38f83e10f5b138ca1643e18e7e228c43880c1002a02c431986350a761eb4a9283e111d2151438988f88fbb1764b9447ad8a76250c2a28713129d1a361e7959a8b631c7c4b385b10be6455a2d8c9670e3e033c00f818d0bde17921f0c06900ce06640cf8f3884ff1cc44b685b907c226fa03ac07504fe25fa1f0c007133201ac03285b509a2001c4cc844308b6053c4dc427f8e66258c4638147127509ee2e3970880eb25fc4b689a500ea09ec2e388cc84f71ccc4a28731137e1804201873f070e228444c83d9110220243af83890dae09fc13d81e30a42183c1f1881710c509fe00389990e3a01ac033909b21021a3435786b31372505c4e040758e661cc4495896d134a16e43028075129a1cfc1c3889b11321ffc404838908060c0c1ad83e3046a09fc409407592da18144d285b91256100c03380650e7e2264451880910aa21c42d8846f07c20e241c3827b1b8e54941f1803510261e0403a807302d603ac31d43e18b721cfc44c88550b62226c3ff84031bc2019c3458ded00ce37941ad83e10fba1eb2495c92712da24d44d285b90e7e2264404931f12561ccc1c4891a925721542dc892b0b614c7e399891b028e230a495c73112561a24b92420f81ce083c8fdd31f00e1378603480671bc137b63a98dec899b110c29d84cca39312448fa49a5800e269439595ab1351468e2fe9294939b236c4b680cf0182019c00f801511f604fc1148203025a3eb24d2c9c3134a0eec4a888db028e01a403389f70e6227bc4e691c923f6468c83751fb80d2019c342868b20d94726035806900ce42828d1c0670d161a2485949cd8e3e1d444e685ef22af5ca42f249a5ae5627dc00389a50e3e007c00a9157247a47ea8abc73312a21cc44f789f312da034c060806b00d2019c4d7857b0a8a46cc8ab908307061a2c8d1875323915cae0348065068e0ac2b94c0cf003e1d3c1e7818cae4f05840af8e9ca81b1c9438e83ae8ec700dc3b1940cae4b019c6f557238a42182aa86d50d07115c861a08714ae3f1cd4aca571d80d601a435247e1846a1f843d64ff7879a3fda763c2fd1d8d596e1e5965aa66717ec99956cb8be65b2aa4bc5ef292d4bc60898e86a5a7017c97849b58e5a26d20a4c68b25a60522b81c5ed2e05198e331847eae371cac3ac831b1df55c66023807eae2f173432854a787a2529ab8ac7310df61d6a44ec89d111d5c4e1e8874eae231864329570f82064c9ab86c2252e095c2ea23873cae1304b4a92544d8dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x194402a819b032e038400084030c561e143a794731bae291425b8d41145e1e0c75087d10f02216c03885cb0b5239ea6a0c1971acd1e0e2018dd70336065c0708e5500e21e0c3e9821503aa350481c4dd78336065c09f811318b628ba6e5c1971ea535062068d67207501c6019807098b705c40b38e54945f0384740903f0066074c0b291fb04290e960cf819b01c200042fa8d4110f216d42e685cf28e6316ca9283a5145d371606180d70af135060fd80e10002067c0cd81970126100c2fa862b0b1616143288e291c723f44019817100e21e0c3e98ea1042a54440e7815698b70e9453a48b59c9222d47264a6b812e289a3eac165211a1c0624b8fb6857f07ec2fa86570b2e17343298d3d033e066c0708001074a0afa28cc18d007b006401e43a59b8a37640b2811b1bad0afe0cf81fb057d0e867e68fcf092e38e215fcddd1bb6371424b8a772e0629aa05ec0bd02363f2211ac1f1031907f60fa815a817b07ecad640bb80ae00c422a8e9a800307ec2fa90a7018603fc07e86570b9a0004008815707760d5c0158429084e0f2c1e683a507425a9400682aa8173021c0428f3a801b19dc74d400183f617d485380ff0cae173407985972dca194c69e80fd080618ac3ea829f054a00046e586a5057e003405c80bb03a641e483a907320c61a2424a87008177020c05d90031fce40147f890010a2a08d434495508177067c3d3821320f241cc82b90630fa21a249909582817341ec3d39006801b02e405e806105f200340fe80bb204d07f60cf87a725fa418205dd02f1fde1454456400d85f2018404181fd0d16148cac380bb115a003482e8fff1fd907f617c806103fa067c3d392fd20b507f67f5901f0a3222b205ec0bd03fa3fd43d3906683fb0bf404180630a4622b405d9134817b41bc3d38ff881770bf405e40b98d4a02ec0e98d4101723b1c38287fb18b6214c0fe8553092a41b262dc6a51f6e42840cf8b3a8173074c05c905d18b63ee26a0c1d3017241847e08c5b833e49d20fec68b0e0a2cec0fe8aae857f1a9415f8f0f05f23c3462d81d31e5e3cd47998705092a1a2c6a04f0f9ed23c447938f6d1eca3dbc382849502be29ca62dcc5b0a2a148c7d24f0d9e5a3c6c7cc8f9d1f3e057c3828687155d316e62d8f1f1f463ea4382868b155e057c7994c5b8d1225d400495bf092a3d6a15fcf291efa3dfc7c28f831ec6074c28a84950d0a0c14004400183f617d485380ff0cae17343ea80f30b2e5b9432980c3057e00024fdc40d0e9d22aea13809718b62a1c0a38d528f4f042c7ff42bf80960a94a1b8191031a17844e9803d805a119a000c1fb0bea429c07f8657009617343ea8653054a0f041dd85970b1603f407984030c561d3c38d82bf081a22aca1b87511b9a119c27692630d921e9c4fd81d10336084c3e787bb0f16026c01e8001279e3fa24fdcfc71f8a08dc7e147a7833e147c3c787d3042e084c0af81d503a240ea15fc1fb0bea429c07f8657009617343ea829f0ca634f415283c1077603cc2cb96e50b16173c2da80fd080618ac3a7871b081a22ac3a88dcd286e119c93186c90dde0afc3d3810d13f51e9e7a387a71e463cf47a18f371e76074c28a90aa93f707440cc82130fa21e8c4fd8f2f1e5a3ccc7939051092a177a4fdc15f13f50afe78c8f0d1e220afc7894dcd805e00b47f948ab818e0314b2486fd0bd2535427487ad08cd1f560fd85f5214e03fc32b804b0b9a03cc2cb96e50b16173c2da865301fa030c062862b0852109c1e590fb11561f543ab8dcd08020d5c09247d588063cac0e98f171e1e08543e887d50f461fe47a590131e2a3c747638f20a02706644fd4f4b9e8e3cf47638f4a93f728444fd812f00824ed27ffc1d302be067c01d92d704293fce1ac84329b9b03f407f80c3018a02fc02580650eae592420085e908623ddcb4c954d1b9922ae02590a701fe03cc07e81fb0bea194c32b85cd0b16165c87d84270186031405f8065220610c4455875708025a64092949d1b9b1c6c9d048ab8bea429c07f80f301fa07ec32b858b0b2e012c3298d3d0b9a43ec881808308520f341e584272dca01946e683271c4608cca7e8755115641c481c90812116420c83281d10a2a5772455c08303a642ec7ff900d2016404c7f994c90a2a1a2c4554dcd8bea1b3c3928669024a3732881c1fb08520f342138653018a17a4b24875721ff092c36850fb83f610a41e696e5018603140c8818d0bc200ac01689d3058e4ee423350bb82be067c5094f1782be3c5a855c08705ee0b2c96750a783f617d4843403d833600f404d50878096491c03f84c70cad41a61ea9680941b2cb4506820b15f941463448b0b96161aec59d41edab76079c0e3411b823607b257bc0471acd11de07d822e8023056c0ac80c3003201fa005c52f086e121a004c00908ee002c00888aa94b3296410582051409296652c820315ed413e8278d1914ca080c581504fa09e2ccc1008aa4a09f082c1028a12a093017c03083888d231abc3484fe38bda184c2f24f53833e066c807878521c13ce607490a700e53b6618c81e09d37015c13a4ded8d4a12fc1584de58bea15b44eb4de18d7248d26e3c13b2971273629884ea90e71c1c439866c934b0a3c39a89978cc21a8a4cad22b0b35264e2be84dd0a1d259e37186ce92c71d342ce494f87d6109a490c3cb1241) (ReplayFast.packedGroup 6 0x195c328814d1fc100ee05e818101c20004038862b08061e9c0aa80830252190469e803b023607f410b8e7b1cee39fc031851507260e5c73c8e7303aa0c0c998403b81c2024c0fd84030c56399c73195ad0a2a00ec0ea81d11cbe39542068413011a041ca4682511cca13c428f879110a615342a880070e0a49947374251a9d614c42f09574807700ec07082130f9e1eec3c5809b09da13c473285312aea17844308e548253173405e80e1000201c431584030f4e05540fd85f50ca64ebc0948e6b1cc6075c29082130f9a217412842b783de503a128c1d70c1504a62e681fb0bea194c9d7858b017a0384038862b0806046ca748129042f074410987cf0f761fca094c0e10002046c05e818102aa00ec04996e500e2020c201862b1d0639ec73b8e7d03ae018c21682130fa21f3c3e6878b29ea026417a82c902521da411982b7058e39d2094c109025205641da8aca83030384000807101265b9405e803b0c56100c3d3815503f617d410b87d10f9e1e8c3c5812f08f2026c08484ed030217341288653275e0afc0ab815903e637141dd947a857f100c07082170f9a21747358e6303ae5c8a128c641267e399c72a84f104a239920c0c5f50cae194428d814d1ca90556315840301c202f401d807102d61f6c10b40bd83f6038400080710bea02f432b85cd02aa0afc0fd86530cae34f40c081d103a60e8408d87011f71060601981fb0ca6195c69e80e1080618ac10987cf0f761e5c3ea811b267e06041d0479788064ce2303d02d092e409215fc5f501c2000403881fb017a195c2e681550ca634f445a415581265b940aa421583a2084c94387ce841f14c4aba415583f62c3cb818b06817b038400080932dca01c405e81550066083c10a81d103ae181c08d8fd2842b0384000807101265b9405e81550066100c315821327221f42107c403042a07ec320814d0a363eec7d5817103a2083a10ac1d302ca083a0aac1fb042a19040a68e4f02aa38dc0b38e49096e280210ac5f50ca239442e693af160a39242d58e3702361e5c58340bd83f6038400080932dca01c4201862b017a046c28d8641057e181c10982150f9a38dc728885d0a42376a10ac2bf093a046c10a8a0510b705947df4215893a046c24493af042a3efa15fc11b09124ebc7248fb7006622e20c0c10902fd05567278e3702ce16a450240bd88060384038862b000202f40e882130f9e1eec0c0414d8bea19040fa859d0b0a055a05ec489275e375a038c1fb032e066c0cf82bf00e212240aa93af017a053428d8fd109363f320a6c0bd057e01c42448155275e066c0cf862b0c8235040cf811b029a181e0eb81d31f7905360cf814c842b40cc2d59024829b046c24493af080605344db8fb6829b00cc0708e40817b0afc038848902aa4ebc0fd80e1000205340cb819b033e100c3158e491c72046c71b81d30a36190472885210b56216c05e82150f9a2174303485b881a084228dc5f50a35204e16682f7065105562fa82bf00e203840008197033605340fd85970ca21e140aa840d1026216c73b4885a9fa0c9a42dc19b1b96126c86f41558bea07ec2cb8651032e1e1415f807109120384000819b029a172c201862b085205543d4888503a608543e88781275e4f5c42d8e7a910b40fc72a84b120811ea662d8e8102ca40fa2e5c40f0e9d053603882bf01c200040fd85f50b9605342cb8651032e1e142cb848903364ebc42d90de829b07ec2e5819f033603840008093080618ac05e814d1c723d3c01981d50f0505360cb81fb0bea053428dc6511c5216720a6c1fb01c2000408d82bf00e212249d7819b033e172c05e8423079a109c0cb84030bea162c3208dd91bba05340c681930bc613f4722414d89120384041862b003200b4084846709fa503c0e782150fa21f343d4900b00c622140a6883f06023fea0a6c46d0a3614840a690a2910b405c4428fb49bbb17d40cb82bf00e212240fd85cb084e108c1e6858b0c82376422f8ddd281e39161a38dc49bbb041429385790cb61c443674dd986125384163801b005600bc0c985e309c650dc23345cb8bea4f9c2fa81fb0b96194431580e100020afc038859709124ebc6ec811b033e100c72281d51bba39247db80331c8305943c14ddd81c2020c7508e371ca2390429082fb1bb93a8603181d501c2020c24e90331f7e4014290816505f64b7a722ce45202a127480c4ddd80c6075441f87990f9a1f5c10a81651ca2376e2d586069bb3066c0cf8dd79c7235067e6849d1fa91e0e3ed82148b9701c424482bf033e066c0cb80e1000217d432085cb0b3a4ebc7148fcd1c72126c7e845cb832e1e140708001032e066c03882bf0c8217d424493e703f610941e587831a82216c22a80551ace376c2e58dd7006637622e5c16702e2172a6edd3b321d9376622a82bf00e212240cd80e10002100c3158dd7263a1f4410a8ea103aa40ea6ebd3ab1cf5350602a8489145f119c016813e8f0701540fd85f5057e01c40708001032e066c9f384250796100c2288783027d216e42d849b09323a1242dce81093a43ca3c1c641091218ac084811327561e0c42d816502ce3a0242dc0e101061e0c02f81d3042a1f443e987810f52053442d85a908da439c86e82fb0f31216e9eb8e7a8f07395481f849b2079172e6b38e54874b12dc9d74071857e17d40fd83a50b2e)) (q (ReplayFast.packedGroup 6 0x1f6e36f89968bb307c42ec81908f3f414c88c91008f1b03fcb8c42e99e2e0ab2020c0411c9e0ba43cf878c85d314ac3a2929105d2187cb0681f10fb51e7e0208e4f0f3e173c72780410f3e54dc7de871d115220cc30a872d0e5e1c7c3a6859b248a1b343698711244e1d342cd924725120ab2454d6c911271b9438a479f8e3e14ac93586272c1a07c43d6478d8e9e4b542fa926a808301047278ca88473082c3c6863480831c6c3cf8041021703f4077c04b00fd01067de87130dc64cf438d86df27760104085879f1e76539c11c80ef093a125474b889303e239fc2cb8e4d02be4d142378a5091271c4c36f93bb0e36042c79d86e3267a3ef49d6423984721c4c36f93bb0082224c24e84951ccd224e11c87130dbe4eec0208e7b092e39b211cc71b0e261b7c9dd810b1e761b8c99e8fbd1c9e07d411c80da81df3ef4389871b0dbe4eec020810b1e7639ec24b80ef1dc60d2493240ef8e261b7c9dd80411cf6125c38d80ef07063ae414d8eda81df1c4c36f93bb008239ec24b8edb1f7a1c4c371933d0e361b7c9dd804102163ceca738e7b092e3a740e980ef0a2a0d2414d92671d7207c47428303010a224c23788a89cf73ef438986e3267a1c6c36f93bb02163ceca738f012252039c8e393eb24ce49940fa81f123c642a487881651cf60a848a8803725cd3afe0b28ec29cf71c6c1c1829b22e908e6b2482390c4d1e7e38986df277601043cf863d10ca47d42488f0090cb125c2458eec8f3f1c6c38986df27760104153879f238e122c8d8479f891e12548d6410badf21d2a020cfbd0e261b8c99e871b02161ef479d804127590ba62e7862680830104902810b1dee03ac38d81cf03ea07dc0f5909f23be44940b291b905364bea085c0410e360a9c8dc40418e36010407e807f054e012c8d484a123650106a8c8e4f0f7a042c77884a11dca01042e7861e82fb1b2428640419c9e1c6c389933d0dc63ef4a738e93047205f475982951d4a165c3138e49039e07d40f880411cc639ec087815f03320ba40bf42398e363ef430a823882fb393c38d8713267a1b8c7de94e71d26164c0be81f104730d24933417d9cf61e7c3648ebf0472165c3138e4903ee04340cc817d1db91e7ead485e882172194085812f8b261d3a085cfbd0e261b8c99e871b2a32539c257911f10ca393c3a685cf0b2e162c313861f203e07d40fb81f102d600d484c91d90bd243ac08586c90332462c09793230f3d3bfe77f849d24053ef69008e4faac642e43708e4f269e1c4c30086410ec93eee1a382b29f6f04ec7db4fb9851e0ac27dbc3d30bfa570a7dac08b011a53027d7c5450c753eae045808f1f953e962e694749f47116ca4d8e949f0b17ec22f96fc9eff17d42e694789ed3173443c4f6386024b4a7a9c4bb0b353d3e19e87149e970244047957a8d8700cc361851f10321e1a7a3d3cb0da13d0e884816520f93cfe24e88649e7b1cac9484f3b819a0324a8785cf0c413be63448ef89e6f0f549f84f358e4a19f217ad5c705e93cce32c872d0d4e56bca6a48d18e422342797c1471f5d17ae048808d0e3e17ac794c5ed0bd13c9e048808f0da53c8e06696ea9e3f1cd478f4f21879a50ca78fc28f0d4e1c941d54b078e6219845834f1da5ee4fcc2864f1b805e00b41ac4f19867a54a278bc01b00fd3c561e59546846b00b42c3942d046a178a26dc4db0c22178a789c2f101ee02c2788c3d104ca0baa3f7c12b06b90b6616c87ef0ce53c3e55185451509213e99b884e9e1b03eca6c4ec78d5e2aba750d669185a1acc6174e838a0203e429385789d030cf49b54e7d8446194273cc25722e139de28394289ce70a4c1544e6b954e1acc5544e658dda1c5272fc8610e25396e2b8871a9cab19843674e51aaae21844774e4f8dc21c4c3e987149c8b45748448383234d39060f2882e9c730f049ee4e2986264f426eec3d52809376eb3f80309bb317743104dd7851e350637786611a81372e1d583af03e65a940ab4d418e621a8a69ec3cd07da50ca62dd42d0f0a178a583c6ef0d412c1600d93a29403013405b49e58bf655624dbc24f246d26d637788ee916b1bbc45a49958e7a226c4c2c7ff12630d6c48bc24f286d22e607d8228916b26d49a7488b8bf6117c2cd48618a725c1a42ec3c905551fde2e684668fe703a407680f11d2d1f6e2c087ac8fab1ae459a47d3a69e4f3494f47d18bfa2652022c0452dd91e5e02a859a857f19848c142138f2e084c15f47cf822a04642f247cd8bfa16823d4c3b727d91e9e2b393fa8f471b7ca114797833e0afa3c8c30305011c0638f968880130be434480088aa3021c04290d68a9b148c445451f81be01ca28dc529090911e61dd828f055510b6b82875c881b17ec2d143a1889219b21cbc64f0206194217acf1b1fba066c7e642bf9e9a066479f4213833a42da0a6c89d0e1d04264f2891704ae24c2000c5f5252a0002038c2130fa61fda01dc98502e20594842400183f60384000803b0b2e053415f85f50ca201c43158108842b08540b8816520ed085617a8e5a8213015407084030e9e0f2c09f8785021208543d442f582ce3b2215fc0712b8a27fa128c02b027d085e014846682ab196c0aa4181acfe04fa0a6c5f503f600ec2cb814c82ab5b249b3414da6861942094c3cf039102f6a7e82c68077038400081fb0bea02f40c0816d0076) (q (ReplayFast.packedGroup 6 0x7fc31a54b395ca04b452250358d7e40d2a57d2450d99527629984ea9c6f059c71b549181160bb2a46c025027d51ee1ea874d01f60542a3cc6f3284551ae2ef91cca8cf096c1338030a8a7091434b828f06b10e5e1cb82270ca150fe07a8226a867053c66a50c3824a1b72819d033156540de0738e469ceb3f94b9390529107432485a90c3206e220c73a49d389c6274a612cc2515aa08145f45429900a1ed44388179095e18ea584c20b04022baa507caa114c208145074af595ea082c5845417a44e0a4c18c8762a81f05eca3553fba20617a297dc121032520de42388369fdb040c97d43e583c60f9279ac26d1e6921961818fec89bf1254432423589be08d2409c0e310254fa60f593e881430f3c05053cfa79e4b029e3c0d5278d4c9e2fa93269fab04147ea50dd80ca43727eec5151fb921161e888448f5f04143d753f18bf658da26dc5ed09b534f61dd8d3c801b090400641c58682071228fc0330a3d23a629388e8862301a418853ef8bee55929f6c5ef28a502c60db80b0a7af13243c640b9810602e273bc0f91ced4f4e2fa96b0a79f1e84b1753c787de582a934c5fd24d13b4e00c8ed2a78b058cb5953af879a5ada9d6c5f12bb14ea621784390b414e8e93693af0a19350e36686d30a6e350a9d0cf6305614e4625b93a88c5b03d4316433f8bc20cfa955c05325554e3609f8055292d4dee0298031027e09d422a87d08a070144218850308cd3fd62938ff4891b038c24643e5860e0f92458c71f11614db62fa85cf0c9d36de38e87251b6d4dae09c81330db94ba621792e88db7558487892c086430c8436d87088f4b08143d2517190e245c29b2c5ff0bd206cc4e953518776442281fc147207d4d161e78345043e10a29a1c34b1cb54ce630d93eea66f1cb4a6a82972b214cc626a939909a54cae0f5937aa64f173c2ce53238bf20f3ca579018a63f533439e531d851e4872985c72d0cb25354ad795969cfb17e473e52fd83de064297dc52d09b14b9e2e09658a5bf0c6415840ed8bee4db2038c0ed00e14b6e309934ea02f0f3480b4f43872e15e43274ecd9e863b327eac52d1fa94b5e2718190a5a718747f552c381b6186c37a8feaa50f503c2f3527d8c364f8a93ac6ef284549ae32d914324cf116433c52038da61b3418a86fc9cbf397c38d51fb8c9a4bca8f6c101045d466678d93fea1f3051c1c45065828e1ec2725d2e11c953abe87c906502ca3aba3a4c3170525163e38f858f2b721d228c5c5cf0e95461614a8714a0730fb481c5109a2121d7240dc81b0709227644e8706a307095ca56517b9d6e1c8c3d651718c0218e28abd3850da5225e147869b0d2a09141ac407180e2225a8a8c3450851451609c85972b6944f62e089989c4f059471351358b02138c62d85a0a2470f2cb2551198e62185c37c8758a2171164340510988461084430875a9a5301ac6945103831a064c0f885e2a1f74ffc23f50f1862e4f42875c0c527a5439e07a80b4a1bf1b8447750dd81f6553a86bc7310eb942ee9c6875ca157327c1058c86a14f149c275482b9fe6145441541c9839201340e350a380a6013c0e54fc39f86487283ec3cd25a941ee02692da816303d402680b09b7b57e41bc47b1825a05cc3d8835c9b6f4ffc2414db1ad3a1ca2418c6d305e214ccabb45df8bbe20c46db86bd0d6e36c26dbc8311b7a36da83cc6151d8536f633588311b7919d633a86bd246541d601782c7062a11aa839c4e327bd41be2a28706a0c7099c8cc50618b065bba82ec7a3057e493cac54e65866a399282dc6e52789415e1e896909e6b3cd4961505188c20832820c6df26ad40fe3a081730f6a228a81dc3d104ca1ea20bec2ed05e61d340be503987960d3c49083b5265610827c1c02d003a04fa7afc0910a625392495c92b1f063d7c1658f78a0672cfc0968c3a84631584118502f83ca22e27d9c74d08450cfe0f891ec82df0cfc8178fb302de3972817c16902c6390a813c71f0e4e0eb280cc3cf28cd405e1a08420a02b08146fb48738d5a21ca746c03b1d19404e2f89712881b115c20650078dae1d8a802c3d3287d400e8bd8383215940062fe95589fff17542ce4ffb8bfa167426187cc8ceb1af433a4ff988ae175275bc4e30da52116138813d06f91f0607c80ae8f1f1c9438e83aa89b30c6ca76417f80ca131cb46409b879e1092002c51701ca13c40bf87c125d621143c784d9000a026a495c92b230a0b3c8a2492b85a20b3489e483f83de5b5a3d7c30f0e220d323c9c3cb1255177e2ef8eb70f5e351a13ec6fd0a661b4a03bc05d107e4c3445d87930efa4c840018077028e09f27fac4fd0af13fce24b80729fd304147f44ff18a563fbe32086209fdb0e0c13e46978d2e1a7c39446958d2a5b9a7f5c7590e3a1b327f4c30f264d3f9e00e807e9fbb122c9e34fd58e2215f27e9c4fd2c193f3617e8fcc9fa317d42d04fcd8e060cb27e5c0eb11753f2634e8fc78a6e121a7e2c10125953f0e14e84269f831ce42ea411f823a047a7dfc08706024c32219c433297d01ce0758072850349f41404071880a07540384fbd86921c6c07f82b290cf1b843ad4691a536219c34842138426549a7d6cce519d6053c6784f6383c20aca746d1131d1a05a48234f3b82d205bc0b88fac9e2f0f5c3a74ec38be65aa2742c5ff0a1139fe8858ece9cf7021c7b149978e5a) (ReplayFast.packedGroup 6 0x89c01d806b00d2019c1db807712a2236c4e195d72b4501de04e895b294200ec1db893b019e030411388e3013a16d44aa895b0b9a25b439f88a310e2226c3e1800728620814ab4944923b618ec1ee83db01e2145c035806900ce01946f78df31bbe01dc6e4476b8e4e16822e9c0b3038516a61e285d288b3099480243ff8ed625fa04ec3ff013a11643b596e713ee00ecb7380d100d601a435280d3280e1cd41e489f50b5244ac46e45a98e6a019c46e87dd138a051c85686b913d2134e136943688b30ffc04e89f111ae558c4f784590b8226fa22cd56308b2255446b84d303f6080447b85f90ca2184c4e444d3aac627bc4aa89ed11ae033c06084d3044e26fc91788a5104a3b146ee891089a7558c0358065000e268426889ed225a3b3422d89d888b327bc032806b000e268426984d113da235c4aa80d3019e03044b6822f0af6082c2e38459225a3b344ec43ff813a001c4aa806b00ca16a43d095631342235c4f784d307fe14ec4b6820b0b8e51922d4c09d2dae27c204ec03b000e0274ab185a913520ffc1e280388b530274ab1899d13d20274ab188dd013a558c068868301a61bf44bc956300d2019ca6989a30b5241b434590b28b5316a44e249a380d601a403380651dee05a485049798d5a27d204ec09d12f1267e8998dfb0d0a37ca0b1c06700ca3cec72b81631c75267603580652a76027400391fd2ac626a2482d1e922ca1a248f0409d8076001cb28809d13461acc39e88a5104a2674aea899f286e0a84134890512aa019c0328325042a3b124cec9552ca202744d186b30e7a22843bb806b00ca134c29d9229133a38fc38386d729a617044dc4e3f80d60194a9d499d91a659cc460409daca2001c04e8e3f2baa267c33c90fd0e46528a04ed651013a575422d88d2813b255406780c100d602741ff896d045e171c10596eb1339027601d8007133e43f4a5285f5133217044cd9487013a194401d800700ce019400f80151fc20dc409f91430c26266a87ec007019e0304035806912da569411785c721fa5bae89086892259268e003806b00ca268ca9d89dcacbb1704100903eaca34a6c44d88770d5e001c33684431c7e525c4cd4e3f80d6019426841c7838e38fc0e155958b724cb2a23c6b313b13b3635c86ad13dd246e1ea80ad05e51336359806b00ca053c266814c8b630f643f443ff80d60194b2e403b918e0ffc2d8895b12aa019c03294a102de00ec093891b1d9a4b9c4934ecd92aa01a40328ecc9237019c032816f024e00ec03480672b2a246c49383a9245e0f64a23559586ba01a403388070ffe229440e922f081225141ec83a8a943173401c43ff87fe25e2895c5c1138916c64ad80cf0182019c03285b1045e089c2e6813b02dd16c64ad83ff12aa034c067806900ce0194746959f2b32173409d896d0416411c89589c3028e16ac4a885b1075256543aa8626a257019c4b6820b208e019474685b52b3201a4757932522561cfc4518871128a23842d592b4a64b0e0ca24520182760f4c3e6872706f144aeb2883a89cff019c0328e7e9d9b4c94895495b800e256a2e9c5d300710ffea5083fe92a7173c01c43ff92aa034406780c100d2019c032958f07fe480492c896d12a62374117820b1d5e3b341c19046a403563c90056e780d601a439693b6adaf01a40358258a9a701ac03494d2ad670f64b5949d78bea275ab5bc5f50c9d5ace03480671c895ac62e6896cad53116c9f056a58b724a2ab44d5cb0e4650eab2cc5ab215d592e356866c9f4b17d47d255fb80aa57ea916c581245958de92886cea3935c1488444df89be3c048e4920490531b3436983150179137e41484df1ded58d6b1a8c990a8a3292b1ac5410a9232d2b17c5b91935582ea438cc8abff07f49cb8efaa32357fc2d94f558e3a518a32fd67f0b224aaa0cec65f047619ea0ccc199033a066c7ef41999b9e06647aa501d99da1aec6534f7b811a4072072c0e51f1a03c47bd40e581c603948c856039f22067c88b55f98eb210027a2c08301123d12980c085260157d639485dd8bba14c421e43fd81920ff2af6c5cd2bd317d42d155e3a4561682aeec47b2835576639485878b12161c01850c38e46430aae3c75b0c5139ee0ef8e7aa26744cc892868b220156fe2da86011a7156ee32b81eb0c9d56e632d9479240556d62b684caab5f1d743288fed0c9d56ae1018af0ab4f17242de8a8eab1715cc38b558988de0bd2aa0c5d529f5506633482c30d9d44be0b4912ea823489c367530387a255027eec589024920b67ee882d282136ce0478db2a2830214981454d83de506206fc0df0a9944e606180d70af93d6e89c8f5b059a4502ac3d28f2bea50ea6edc065008e376aac1c0e3046d36ee6e08dc30d5a36ea1cad699072955ee39186d4aaef1d6c430875c80df00d4073816b00dd55965348d350b7629d2aacc08701063dcaaa8c5f70ace1c6c28680f7037d553e39385830b0a58cc8024d2d94d22a4469685c51af5176609187850bb21672aa6c7210e4a1a8a0dfc50d037e1422a9bc3d515e1549e35883a0aa230b0c33496f0a9db1ccc309875ca9d30b0c12654e58b9a3a542d194cd8b0a04faa36c88b0e4651b2a64c6690499206e40d8408a9831ffc0ff54bf83e20642387c5450e1d05f60be8716842f005c10b41ff90d6207410581ff255152e6052817c83ff)))) (q (q (ReplayFast.packedGroup 6 0x208c64c86e110e23ebc65240df9952034c653872b12b2257431a823910da21d442b88250b5a16bc94b92a9028a0f6417d929f10ce0f9c3778ca5102a328c10384730f31034e64e8739148a030464f85c72ab503463838ca4819f32742c08ca927da50ec26b8c9909ee14ecb1a86e108e21fa2060c0070182329c64e85ed1952184c4af8a450b024fb464d943b09ae139c2e0922f19325484a92889b104a049ca5988470f9a110c27b853b142a194c37b81fb28721d7a060c007193a17b4654861312be1cac96d85cf2b5d01ae3bc863a80d31bbcaaf4067adb20732032c1e50352089a01cc451101d00ce05881b7027e046495f40218b5620b200fc007026e04c200ad5012319002608f8156800f002400a83c7002a1d2c00a85cf001200842e880070bfa51ca003c0150eca1804067801f031a001c03a899a804300544a9874b002b00248d18009004201ac00a801f006604fc034959f0072019c032816f0c924fe204ec6d7263d01a603480330042002419c834711b2230446180392baa02742da8e3f2a3a234a035c069002a007c019813f00720084004833900d6230404e85b5290e233a04ec8c32baa005400f813f2782058a035c0690012008420f8015003e00cc09f806b007102662e0970880d7019c032806b11d6249cb84812d013101ae00385c10c7201ac2e688e680d71704b8494a1124901a600a801f006604fc01c80c10042002419c80af00ce236c48a88fb138624bc0968dcf012e26bc2fb806b00d20eec8fe910b12a24774797406991b60084004806900ce01940b7959f0b6a07ec20b83a920ca2542035c02100120a849fc959e80670084004834700d601a403383c100661e4c718946f11a2027446d89f3138625444f1959f028e3b3420b96b3211d0276010800907820f2c019837f00d201aca3788d1049e38c43c98603013a105c8d396b3246e252204ed59f118d00ce00483c100420d1c06980d10066248404e971f0dfa27dc30191d3006600240348067243a0f040108921082e5c7c04e8603002a03040108009067202bc46e80650292001cacc8f9101be3b6a0a4c06900ce019475740df860a037a019c01500120f040608021067202bc035806700ca001c0a488db122a23ec4e1895123fa051c8408e5d1e5600cc28f80970efe26bc3ce845720fe10ac226414980120f040108347063a05242da85a902e6236471f88d3099a1ae446b83e104fd05ce2d485b5004200241a3806900ce01942e08e8d128a270420b8e3f13721ae47224149800e005400483c10182008419c80af0e7e228444c88a30eee20243da8871029223144a088e111fe25140b985cd22f23e3c2b08097128505ce06780c100ce25b411492b510c656620a4c00700120f040108347063a01ac034817311b238342cb8f3511a638247018e0722a63784215814882e7049c00483c1079600843d087dd000e002403481fb082e05cc0a389990b9a0f8a3eec009000e019c0328e8d084617341ec92a313311e860038015024e00241e080c100420ce405780cf00d2019c032896d04523a3475795990b2e3cd473f842b0f42080c8238f4d02f218ec0a3803310551e860108009068e0c7447c88f322a61b5c345971d11ed1e1e2e0903e8c730024033806502de107c7f0460384da00241a386390c06511c31cc6af0d7227b2301c009068e09b44ee40218c0600e403580650c7201a4156878709a2116c01086031d3600243c5c5f524f11e1e30194a10c73180c0348065055a093c8fe89250b524ed2316c7ff2a35180e004806900ca0f0415845a98b5217242de88cc8b5344f44654553879e4c4228acd3920de1804af943ff8ed60df2190c13b200a1c9c3e6427f91b64c7c46c407780ee0df20b1cf7f11a5027600483b52b19026679d8e3702c501de393887880e704ec3e6405b8bde520201dce8b208a05a48824035a522173c38f88788013231c4ad809d0b9a00244aa896d0416033c060822f006a01dc4ad80d30072016c7fd803b00e6160404c400992aa25b410580cf018208bc01a85a900ee02742da803900b600eca2a88a310e201cc2d580090c7101ce03580652b9a3a4a004c5a912da2554105803900ee016c01d9455114a209401a8145019e03041178073000e019428a840b0fe60024b938fe4807701cc01a85a9013a16d401d8955076e4c944a240998c4216ac13f4073806a01dc4aa80cf018201a4032807312da08bc1058e8902c23f5c02dc13b007100d60348067006a256c04e80cf0182016c82185cd045d016e4aa895b00b6027201ac3ff006a25ca039c95b0b9a027201ac09d12b6255401a805b84165ac201ac5a9013a16d44aa873f114a209445187b511421ddc03b8197000e033c060806b00ce016c00a817302ee00d4301904b045e4c6c321862b21324274075851700e621443be877f0f0e13b43c588530aa61acc762809906423cb48a0862d2079180e344809d12b6033c06080670b9a08bc82945a992b60ffc04e803b12aa033c060806b00d2019c30185a911b61734a50896d045e270c1db820b2b4625422d4c95b013a16a401d46038b5227ba03bc0cf0182089c4ad83ff013a16d401d800712aa01ac034806700ca17442e694a112da0edc03b894d11ae26fc4f781470416410c72b904b23b64cb430188be80ef02744ad85cd12da52842e880cf0182) (q (ReplayFast.packedGroup 6 0x27beafd846693db138c93a49e9928e4d8448d477f87aa1dfa41fd0bb107e1d7207ec2af01fa0aaa085c2af02160aaa07ec0fd00fd07b6a4781ec93c73c6c87d49dd861e4b7a4ecc72320c1272692d957f284124d61a289348cdf03dc05a465f849e19ba003c0070cbd271600395e29387001c6d949c1800e3dea4dfc007239126e600395d88b0f001c2c349af800e430a4d4c0072b5d268e00392aa9343001caa7499f800e55da4cec00728cd0e5600383949337001c6a14999800e4daa4bfc0071fd925e6003932292e7001c884496d800e397a4afc00726f5256e003935e92b3001c8ab4955800e45124a9c00720ad25460038f5e8dbb001c36e494d800e36c24a4c00720b5251600392f88867001c219491d800e24724a1c0071fd1136600384d89283001cb53493b800e515a49ac00726c524be0038e50885b001c21647d3800e1f4a0aac00702a902ee00380ba8fa3001c3e84927800e5c12492c0072e192456003970e9223001ca264861800e218247fc0071eed23ee00393d291f3001cb4648f7800e5a72479c0072d2523ae003964691cf001cb4848e3800e5a622aac0070aa92386003963e91bb001cb194767800e1d9a46dc00724412366003926891af001c97a48d3800e539a467c007298523360038eac9197001ca1748c7800e5112419c0071065231600392709187001c93248c1800e4f3245fc00726dd218e003936681b7001c06d4857800e48c2018c0070061214e003922a8663184ca1d4173800e1b8485c84e320e605cc12592d305820cc495092c284971b8427190732b96092c38e88518626219a0b9c00701b2031c06b8172905b1b843f487590e3e1c7439985e50f8e050a1a1c343047120ae00387330eba0fd4a28481f8dc2184c11c83e70fd21c7c39981430f8e3f8a3cec7330f3920560038731223210b23f9c0072a2e159c30c83312a051f76390872506a2219c19381428f431984b80479d800e0fb49a847998e6640e23bfc0ad05e11de6189824b0b5222120a4d3df0292050a301c3870c061c4a3b2c0070dc21c4c1c390b91fd61b349e6871d10cd18e619e83868c07001c3998843279a1d622d7cb070b5b493c93a45a98e3e10f42ee93e2899b025c12b884c88e71194ab585a088e302dcaa2804f0d011136b6480f706990ade2f884e3056e179a215c0070b0e24d401843e78bda184c391871d0bc61b1411c43e38e5616049a78efb00ea4fb4362854d0e510f861c58728877316ec6fb43058e5617bc2e783048717001c9c24305800e184ca8a95af047109fe2c087288473184c3ac41ff800e594a0b9c4e72585058e3778b0724da508a0a4c66713990516ab28d2c81a70ad480340d1828e37a2060cca9193a051464f85ed0c26034c0fd86510182173c65340c181a607ec64e8ca9028a327cb81853b0182321c2f686130ca216d40a4873b11421ddc0b186d70dc203420b1cca90182321c64e8145193e17b430980d303f619442da81490e7622644048e1b00d2328caab8c432e061d7c70e8c9b0a360f6470a868b0b560e2a0a4c06919461acc0a48ca4828b32a40608c87028a0526370947c828b034c0608c87193a05142f8874f079e2b941018a44828b32946548c992c6a05140b98ca702c658bc0a4416399521d7c300816282e7034c0fd80c1190e32a477d91230c022f3464d81731a7221ac43687ff10ae16bc93d8a44828b326c0a281738b7629120a2c0c1190e32a41f68c43028a180464d8c99194a34e44368857252e29120b1cc9b2d4a329a0a4c6d70dde328c359918f299641ba0a2d6350c5615d465480c1190e0fb462183f101a63274522820315ca5b2c0ae8de7028e326a098c5f109c650ec2f3923d0b12063206fc1471bbd034e65480c1190e034c95e8ca681a7001c65480c1190e32744af80d321be1b84098871d0e62050cae586cd1946489c273926d01be1fa4b82834b0e2e562c979899e81bf001c64e8ca901a61b84098871d0d9a139c0608c8712be187406f4131800e32a40608c87193a034c4af886726720fc406fd299070d034e6548c9d194a034c0a480df19421ae464d814502e6058c09885b9193d05ce38f85e30bca386c936941d1c2a16ac6f54163994a052406f8ca10d721cec45087771102378412780c1190e32a464d81450eb21d7436b86ef22a6328c18e868f1bf209dc20a82aa829317bc64e40df99521d3c06f86b3286e328ca4a926d160d037e0608c8728e6037c5e64145993a32a43008613193e16e4ade40df81a652cc95840d38182321c3468c9c8183327406980c0819f184c32840c195ca03041008a448183033c6538ca9193a037c64f81312a4220942f6861301822f348ed831d08120f643ae87e90ebe1c7c65285e3064a1b247888b66826317b430985b50ca23af432740df95ca081431580cf194e100c522822b0b8e17546fb40cf81822f342018c9d148a033c85580df045637c41dc8c431936051c6ef811f83fa523c03a40df993a034e0608bcd07a64b52067c0c1179a32742f680cf2e262d9a067cc9d1952184c96d8c9b0dc2329477d83d901822f341928407103e20349518c430772563a060c0c1148a033c64f8ca901a6329c39581ff0b76326a067cc9d0b0217bc3ff8a4506ba049ca4385a10b6a110c4238c9f193a16040698ca7080632a48558c9b01be1804067943b269e) (ReplayFast.packedGroup 6 0x4b4e3578ceaa0c70f540539062a587027c83152ab87924e82950c3c11bd94a766d392998b8e2ab23cac5630bf6115c3ca9332a52f0d1c946c2b30562078418c87148a9b15340f7949f06f12f3609d8bcc9bdb04ec1e9920106f21ba622e844f11ed04de30a895a803f04dc135825d003d04de1e993fd06fe04dc47b401f87a6007c47b837888030d1c9ee842903d21004374828d1bda577a470c21d11c127f64fe8a3ca4f732f42e08a4ca4e311f43104e81914e3a0248ad60d122949a62e49708a4cb098c4294d2b9a5629ca92ad123290d35e63098d789e7f59243294d798a9a1d722a5c5bd0b8635e229fc63b0a9614fc9664ee589323b7231ecf3f0c7a3b942508ef0a4635a8c76a849d236548be8da849d1dad2b96abf82b28db71b9cab086db0cc5061e57281870c2642ea915d6cb1a6d48862f693faa43b25cc4df892522a14826200854f818a0a34b2f432baa32153c19587330cb64f84b6a846511c61ca4a638852a3fb0354ad951e18b3e27142fa85d4a31b19dc8f04827904e29ca004c78f001142ae063834c9f831ef40604fa38c2e036a72fcfc7277a1d62229c4530cf139763b193b90dea13aa6d5c3f30dda210a5ffc45517fd0cae2a796a91cba153c9f0845b1c7e0cac2a7951927c25b54a638bff1b7d35162c28d3784de097c0184cf587d20ea25ffc65908ca42aa1d8d4f7253a15ea195c54f06563e8c1d84b0f87a65a021d8c54f2ce60ec24d5c5f501ae14e494648e18c2a194a1d8c54f065617d48a183b123fa3c5a1d8d47d1a8a0c6c1f5906c86572384b54854e80070cac00183b10fe9269e371957491c3153c37f9143231a3f0447091fd14d2413c67a8bff1b5629dc4d38b0f1a6e26ac0d34dab8d6e2ac459e8e5f1b5547f6a639519076e0d3c136867b06f619747c351e9941a08041028a9e91c354641dd834728fa50dc38d969b2c1a14b497980ff1eee2384158865b27c252541ce83a304fe55d28f0c58b0e513f062a78fc1237947761529436a3933a3454d51c19dae403c0b59112a37b117ca4d888aa36f4eb431351ab8c4655f4389518f8ad6156406d4cf59a421adc67a518d8a9e0a46a8c87352a96535432c80572daa0a44acb4a458e660fd452250438ada275c4b68fa49d03551402284d49c7f1adc060454f9c7e180c2a747bb8ac617ec99984571d021e56005950a8c07546437086028a9f410c67241a78b8e1cfc4528825114621c444d87c304164ad431d91db0812145c07881e305f64b342a78795012e535c3dd81a7021a060a8bcc44f11f1410e357904319d545962dc91daa0db0d1ca8c871b28fa14b48365157803202ca6a2d51907760d1c38a871b084e14b4081856d043a036c18c965e9a7f351469f86b71b69351635786bd1a89454e97883a8839307240598128a28b00bc16351418432108a89ec6690d9d44ce2ce84c30b4144ae2bb92f3020a109a28cc05b0a3201d2891c5810bde442e9fd81150bd141fe83f83aea213030cafb51058dbe1c4a87ed6df05230a4485550c387ea0fcc2b850b39ed216842f7861ea157214c4a0509d88ba135402385a28ae315742b880daa11f0fcc06d507f869e0e4c0ab811306f1236e3cb88da9f0f04f47c350738c4e07c42f4506d8ae6036a331c6a50d4614d433150658ae6157c06d47978f2e1672830d5190ace47044b68df6a0b7015caf05057867a4dc26bed0571afa171c54950578b7258e2757c5811d5d411629490faa08738fc81fc735051e1f6a81ec1f701b540e62278030832704540c950078d72333a7f2c6bd018138fe7f28e3f1fdb1abc35c8ce69fd3555c29c88ee9fcb38fc35c8dd719dd0ed61da8dc6951f2a3c6bc85c115412a3e2e385b9151d3f7617d92cc9faf4ffc2684f87826a00c27bdc2251eef0eec1a284269ebf17b432b86510c2a215a52ecafb17d2026452e4f358b822ab225fc4bf0982195a797c61109ce178a796c2912dbd3cae0c48fdc9d9b16043e6845d089e3b2e33089409d5f51849c94ead82662712745d1b728a93a261158df09cff16e46c04e5f825a50a41ae4e5d8d7e0302728c8dd124138fe6728ce11bae221a71cc8e30e5138c611291509c3b080c7d74e1b8886049c3e64e0990120e12703c6df28f922460f48891045137ee1e58e389bef159c6f9c5f70cad37be27486cc93433edc4d04de982763edc4d08878979b26842ce49ef93de02b45e649798446544c4bc8e7c9bc31bc437980da9bbf1bc4abc852f284537261028db3812e37423d8c2010f611fce01e89c482931b840a488668ef3185c3f941498ef205226d8c2030b764192695c5c11a55350e0a390889a67214c2ce49a993521d62696c5f50b02521c7f186132411329e2fa94870c2632963e7938c994708047624271824a4144018426187a216841ff85850b0609c4130803099430cbc19d80da993b3b2c2028e9c9937031418c961e9933031492a46258ebe07a43124021a3723e448e891c7211200848d84c87818e035c1134c43873a0aa25e6c5fd290e16742c2806689e7105c4cf44f187161b52277c4f3179a13c42778f86979b46ac27a8f8a89e73e348de84f323592d9ea8c892695cb5b040ca8a458c321d72033c067039528561e7879c93df17f4a43859d0b4616142c1846713de014403349f78eba57243ad49f5832a04a24f9c215220927c653985c71a65))) (q (ReplayFast.packedGroup 6 0x4bcc38d44f187962a8434e93ad0a9e3c546b5837f056654641a88d2911ee0304b62859706660d1422884f10f79153ea8c83cb0d3a09749b0879305624eb455095650cce26b431e854f2bc1578eab591ccabc3537c36949ad805a0f2c1a789ad08654d869d6809108625592718c73708651e4e34e8333068a54641e5825d275a55942178451005a0304a70915109e33714278469d95420f2c34e89211ad60dfc15982af2a321c9c1a880c1027a0ccc1a295650526578493684e509c215e426f469d879609ac12e9361056238c431e8793069e1a7409a809107164d9c39489ad8746108234ec2b10f321a74014808b017e033424195c90af2137c4d6469d8f2604d41e593672aca0e2c220869d0d9938c69b082b104ba09ac55083cb0a9e54649b395652bc249b427284e11c6247e2af0c66108821a7c34e80bd0da94d869b083cb04ba09ac048956509ca49b427083450af247e29b0c25d04d62a841e595192aca199cb6286d2954309949b04a6994d22a842a18a7cab6b49b4ada55df844a3782aedd26d29c651a24b3c96709d557661e587470e961c842cb8378abaf05148e6507f87460ac2407c28f20fd05164078144abab15d43de55cdab32109aab2c8f72ac929a62a085491505203e534880eab9317ec2874ef9853a2342718c5751c6215e275dd26d2b261b52759cef91d661a1475d508ba4da422aadecde1051a508c27280da89e315e42968945019a13c2adad4e30da956ce13e86ceab5f0c5416355a58d9e1b44048838aa3f3137c06051f3a25a3c140b290ac9dd347e48f984af1dd1568e3a987368d3b1a74a71559f844a244277cc6871df1566606280d5045141fe1e5834f0e6a0eac1f5834f0e6a41fa31ec2b10e92108226fc63d09bd224621488910841003e318800eab1b14ac328556babb63b6a767c49724351ede3db956b095e1284767556b9db6128c8d85231a9b201fc09e837ea2a348c4ab54d7ba58e4544057480f901e17142db8a90901f2a8c2df8d7a83ff17ec1e59367101e16742288135254207fa3b9c7731daa124c768477389361dcaac5c45f0ae955de3de93950ae955ae76d91c7092e46e2ab2cf8706f1542e9dd94e3269d4e5e9cb81fd0eb946bea8591aeaab71ad4553554f952235ec1018b2098e7051c639553b8a8235b2285c08b0122142a8ddc1030af5457e8dd915f0d12474aa85ced7092246d28d6d27722f9422e918944c8f6f471c76a84a9235905e63db8178a0e3422c841870520e151d63969600a88715b4a3a95bb288554062b387790ca550feadd943e87f717d42b68de52b6a56ec1fd4b9b945217045cd4f359e6a3612a73c5c90b7a2a32a6bca5b0b823402a69c733047152f6a5e86dd12813fe6a438ff900b551cea399482a99f093c16b54cba58e02bc2b48656a9870c643ad54b78c022162067c5ed019d52ce047808b05e152868c6859ca81f55a4a078f94a93732bc65a8b692c6a48a2a40c95b0e2d51ce221805aa8df1cc4a33cd790e51519683d82f2940b28242dc8a04979b17f45e64a9f84022cba540ca9f0a8a2a0249dc139026624eaa2bd04f225951463c693f189223b6a9f4d0eb11950c2e18582928ae315c438d45d382b6523c98a80c303ce174a8e0c15b262a079c8e0535bac9e01ca4d0c3c91c1d01ce4d0807295a74d6c569427384da09ca9b5c15902b60474b56528188be1a027d8c3d129492cbe57f820b165d3446b4380c09417282c9408fb11a2110e624184390b354a86393936a91e73edc95048e18bda2382139c8f304e535e63908d7884e73edc1394ded9f6e37b211ac5f1046944d608193e888a719742294f45810a3d127e1c58327e125562c68954906320c436747e180c21f820bfc04b02fd3d261dd8fc283bb17c489a400583ba001262dc5f118b50556a9f815496574c540f64afb9b8a056a505cafb1416082c5954ad39e922b4aa26d1b12372122c8e348f39f6e23caa23c629072d3bbe0528eeea88b0844288543987a24e529bdc72706ce4dea6bcc7271af23f8a473c71f2c751d9e22e844f2a8e1ba447385910ecd50be39385850b0623741bd5209a6c63a52200d3dd068e10049045429a7a603029e6d3cd08151236041848ca79b4f3452b53e387a65a3a1fec0cb07f94f4e2de85c915254f361008af2a75b09ac02a837ea70b1c9c9bdd3f126d52f367db8bcca6df3e1c46e837ea6d70d447c3905111ed4d9e1e083cb0e4e16142c181fea6c711742278f8710a63da29b0c33905654d7e11185f92dca0454094503985120aac157824d061201f41a6445999ce1abc670432188b20c84aa3835108ba40e2932c5b918bd2a76b218a9c9cfb36e43578dbe84e704ec19087cd04e649926f4c5cd1bd10b9617294b6939f273c2618e7ca43b0f0490e53519a3a1abc68f532d82b24c542c288789b0f36043578d869d8f3b1c554521d8e62446490e47d5a65a1acc3ea53338f56533a996cb3b0d5e2cda992c32b18f21abc63f53238ab615bc49388150c325c5442b531f8bf649e273fc2030c7526a6295852d2bf11bee2fa85cd2a321cc44d4861910ae1becb8a83171e061a9439183a51d2936a66d486af1cfe36926d4cd870b7236a298dd5190e3e57bc429531191821d6279cc2f91e714be61fc822b03f13c0e3528f030d460e94b3352f588ba4b7e02985a2a5b704fc018844f1389) (q (ReplayFast.packedGroup 6 0x3b8c8f1849723bd3c4e78982eaa6df18c49b3c6df261d4d861a8830b85660c2c15752f98e3a13ba95bce230d49489636995af0d9929ce9128a72a507334c6ddd50f08664dba479c8f31b7549be6728cf1265233aa910c6b919dd345e10182011a2d3b1e35c8ec6a43b4c5406fca570456413c66380df189d485e98a81930c3e4be2904c2272dd147864299208a33f18a432a519b8e463c9c429519799ca4b4c678515587161b7cb425153a62a064c30f92f922a5266e0c981f9026a454c1c5899aa2a73e1c33388912d0944ee551820514c543cea4b8cd2a12b1ae4547454d8ca61534b24500381aa10049d0499b8326493c0fc899a9d9f39d40604ea9a9c20ac21d8c983076139d652b89f31bf539cea438cd29cb71cb42ea4e51818a0a4a6bdc0d92155297e47b90751cb527ce67586b119c91e66240957d25ee036487f4631857e1e8c36f913a89df5a7c36643b187620974135956510a6334c219c02d0bde13a49fd440181aa030c1a643cba3d2297a1e0c34d1ce50ec61bb837f06a23e1c13ccfd719a506ee24296b52b69033606687992a3206ec13c825d086509e613c80cd07820f2ca8c81bb243a0dfc94187210e4a0d444b98ddb07de27ca13cd519037600bc21941bb87860f046f6840104ca0f2c06683c104d609e439083791af606ec136825d0786546472896132aca113c9ca873109de1d4c1938ea90016139449383b1256d13be6b18423084249dc15183b1099e10dc2774279819a10041e083c307965464318826504ba0f041e580cd2a3225cc19383ef04d60f0cab29367089e199c84b872906da39d402d89270b5e0d149d041bb87860f046f681bb08020f2c06683c104d63b3c390837904ba5464b0995651fae33420ddc40104ca0f2c06683c104d63b3c390837904ba0f0ca8c8e512aca04d47eb93950e62333c0dd8753064e56920ddc1bb0846108493b831d0546234ca7b875f26621b5c2da82789faf13a48914ecf8782033420083c32c263b3c1e5951904ba09acab29367089e199c394836d00b63342767c3c107965464200825d04d609b412783c32aca4d9c22786670e520db42cf805b0b6a39f639d889b295a332a72dc725212e23da318c07d054618c44df4e51868e25fe4bf871a91e723cc73e48919bc21a92407c34726e115362749220875f14bc36a40cd819a0ebc12e951908650b6604b82d888670f0c2fa936326ce547a1d7c0cd07864a0c39383512a324822066c3c1019a0f0c1e583792a321ba402d8cd283770cccae640cd87960f0c1e08891019a0d1ca2f93dd07d6396c0dd8228819b04ec06643aba2a6109a0ffc6672b4a49bc37e40cd87822244407840106da0f0c76783ab08ae4afc0ff871f0e46160c0668dcb090e57aa1d5c891026a3b3c200826507561c7c1e0880f0796400c1f5854d20ee17bc66943ab8782203c200836d07860eac1f58157075e0a6421980bf019a15ec998443384ba0f0c72884331fad3b3e09a88911d9e4254669509789c21b4a84ad50f046a3942767c3c30ba216342ca8597026a0f04448880f080209941e58ecf20060fac2a69077981e334a801c71d20060ea480ece23051656ca801c11b267e3eee03a8cd29d9f10041e08891101e0db413683cb07860eac1f5854d02ae303c1d782991f763b3c7534fbba4ee58441d884ce87570eac97883ac9d9f0cac6dd41bb83761d3a754c6670da9303e60785e491235464200836d04ba0f041e59367026a4dbc7548ecf29522242767cea90786174439b81352a3210049b3836d04d60f82754c13507965464200825d07824dbc1e1847b26ce113c13586dd1d9d3a9e54d8dfb9db6445c0b290889ad7367c6cd86ad1b3123ce35986b91b69224639b86670e5110061e083c3079624841bf8d6b2a321c8439283511d4e376c448965b068e37ec0f482ab0e92100437395dc91230f041e5837f1ad61c841a895191d4e0f0c03e8ea9112225cc4df84290c6206dc17983271ce9224675483c311e60f041e5892111213be6005843109ca15ec2654ea9878235ac1a8833306720b1c1e587212a323a9c1e1807d1d5239d44df4ea9878254641e18ea71ad60f2c1bf83390e421c941a88ddb1d520ccc773c2c72b653b3e22084e919a53aa623d8ef89d4f0f047dd83c105660f04490833313e635ac1a883530e4a1c9ca8c83c307964dbc374847b099e506c220852d09c253da73ac7250e421bd43ac85310da9391e80e8ce29543484c7678f0a87570eac14a842693e735ac15783510525216e10b8d288c6349dc214410da32e41dc8aa89f31c8d00160868004895744a424b9124894b39d40b5885a893f127c55084b1094a12ac773400f9d4e18c4754800e9ddb120426f469d8d3a39b2461c8c30e2d129eaba9202893f2a8477684a7093e3c02776ceed095a47d277ec50925ee137a278cf05215a44b47d390f302ca4efa1e1c4f11dfa0f0caec92009dfb3bf427895c50ba93c5685290951cd13bf65e684f09dd33b248cf8497233534d6051857c95433ba455084a109463c12550cefd0952485a539cd471a4e151469a497f8e2a10a44bf842089e30f042784a6dae4e39b2533c6290ca526b68f390032d5d1e4e5398a670a8a29b234ed0a90946425a31ec7270b063e1c1be454f90a64782278c3cb09e248c41a280fb085113c61e584f1272a596c1a394a524ee) (ReplayFast.packedGroup 6 0x260c13e4c99850a110c0dd84d31f5910ee0058fc7005e10ec277458fa9b20a8c2654285815e007c3a68284815f007c1ba94370b1e02bc1bf844303763eb2057c58f0b2e1d2c00f858f019606ec1ba8055048e02bc64c801f019606ec1ba858f00aa091c057859720c22c141854a67888627ca123d4c71f7a01fc18540af8b1e015400f836b019604d42c880af248e01fc05f834922aa1c5a057c58f0b2e007c060805506ea06ec06583d107a61d347de830b0566042c057802f160a489c1238f1d0f7a3f5436749f399e2295c672866d0b9248ca4eed7190615163e00f8375019606ec1e9874d019a04f479489dd0b1e030439b8fbd01fa01fc185802f048a120c2c6800e8f431cec44d887719d63394a938cb8837706ec00f80cb07a21d343d049dda6e21734a2147a18cc21b7c15f91051c463c0a265c5730e350f06025924727d601fa13ed42f1ffd06ee00f83d10c62032e06581bb08ba09f400f83c106ea09748cd8f688783032c0dd845d0996007c13e925913ba0f02265c27d0376032c00f83d1089e4f2433086e926c60974265427d819606ec00f83d1019a1e84a3a87470e961c74263827c8f43032c22187a10376116c7d649dd86d604d42c88a668f43007c1e880cb0376115c22780cd07a608ac3a693c90cc21ba4265837513e650bc2ce84c72dc6047c0ad80d72ae9132e066837b20723e1a065c0cb03760dfe2e8874a81bf056c06f427d93ba1b3c7118ea9055d032e92484cb06fe132c1e084cb04fa03340dd801f07a20f4c3a680cb0ee201f411885cd2946525c3918583097e156c8539202897f56ec11386568197007c1b584cb04fa06ec1e883d30e9a03342e6813d026a528ca4b80cb0e46160c25f92031b7a394427544cb84fa06ec00f874d27921e8433093c907a203341b58375207204f48f0427d803e1d3413e8284878347141bd42858ed6168412e826b233509f6142801f06ea0dac1e081bb019a0f441e9874d027a166ca4b822b262a1c8c2c1919b23921dc403e84b5227a0aac7e4827d2b92132a142c01f0782400a065c0cb050944f625a86cf1c460aaa801c36b027a04d42c68a678e6e1ca433480ca8783007c9e483c10e9a299c12e826b1389299e00f83c10e9a1daa25ad6c906990f0600f83d106ea03340dd836b0cc240e49e483d3027a214c7c3847b1fae41d4220921709ca0f0403e95bd22a50f0626794f705650a1677396c9078106ee06081bb003e0a141ba84b5019a1d341e8825d04d6506cb30836904da0f4c937919b264e167439b8a670196400c3b894d90022491c061812525ae498a801d00302b604940c8943b0c824542533c8291dce13f426e84e314cd0f061e09411055139463678e231ca20aa26dec6c504fa0f022c7c5cf0b1e528a142d13d1b7909f6364827d050a093289ec4b50376007c1e880cd238a0dec09e8c9901fa0c2c4ee92272279471600f83d1019a1c941a88ee7018a5b24af99411055536f600f874d0ed604d409e84b507a2033407e92272b4a07fc03f89dc99331d342cb93172bb91dae3b5837a8f4350bc2d044b589a6007c9e494750e9a030425a942f0b3a16842da84430f4219d6127867494cf03548758a6693e71984a3c95e08f43007c3a684b5279250bc2d080cd0cc20f441bd872106a20d4c414815911fe49b402587a105661bcc92996e2896b007c1ba813d07a20dac25a828901f920f666981dd197112d633093c910a612d43678e23058e5b140629662896b1a5407e41bb803e0f4464c825d1b7a48740dd874d04d609b41ba824f019a0f4c8cd941b0b3a110c2da8af31952339467589f32c2e21f4663822b14ae20f423784b5238a523c0ad82f5018602ba90ec25d07a2198490e92248ceb339433a8cf09b7b007c1e88c9904da09ac12e83750e9a36f4937941a83771e6433381baa837466c2d0526f88ce00f447f86672af936f61e8826d019a51d46de4c99803e0f4464c8f2906f61c843938725105248762718cd29ca35b2472850878f1a1442794c0cd003e0f4c90e4e51aa860d3408285109933007c06683d307a23944a3a8c9881970e2c065808f2b4932665798ca9198e33ac237921d06f61c941a8835303763b9c06280d5193202d40c682f49ca3033400f83d1286e36f60608cf1198e16f46548ce50d7a1cec45094830eee1124a4d8c88897f036406395b3069a090c15443b18b0e17921b6d5eb00cd007e1d896270e4e36f400f836d264e506c00f826d06ff093c937401f86fe0ec4a0d87251e4e007c00e83510e4e36f42fc8e51061601f466984e91e5206a484384bf2b9957ce855969505550f060ff90ab07820c641544a5f86a6019c52f95e52bd702cc06181949ca30c2c07e8e51246157763c68656a8370ec4b1383b12836546400f541b9b7a0ec42fc95dd275257746de83b106fe234414c941b063200a41a981590de2231cb7155dd82760ec28b0c6870d0a4582aecc091086e007a84bc66720eb41d484b557da40603647734dbdaafa0ec409d8dbc83ff031406386fc81970e2c36380cb03fd5736393872508823c9c00f557d876255f45e655658cce13ba855c30f0699132e265852d2ac927764ee86fd21564e82abec3b11bda1752ab2c57b00fa13428f2c73b11461ed40ba4eff9dfe12bc8f28ef4aa3f1ebc15853fb801e03029dfc4e90881128625080c0a75b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2094204820b14ad15ee22b8072815f007c1e280cd005215ec67880af09121bfc52b8af319ba325c4c0897d034d02be3188cf10182334c67286bd015e16d4303d4fb24a915ee014857b0f2a181a31ecd1708f6082c5984607803e0f146788cd3003e0f140608ce50d7a299c0ee457b80521b7c9ab86308a9f181c72945018182170c2e48aa489ab120c9fd44bb871609fa23dca631a2e2c02035c20b00d500a6269801f078a33c401483d109750ad6529820115dd00a667780cd005233ac359873d114a20945bb8c9719ca053c192844300e64f3206fc189071500a615a80df07a64f24014801f019a11ec1b28de900e617f4595844f11ba3cac669447b856a037c1e993c900520df4374807281f341e406d40df856a00a406680df04ca0f449e4837d07f21c9c39083531bbe1ba49c28f6902b2016c859822b25f607e465082f11e221eac16080db01f2027c267847b12a5037e00f80df06de12ee96a8cd281bf00a425d82b50cc2140406f869b19a6543c2c0843300b611744a640df80520ad425d85cd019a198426a82ad0802037a26ac4c709821a9c468871f09aa0df2280c6610a02388c3674501aa9a1a8c352837d0e3e12e426ac74d0b4112ee15a8e7288fb19843678e230d450ffe08284b485ab1984ae58cd2856b04ec00f8371242200a400f8373056a0a7c1e28371272a0a9c3d582f109aa1eac87984bb0d4a2ddc7ae8cd30d92448a15ac01f06e20d9c1b986610052033415a8135027a4e541ff82d5089e164425b872919324f242808f8687ff007c1b8921085ab0334268949708f611f416a85f50ade153c7c3850107fd153e064920887ff1984144824d058a586216ad4f70af60ab405f82891f0d0ad6066801f06ce0dcc3308029078a04d409e83ff089e115c2cc85970b2255b434b869308d20ab47a58031049a0b14a0c82b5069a10040c682d509ab33c452b85c1198d0b56200831d20ee21043008cf10e7e226c44c87eb10aa2ddc5798cc705aa22ac2d943ff803e0dc4014921109a9085e2278f868053007c1e2802907fe01cc10b454da5ee4e3c3664217803e0f14014821707ff110c06085df13e509862fa8260842f030400f83c50052177c4f98ce5089220f20c7d2271b6e56d2014c18f003e085c152829f005217e41e9957f027607341be95c3043608846f0954c8053007c1e2818f042e0a9c152829f2afe00a4178c3d105e500a633082f107fe1c9c390835106a6553437980bd0052012c47f86d280531984acb8029003a153a1ffd57f06fa1d341ff804b248e01fc2cf80fb0b16194cb24843313a6119a1ffc66111ce1682178d57f008e4c5c1b8878d00fe030ca4f82f10b2e164432a964922461eb4a7d42f18182031c06185f52a8e0bc42da858d0c7a153435286d707fe33c22a6c0c70a9a11fa178d497233d085e1788217031e17e4b8943ff9972005467742f1803e0f1410b8bcd0b6a0ffc22180c10cea007c1e280c1042e2f340c783d30bf2260cae183ff06fa551c3908351087605644cd842b0c860bc43d08e46933719842fc95c3003a0144acb9421051a388c4638ebb2af1260e09d82168a03198414494e887ff01cc10bc217003e0f1467842f1894a295a10bc01f031e085c06087a10e7a226c43b85f505e2110c3368ce485e319841e2805b0b421c7c2c1959705120a5c14683ff07a24f246ef8e230a9e11fc36793cb00b2137c280843c842f0334330801f078a03040c7837306ce0dc42fa813d026a05644c185970b221ca453687bd1cee0fe464c93c905e20bcc925924d05860a6c082842b042e266a64ccd2919320ab2694c6610512388c34d88ff0da932663d786a494db49b434994229307007c1b383710182063c5368c990b6a190439f93951136371443b949f00ea260a64cc00f294614a438f90fa94db198424f84df0b1a49b434986cc94bf190432681f911d5260e6ab95551b3118f62fb9444842f18f401c8f86831f007c1e280cd031e085cabf898307a62f3409d80730bfa496c0e649838baa33c406085df27a608aca2b48f78926030242dd13b1421063e00f8217054a0a7c0c7900500e63edc468804b1a51063e00f83c5042e0a7c0c7874d06e217542cfc59d0e3e58f20c7c01f078a085c152829f031e0df446885d50e4e16742cf85fb0096216a0c7c04700fe063c8848fba831f045406192d5031d085e00f83c506fe085a252c4a514da394a3d0c6bf0d7a338221dc3d314be01440334217819a007c1e2822b042e1d341b885d50875085e00f83c50baa033400f822b078a4e543d08b05042e00f4060814514ae55dc21781591f0e3f823d0c5750f33127c060443b8b3a521c0a28585153605647f0437f8baa2f32142c7af0876133a13ed4e30a361c4a123c949290106ee97b8799005e5592065cb1f08de2cd2057c7a119e1007e142824708ae032c0578983048e0a140dd80cd003e0f4c7e1827d23160f048d5822b251a0dfc9828af3195233ac73a8cc7291e562213ec285019602bc12384611f8606ec00f83d107a609f4a8b85670e6e50bc47b87290e261b14aa8427d803e02bc3a6827c930709b433d872506f50dfe9b0837a848f091c1bf8c98848f007c06581bb050a0f041e980cd048e00f44c1918b02b208ac7674983850a007c06581bb048e085c1e08b05061600f41b48e30848f09b4b50824684fb) (ReplayFast.packedGroup 6 0x371c8cd92ad0f521eac3a684c30e26334ca878963118225240a983a8888b09e43ee807300860cac22286748f534ab43a6941a888b388c14c829504d6097444384450e9a0dd4a0d8467007a1ea2222d2ad294a1112443d19b26e21114956874d22661c6a222c0cd1b8e08ac8cd813507fa256444384451d4d23b6233803d11fe55923ddc587277d1ea648e956484f309e4039834f00864ff4a3887dd0cea033409e81350f760ff44a6828701f909e603987a90e9a010ca3887dd0cea0d3c066813d026a0ff41c5827912fa23c44c1802f11d9260e6e5871f09de23fc2cd93d7055d23c61438e23233613bc47f95a50b364f5c478497da8e204d409e838b0f521d341a793fd019a16042198f87050e0934162896284f301cc0219471026a04f406687dd07fa0e2c1a793fd0f521d3433a96d304f20a1c6e5871f19a6258e46095d3075207d4a0e807484f301cc0219471026a04f406687dd07fa0d3c9fe8279006125361c59075006123b685388ed0d9923c63d782b291db1ebc15548c1a3e25b842f246d98db23c9a443c03109d22562420d5a5011e0e2c6f780308fbb19d430180728ab31b8485c836390ce1d6438988c1070d01ce33a80290dc20d8c389826b04ba42e4021807310a615640a488410e3a559421884e50286537c443832701aa528c7f787e880e700a4370807306ea1d3c3ee814327be1c74473c5d70eb11f7673294de80e700a406687dd21720de43a6807286c719d401490b90dc2010c3ee837b27fa0ddc3a6813d026a56941c58e230d9a22ac1b1935701f922ae37090b9027a04d41c586cd2b4a03347eb882d09ce3e1c30e82c512b6036c38b80ff05512106370884102921c5c38e96c50285156637085670ab2221c0a1871d10ce4e743ac4887a9be0c9c06a86210fd121060a490a725f120f6b62838687fb03241fe8f2702ae5bca3d5c96325591e867eb8f86897f592425f47678e660e2c3948dcb050e214a25dd50f09751bce29c92028ceb19d419580431c1d1b6639196fa8d2f0adc34b4675819a00a433a869b8e621bbc33086a30dde1cc403490f10eb519d602184591c1d18d69a886b90d66346a22cc88708b115ee221814a8087010c2bd8371876e00a437080cd103e17d43a7930f26aa0dc40a4871f0e3a16840a186cd160a5b14b5e457b80861ce4129c253076e00a485c86e1019a0db49ca85fb26ae0dc42ea85a30b3a118438f858510a656944338759058a4f421b6c6e102921c740a186cd06c71b841c387132d8a00bc8534253876e00a485c80cd0bde01ce416861d0c36094a021c3b70052010c03985b51a5a081a15ac6b91d8e17046c342079496170465d4073819a010c3d585b5292e110c5478a9d0d72052a021c04302760f4c039836d019a3edc5e684430e72175439f86e9113622941be8877104a093c33986f2834b3edc039813b07a6113c37488dd06f9010e1db80cd0e720db42bd80290c6a543c02187310cc20c7c13f836306ce521c02d87670ba9010e39f88a5104a044402186f282231cfc4518871191e2b8c6448a431c3a324a021c73f1136543c3ba9483295a110c02d8127026a04f41c58043056a294c62587871985010e221805b024e010c39f88a5104a228c43885810db2111c088817b00ea180469c8a4d0d362dba088c73f114a2094451887111421ddc44d87c3034a2c2433a81a1040e3ebc08847758d72116231ac22b0eea18d452d436d8bea0edc014857b019a1e841e9813b1bd201cc7db8b05007a57f40c38721200a09ac1b6861308551e863d086978bea184c69683e70b0210cc2f2946f0b9a1a5c3ebd49f28263714b81469780b61464582846701aa1004149905a8af7033439c857b0b6a1a5c0a294990f572a7454786b90e7a229441287d729ad1a5e1db87390af616d42fd802929d61a5c1b885a3081a110c06085df0296539a2bdc7390f5620f45e6857b0ba920f63d580cd0e7220f40ee84e31ff2165c92a483d8e7e22944128c8d0faf333c5258b6d2c4a33223d5c0cd076e00a4ace82b70f4332343bac73f114a20946678ae91496328c5b641498dc205243ac453f9612292a198c6bd0a7d0ade3098331056e4dca379ca4f1922338466a962516e11b665b48caf2c4a291a34dcb091d891a5e39886ef08f9094e4ad838682232af456f88ed11e22c74596825306460f6c1ee81470db2044497141a5834a3e545028696834b287c5048a950646069436b80972b9629f234bcf9513f2281c91495870a8a280a0d0c20103411a4e5058e888ceb1ae4770970b0eea080455e46558a8a192a31acd0f1a122be468586b9040637e218fc2971a8100a62698028815f082c1008b30805300a47d880ae805300a4057801f078a33c4672936f19d6053c22194a5063e334a307c44303b914fe98780c0863f0dc402d40af803e0f1406680290dfe02bc132833d063e33c452b8c9719ba082c2e382c9130225f462783db07ba490c8ed88a310e214fc579891b197218ec2a3853d259914fe10585c70a7e069a18fccdd003e0f1467880cd1afa195464b40af803e0f140668029015e0f4c33a8b7719ba295c67885c7192e082c627898112fa0f7439f91db1146334c18e88710be618d431d85170a760c7c38c87d70dbe183c8cb8147165637aa33ac01f078a33c405786750b6a2f3233ac0cd192e337432ac73f114a)) (q (ReplayFast.packedGroup 6 0x5aea1bccb99012e35421bbd0f720be05947554365944a17045cb434f8cde229c38b42f1aad2081430085b1081109ae37093df0d9a1c7413542c1a78e537a014c1132811007e00f80290e6a0d3c1b2828f0cc2372a066c6ef1caa01a4b0382c105e100a60668029003d0d96066801f076e00a634d802886a71cc433080692bea49d21a8cc791552051c6c042658ba2557200fc2652c9a007a132c01f078a563c014404391d6498a00fc01f2b3a010a0c8cd8d1a95010e1a9801f06ca010c1a8826507a2529c19e90130e4a0644179436f8dc242e48c7948086a3010c00f824b07f909b630e818b2cdd010e1b2826d2606529c1a88043003e3eac7c3823519a10dae2ea95d686d346e48d8945128990d961b28043003e3eac1e8826526f60df4668858109c6316a1b2c36b06de007c021874f0be23342136c36b04da007c02180cd06ca0da2135c85104d50daea1b80cd003e010c1b28369049633421b4c44519290d9e370935486cb0adc668427387820ab20c3d4030ebd04be5c09330817f02fc03f409fa2a2030200fc01f07a604bc0668dc727c604ec9008ded1f6e09cc2fe802904ca0de401e843b030e563c00f812f1bda0dfa00fc12f013e007c4c3809f06a7010c67843218bea12fcb5b42d992ce13ba135c6e10a7e219a0f6c5330eb104f63dd8030826b1b4c36686f729bd02be72e84312771027e04f8353069e0d443908727025e07b46dd85ef2a1e0da41b5876b06e21ba4085409f83da04bca538043019a16042f784332a1e134c1358a01026a04f446e84bb0ece0e2c395809f0286489c455409f8d2e08ac04f8b7508d62bc40578cb684d7134c0f68581086617bc097837b00b609ac2339133286a160402d9487086604bc1bd826b08ce131cac780430fee03341158443049e17bca5382d92b5a50742f484d7196e2dd46718af1012e213216ccab3144e298c5428aab14220c9416c425da44e24aa0f6c12f2b1e0ff20d2c1fd217504be097813b025e0c842f980cd07a60edc12e81ed06ce0d9479581a486cf04bc1e9825d06fa0d4c0d2425d864204bc1e983b70052033412e818706f909760978321076e00a430996cb07a63ed42f9825d04d610aa0c3c6132d961c9c3908186834b0f140d2837e84a742348bf412f825e0c84a87836704a609941e888450f420b0c789412f84a60f44190805b025e521a1b8c2930e92530a057c0af1b650cee10080971e4a38947a881690b2e3d5a129c3c50676094c269837106770edc1bb8373016e03341e28043286e0cec222809e88d7289c5428a111b922a8a222c22b19da11ac2228a54813f08ac04f4445815e37e219dc37706e650dc19d437786ee134c1e283b700860334115832100b6521c2ea811f098e130c222847b99da11ae67186ad19d111162528ab31e1e385a1fec04319a10dde269833b876e00a406686970643010c1e28cd0816f4d243378771016a02dc15680c50623006c14940b1816241ec32b42f18c320fda15ac1e90eb9064637087170f721b3204fc09f16fd061e0c38fe282230b1c19380d501b21bdcae38760813f2c0467e847b1b65027636786d10cce13aa03bc19103de07c43ae4043808640ec13283d100523eac03b86ef013e0ddc04e846b2541027602183d104ca027c81d802900ee49d439886ef1f5635045838ddf0b5e5764964833b013a4d6204fc043207600a403b86ef283219843988fab07a2099404f846b1a820a6c17980ab12a659fc018409f808640ec014807724ea1cc47d582651a822c1c6ef85af086e027c14d82f0813f1bbca0c86610e62027c1b3804d1371027e3778e5512a6027c188809d8c3a557a03bc0432872010c04e826500ee4f8a04ec043088a0cf40668321008640ec13283d100ee4c0c222833b063a0ddc1a887250e420ff47d5830b2462376c7eb81110b6a2a3c54e8ef9056a0274366411188b208ac088911686433ec40214077864201da33ac61d1d85153627286f50d990c8602183d12d020ff47d582650e720c8409d85d513dd01de021903b00520f4413280770a9a1b8419e94650e2d153603b80431f560f44132813d1e260b0c7c38fd7040e010c03b83fd2e26165422c8e1880ef010c13283d106fa1c9439080cd207600a403b82618dc2219c0a18e290eb101de066804320763eac03b8261045609941e8837d00b60d4c1fe8159088a0a9c22c84a5149514fe9e88758822314fc0884077808609941e8837d0e4a40ec01480772e261b8419e85ef2d7a1b3203bc04304ca0f441be8fab0dd20304392854d088a0a9c09780772ba91116021903b07a2099417993331e210ff60218265286d0dd653487928087134c02142859eae3e047198f6b1e6238f47c94015999e030400a8cac84f33d0c06b839680e71d444e686cc8087010c33a80730dbe3d2c9e7903f003d085e522891082a713449fd4073842e09e4135825d0fba19d4039834f00861ce40668dc723361e541ba8025026a1eac2ea93552aa240a437184e3052a256c0a9828486eb0ff44a642859162049497e83a8842f09e412e87dd04d6466c03980431b8e19d410b88ed06ea1ea210bc0730086371c13c825d0fba09ac8cd8445042e0ac4142837586ea04d49414285a3361ea426387aa842f19d402180730fba09e4222826b04ba033419a834905465384443813507fa569410b8284910f) (q (ReplayFast.packedGroup 6 0x1ae439c8d630faa361c763932517621704139c147012e3cc212ecb07078216b200ad43704ba005400f8bd70e7a226c3ff8a0707fa2a5ca8d8b26840f2aa41038d81100e1704b67425d802a09743c585f525623d04093827307fa0ba42da857b0b450ba655d9709143909ce5638b9b2e1228a212ec015003e09741fe8bd284bb007c0fcc73d290630342218449184607e4a4b40158f16005211bcaa90b823602103caa9166e546c61741f98b9a03020a6c339079a40ac99982ea804708dc8c440159c1e064c01186d7029a17d413980150b6a195c3dd86510b8e14ec30c81f9040e15bc4e1889d06c9081e12e873c802b064c011814d04e617d436b801f0e82226c45087ff0eee00545c085cd0c32185c32b85c703f214ec2b7870713863d743c9401583260534a1b80230dae081c00a4273843a0894a8c84ba84bb02dc450877711361ffc36b801f0a7614b46e285790e0e07e407f879304ba0ab2103c61300ea081c3eb8dc50a31081ea8a970311c2089425d414d8046064c0ff80b50bea05342da87bb0dfa494418a8a94829b17d40c9802303fe02d436b801f0e76226c45087ff0eee29ec2e687bb0dfa494406a83151eba1e4c383853b13ae195c20d92d50c51008e00f8023029a09cc30c861703f20ba42e68ca7040d0d96495836485d305340119437003e173465385f50b8e2db473e8fa705a24682139c75f082a2e020fcc3450666546406d414d8046064c0fc831d0832107c2fa85cd25aa195c29d814d1b3d07e601185cd1c3202dc5cd8e011c0a0b446ea41c59e82308a011c01f00460d1419984132a3207143af86191f450716a1b81c4804750dc060801f03f217d401183ef082a5464139861327760ba432b85b516da1cec44d8ccb23062f4a174c64111660ab40078b05052509ce1f883ef0bea1d64329871d04e603fca0882ac84e7251436a922705d20c9a011c5f5003e1d7c3ad86130e3a1c7c03986cd005e00b401141f9a86e007c0e2d42914c5064ea1b834703260e1c9b88b9928f9064e0c98b8f032651f43738347170a4dc4a1b801f28521cec44d87ff14da281a0c9c347032607149d79057244e58820c9c34726e228245c2943728fa1bb41a385f503f254640c988310e36280c32841f98dd61d5ca8c8b67124a513a0c9c5f50dda0d1ca8c88310e3615cc32089110eba1c7c13985a1262a064c0fc4273960a09ca517c59d0f2e28bc2cd4b85a86e0d1c5c2838726e21c545ccc6df1a7d2e3e36f9720970b41f47038a090dc20f9c30985ed0ebe0d041f783f1031a00ac1638142970317d4b8b4b7f8b0210ca598c5f72a011536333854c8073160c01c4b2d9eaa4ae2595c01f28a52ca62fa94e484e33f0c1384b0990fe19ca4aac13312a9225e00f889690bb007c42e49ab818e26aa580c30f19352be600f93929393131c4e44ae3880647a255ed50f1d9900ce0268032885727c42154aa383b24c0253ec0d92b7105fe227817e941350dc53e8aa3003e02dc5558a0925392aae5638b53175609ec5144a0994124532552c5ef194a521a551ca7d068e4dc4a144a9592562e6a53ed4370e76226c3ff801f140e02dc53e8a0994123752536ca6d14fb28a4563951b16a529b68c18c2294c729b439d889b10ee298a53dc73b11361ffc00f9437140e1cec44d8877003e298e53d918314c529ee6068c392a4e0302531cbb314c62e12536c73b14d3226c3ff8a0694c7549c5c74a09a30627d2503caad1672546c6194a0580ea559c28c434b8e3e59da1a0d3070eb10cde3b283870dc20d0419b834b0e2625141f887e90c3a0db2501c619106503e6a8985f91e5e03e2500d545114e439c50080b500b6258a4fcc449018127d656d809718190feea4b83fa884b0c6c21249f39e364cea4f8c08d0122179a4a0d50f0b0225024f7c0450385274e2c090009373165c0e146118c22139c9f649afab1a195a4d3c45b0ba9266e6a785b91ab5260e2ea949692fb16f45c849738cb61b4c4d3876292cf16a4366437f8b9a0dfa49dc72312761f32033c5fd003204e403348f1a2ae23c20e4c2230bf20f3c0e449638bea3cfa29cc6270fce14e438b4953acf64cfc1d448f1844617e49af89f491db46d48e18ed7092e34ba473c1f500e9237620d874e91570fb43998972910f37140c64851a2321bbc3989275047255d2427c6e10ec5213622196be908b193488b4831843a567a2a5c54b13e1192e101864a87a30f443a04273852609ca40acc1b0b862fd23eecb291846364413d8a9a8f7714b429c864e8f73569c69547ab98065c2453d47a9909e4f623d0ccc7195211bc675479983e2036a0dfc52d037d1e4e5a78ac32a3628923b8c5ed0bc91dae016802b09de1b3c85396d3058d1d9e3b19469058e0364aba476181865812267c4df099e03023a4c2c310611ba62fd840d2a12214a34bc8eb0086232c6f9466f8dde1d8a32ad53f09750fce32088eb07e61d722e3d0e7114e195a2d8c00f27e61e6229fc52d0a561d7a269d539004112fe85195e489771bdc37a80da85cb013c172446b8e62557c3ad86a103ee49c2222c575238510ee1f7971487a71cc437783d324e90ff62c083e728dd0f4e47392788783545499183c087a3080c32a437d86fa49ea1e2c725135d0f063099703044a20521dbc53124e904be09789d686ff215c32b437d8b8e16e4524437b8bea) (ReplayFast.packedGroup 6 0xd3c57683d11b1e08142dc82f10afe36521e8d437002a004c1a9832b19222f5c858873d114621c41a78aed256204b409394870b6a0f4410282f10afe2aa21e8d4370026081c66a4353a86e005400982070e720f24349434f802650dc6724255a86e004c1038d77163e304413d8a8c840f004ca1b8255069e0d4c1e88099040e2ab454b861300d239aa103c255069e50dc009835301322a5ca1b80130e7a228441d8255069e0d4c1e88099155a4ac4093861300d2016c2c0948708863da42da82071a222a9a1e8c255069e0d4c04c9437002a004c556881f152d0d4ea1b8013002a36141a98d8107a21acc6bf80690c2635d21e8d43700264ac40968a8c86a7207c6ba434fa86e004c5eb4255802650dc57641f98e46259a0d3ca5d1a0502d62dc82f0812b291439984bb0eb2210c30b908e8027007c05a80130656025205ac01f016906862dc857e825716041f39466816b02d4009832b0296110c958812700b604ac0c1c12d149504ae9588127030502d600980b506562b2c0a584430892030439e8bd31136228c2f78581292e016c3e188711d2a16d4093940f17a902d600a801317960cac0a592b10886049c09540138342007c05a8013034e1ae46ae8c09162e09ec54141a78026007c04acbcf2562049c0a5844300b632b2009c015034202d400f80130d72018c04a81a704f6294a0d3c6b915dd025635c8cd880c71ae4b348c2915b22fb41028c3d182a16e4aca94490c020f6486b4013802a068405a801f029648dc221844b088e004c39e88991012412403192b104aa049c0958831012a060e02d8ae8812b1cf44528825114621c4450877711361ffc3e187ef218a0814a1892a70ede1db43b483dd07b61fe49758183034602543ec84f5261a41bc29286368257016c6464063802a1ce4031822b07922b4c6f8406397da2f945f38acd292e16d41e88a2c802702d400a81a1029611240609237088e112c221801f034e07e4958812707a6004c1a78063040a04ac33086ef00b611aa095cc7f0afe16e4630406398e2016c2d74013824e095494d889b114222943e18881104a20c41a78205025650c495387e10d221a3c03185230ede004c40b88352ae6565423a434f80b62b720fcc01f178a2f0c564820503f215fa0d3cbbd2562049c02d8c50816b00540d080b5069e546435786bd06a6069c9e783871ab62c5418e82051336476a0d3c6ff1ac22c6c4d889b3034e2a1a1a9ccff279e33e21a7c015034202d400f834f1e821cf4452882506a632e41c3831d067a102c5c5820515710d4e00a8c88845b228c2e1822c869f2f8c6028acf0e7a228c4528871104a303417885b9180102d61a986bd0d5e546400a81a1003e0ff4060834f0af61b7c9e7962d016a3d3c55540b585924d1c05a88070f5622945999455164515ee357857b19d61b841c38713063a0cf429d8ac1174a1e942dc8b948af7005400f873904ae0f246fe434f802a0d3c9e78c96869f348457e857b0dc20b241a787aa8af7348431c8b7c87fb1af43579519003e0ff42bd93cf070e2b5c613831d040a4594609457b8dfe007c615893715b624cc0d38a3887fb007c5f793cf17d50f4e093805b18d90d4e00f801503f71ce44d041f98b722efa0d0c3d30af607e40d086b91ade0ff46aa41a183f2007c0d085f52562049c0a584430da9068600a81f9003e1cf444d87c30296110c0d041f98af607e435e80c10d7200542fa85cd06a633bc37d953d07fa350432b83d91a1e09dc0fd881a86a71ae464283fd18d507e62bd801f0296110c22480c12bda3a54093872725620d4c0fc457ba86e1ce42bd8d63003e00542fa873d11361f0c0a5844303424ac409386d58b46016c2da86d483432f8c5678c0d1806184c03a805b02f6049c0d08a308af750dc3ba801f11661bac0608bd92562049c2bd95ec9167053c2218449018222cc221801f0b9a525c5e948b3a562049caf643d387a61af44599367018122ce35783310dc233aa44ec01f18722fe442cc6e1261d0f4e00a83d31972207c65643d387a6415c06086eb8892052a1e9c015003e05361eb94a4802b50dc00a814d153a007c5eb8a4f2e122bb20a6c01506fa0532174c01f1469053637582e91a7a05341e985ae9063016c66442e98dd6007ca1b82e90d720cdc3ee8069160e1804234885919851f7635786b91d424f045d847d784ae522483542e98fae48d412b92b10e7e0ba409394728faf007c00a87d717aa1cec4518871179e2b2c51582031f5e2f6a3ebc3370dd70054a1b86eb1b4e2ce494c9437003e30ccb848aac8dd700546be86ea8f57095c6e946eb8dd61ae435787930f562d04b848ab48f57381c558970916791e4e00f8c3d1c0e30e2375c0150b82007c3a095252906049c221805b0fb91b563d58b108aff15fc7d745c1803e2f7a2d6c3cd06724b2228cc01f18650936162824c802b005420cc3bb08270cac70743c18dee23ba1b2cf4116d9064e1dd828f263a59ec99f40b79e822dda00ac01f032650dc00a878b04e602dc35986bf01820d9412e8f3514d21cfa1b2cea10faa0d466bf8099154d02dea1b8739155230bc59b8d6518f236041a88bad025a1704a86809704ee36e46a085df016e17346e793151e6109ce3c586bd01821734740932d06ca097435c8273156a17046c54273956a35bc6c58b41190a09cc5db43658d5e)))) (q (q (ReplayFast.packedGroup 6 0x19e0538066888308744a743db9caa1b4c378843c87a70a3c39a8427263a59ec743432990a628ba140c28106510d3e370950310ce1d640fb918e836f17dcb7d84db01b5028619c83d5071640ac05082eb088206dc272894f119e109a19ac08f29210166053826700f6117409c805884c300ac1aa8287281107068bc87d081bf4afca66840c815305cc92081c101be158c7f281c101be158c318856b02e617fc13086d909c602a44a485812d0502a627185ff0db2572c87f86d10e460cd4913942d03120e2c054905b1d81098600f834e84bb1c7c3918260834704044e040df8382037c0d186bd0d5e4184a1a91050b6a2ecc9e0889c8347070406f801f05aa05cc39c866b0792068ca1a94a50182091c12e84e30b024d92123c21b0442091a12ed52301da592403f8a670ac9068e1ee825c81bf007c0e082d50e72037c35e86af267a50d406081a30792366c33082bf0dbe0f4c23e94df1c461c7c15784c1257d037e0b99523003e070425a94350c621ce40b9873707b617fc36c84e30b025a0c41480df181d12d600f81c107ba068c1ed444b92921c4a123c1bd2a5e024426e82468383112c2da84b502e607041ea857a8383007c22584b50382158406086bd0b9216f450c8f411465070616a8739003e0f2422585b5096a05cc2ff95230382030432b93f70442498c03f926d0ee50d3e1a7873c8af700e41fe924d1d1e5a2ca91809109c623e412d86690e910ff601c83d51e6e251c1fe813311f22674161877e889705cc920844a8acb422c74245438b2e0da2118c275047a4e6a0e0c4b502e6173422b840d04620704a524537a9c20aba051d2630d9a1b4c05189c289c31bcc36644b5896a49040b944b5803e07ec35c8a8f08970b54335873902e6007c0fd87dd0cc20f2435e80c10d72546422b844b0e7e12d444d87ff09c2093c00f835b17b5138622b86610bfe2174159828900f61f444e284c102662554270803089eb096c1338ead133907ee16a81fa88eb1604271921f0f5a50ec0c4838b2b961d44414446b9db61ea47c8434f869e226a215c5f32d9610aa225c5652565111e06c84dd21fe13742968e8487fb04e432343d3a56e1b3a0f6c95103d90f4629a85370ebd0d9e2a180c085e3160407c4195839223c40ca42d5a34605ca139c4e324a905ce00f8172840f3db43458f9c838b477c3459162834752642e6820683070f74060417382e61ae4031818303463fb493a84e3199d068e0c1922102e5060e0b986bd0182018c1ee81830dbe0b520c1c06302e61af406083dd25a505ce0b982f100c607140c192b082e7068c0b9806315de2ba415b873d11421ddc139853b15d62b9c38385b90dae0ff494542f180c62f4c0e2c60f0295068e1e9806282e7018c0d18173038a0d9c664873d11462294438882507a22ba41be82f087a30f44031817319190d9e59887790ace1fa4a6e950286a7093c98c41a399a60f441a980630be2138c39e889b0f8616049f687ad02f607c43f3850d0126325c57981a319b90d4e03181c519a6545c2b385f709c64a94947850d00a2029417382e10e2e45ec4ac818b1291071603181c506a60d9c1ee873d0182111c2e1897c888f0f440318173114a20944518871173a2aec1788b7886cf0f4403181c506a605cc37093571e821cf445190b110e220545f28c1b05e22b421a9c1c506ce018a0e2c063038a02dc5a941c58e7a226c43b835303890ff6300968887f70f5c9ca43db838a2e821e8c01f00c64c7c03183d10d7a0f6c060845703ba1af4060900707bb1b849ab43db87a21af435c806307b60f746d78c3d1b1616e4b2a43dd818241043ca43db80c60f4435e85f70182158422b85cd2bda08c484e94ca87a3007c1e8931f00c50f4e0a5860f19a50f46031873d113621dc1a78353a8b607721a7d4ad17a609ee12b8b6c84e7520c221928e84bb115c066420789c6160422b93ed0f5a07c48db40638cd6007c03140cd8b9a0fea031c063019a081c009824f246e1ae49da8a8f049e4ed4a8c93cf1af9081e009824f246e1ae49da8da90026093c99493b50b6a48dc35e80c106b6200c43d86730886081c1c3876500160a8c26842078b6a525c6cd40cd8026018c12792370d7a03049da85b50bea4bd41ad880310f619cc2218b2880c7081c2018015019a0ff403140cd840e100c00a86bd0d72004c127932904ba59a49308c3d0bea1bec2e68d41019a427411d827484bb004c1a7889c840f005435e86af0d72081c009824f06a6097413980c104f60f4468a93b50b72341a1e8d519279e344c7458d0484f72164629863506b635041e9953c84e709cc68c827b14c909ce3578d210d720d3c692425d86a6005435c827304ba0f421e9c7fd04ee0f6470443d1866e004c1278a8f2769097600a86bd04e6030419b86af0d720974673427386a6005435786b90026093c13983d1276a36bc2dc8d8a87a3381c6754273802a1af4139880f01810d4e00a86bd0d5e1ae41a98bed17d62f849b383fc86a7005435c8353066e2f6a1a9c0150d5e1ae43c9434faa524d9c3d186df052a52ea12ac053273e04fa103c0152a321ae4357820716062bfc9e78afc840f081c19b8aee840f2cf47038b40802b26dc009c01f002a50dc0098c07002a50dc0098b131a9a026453f4015803e50dc0098015040e0d4c648832b04aa1cf445188712162) (q (ReplayFast.packedGroup 6 0x21c9ae82ff26424c340e981d12112046c8714037877652ac1f583e90806398471180372afe0a7414c84290e9a013c7de8842809f177c7c89117231207548ca908922920bdc02f81d3115900de1dd8e610c56013c2018347052a177c88b8edb211237ec8a480e7006e074c3c1404f877652ac7118e61050e013c1dd876a809f177c1598dfb1c4254e45144021801201bc1dd8225082e597c004806f044a013cabf8f0d262e01fc025801d090657a473084170776190c326802106561dba010d19522923e441688020809f01bc00483bb0446105c2088287009e0acc2fa81bb04ce4e54194404f8012104403786490e9d002603783bd07760e04790804f0012109c211834706661d3432b865110c622fc0fa931d07523d2474685df1c46445c76d90e303aa469c844918901ce043c73d400980de0eec10e800900de08740278f7b0776038498b807f0032055c813887881c301bc10e804f07763c8480c8f7b077a0a041a3841d0bbe469c07589350bea1eec28983331c46038447589452af628ba070c5f50c9e03842ec81db21c50a061dd8f2126ee0a041d482a902ae0a0e015801904e90a061dd828703770acc13a8e9b25bd013e03783bb20320ef42fa804f084e0d1c0dd8735051e064c98e967b0f1e194c0ab8dc50ed25bba0ddc3bb084e0ccc1a384231e423dec2ef911703aa06eca6c829d0e0211f20ddc3bb234e0ccc201838103760ea4157915d02364a2487192d12311075628984850dfa46e429191d28377388c8c48301010e3b6c14a9149006e039c0ea80e111764bfc28d816b0a864042027c06f1ef60eec10e86430c9a06ec02780098e6a0a3c004931c83774c5c03f925b003220d2027c06f043a0eec79083bd009e0d1c49a841d0bbe144c8d391d103c60384075c3a9055e3b4c0ab40e19db601748e380eb1c460a548c49149010e0c047df80370f023fcc7e591b92cc21eda027c06f07763c8480c8f7b077a100c38d85df234e4654b2f82b323a2471c76d82fb01d2388c02781e30a2e01748c49539010e4b3a037c3bd077617540a2806f01c251ac2fe859e81c30eec1a38ddd0d1d01be1de81450baa0eec201838100de55fc7c781bb07d20fac45c911301c20f4c3418735051e09848ac828305920ce48c982f905010a0e1dd840307020b1c8c3828326421fd440991930546451c8e682cf06561bea1e9c5d5028a22e4a3583472b621bc4196c0ff0e3506ee1dd81450baa55fc7c783d328d61bfc1a39193084e038c92e832d00be4212037c3bd028a17541dd8ed700ba01bca3586ff068e464c074832d07d20fac1ef94ab0a7206ec5528d2f153623b48d78e8d231e00f40ab43df8baa051493b932b045212140818aa511d90cb68c984030702469421382fb24ee4cac196848523961fc43fc91b503c62044a7a852107ca46fc3cd91cf0d92461a037c3bb0e6a0a3c13083d300de461c16d832680df0f4c1f583bb051e456476b840307024d7499092e50fea1df41ef911300de403c31a92ef271a47221efc82f045203d48c988131f1d0f4e1dd828f22b21cd4130868308060e048d2931d07a61e4408d83392d8a1f7c87083df230d22ce09283e0913b116c49d86788333066485f81992a0e3f3a445c1e523d922064ce82ec90bb0314b2f484381b6157c461865286ff17d41bf48359d0e409c7e84463a03a33d47734453a98e118c22980309037196cad9404f809e507a40bc34728fa1c6cb4d852d08e644ac07f907e902b3bfc90c47e1879e22aa310c6210e66285423946219fd2555c1f687e10c411fbe22192228fc3497c0fa96f5129d1f7601c946d1a8a222a3ecc2cf23011f465f4820b146d1f06aad8a6e8f53080458e44738b0217bc32d827f16fe11cc471479584ea3a6ca2c47938e5e11942c584551c7100a639a80288eff115c2844107814a041a3bcd04f0c751dd64c985748d1f1a3c1e784290842087c1f486f0875f19846f080db075e1aaa3b9cf8327511dae1a384410ed60fa4836476f8782261c678476b868e1104b5c8f7b084e252437887170516159c32283a90e021e3ca0e81570ee21daa0dfc0c709ba06fc87f456b91de0fb42b58f7709751db67c184828ed33e0c7e147498b3a131c2d046fb9752289c1018ac48de70fac06b80d5003e1bf4379833926ee253c0f390272de61b3425384eb1f061682379c0d701aa1bf487f84eb005e199c77346f181b6252484990fe8c433fa431095568ad71874aab435586aa15aa36cc5fd0b951b5609c845d0f991a4e11289628d1f0f3c1f591408c8f0d54143823f29fa5322178c55320324d1419983eb05e2065231bc7230e4e372a1c5c11b11ce139209ec05b027204cc1c5813c8c1f1ccc43390c32869167e4ec873504c20a3c2cf860f0b3618d4a048031085e234231ac3570226136a307c0190f2e1c9ca0445af98761ab461b44479d82111c69a928e8aff49b49d1850e89cb17bc272457b94e636b4a9d8d468ad7096ca884565a876572c75b87ad221207c44e14191832237022b0c733029113962c08c0e87830fb47f48a451ef60f0406d44db851e4f6a25ac4e3251e3b04912801b0f810cd6029827482ff3784351402980524f6a053c46f1c29028619a83cd05e6029cabf8853038205fc3e684c10266028401842ef811e022c177447d82160abc07e80471fa10fce522873307e5) (ReplayFast.packedGroup 6 0x1b7c3d182bf018212e417886a485ef093c16c42f58116024428641fba07e007c0fd42f188ba090c71188d9067a130c38c42eb8dbe0afc33086a51e06130429b871885b30cac91b42cf8cb6499a0b4c16702d23a7215dc23d058e538444941298252123c2548e92855308f400f8274853b1b8485c8765070e50d4082852706da0a740a1871d2622219a14ec30911ae187441685f329be004a14cd3b914fa537a140d26d0a36598428441d984ae0762130c2570ce5076e4f1847e83b3007c5e341d58b9a10320e9c0c501860fda0d2c1f3034907463998628839b13fc3a741cb83d207ac77d41bfacfa07fc84886fc82db3f8479d81bf278a05b472b41bf9e7638dc71d41bba7fe397a0ccca591515064e32188bd0ee1050624f9045001d04be94f90f1269d04a688d849d1d21043e25784951db903f6b3e92f281d7073444581ca81cf44e47f890ba81cb59f48be40e1818a4f5206fc30d253d02c67ef8e9702c24132050caf504060804679407d9c3e066424b82f480f7121424180c71fcd01e63b9848280bb29dc558846f1525013e7ea87d2806f046c0e14033a776538c3ac4029930e17540a28e0c804714b437e402196f658545d1400d80125aa41dd800d001200a40109437068e163c1584021877600a400485f524f200340118291286e0084a6c80c503fe537c3b1402187760034010832b0012008c01485f524f20a44a1b915d04de0e041588edb29c246249ae92e50efa00cc1788a011f22147c01b88fb0eda0da201bc5f500024fe488b4033aae2172c3c7402980420cac1dd83bd06d5008e39983ed12a6555a010c009001a0ef401083c119e100861dd80210036097c07e400d8012003414c9436801b0024b5483bd0776008c195836b0bea49e400683cf24760bc2006c3bb00120ef4147802306560dac2fa92791c460f04006828b286e0a5422080290a26075426580da80533b6c02e918908060e04220919525de527c07482f72112438c0ec8aa3006e4b1c6fd4023801200a4004828700420a2c1dd84410046419438d4023850e00842fa92791c460f04147828b103500861de83bb0baa051401087dd1b4217bc2c094970f2e115447c88170af61112006c0092d520eec00480230bea0a1c014800d073a0e8c159826f10a652844e24029852a50da006c3bb0012008c2fa9279051e0dec1e08287084e0acc1378853138a238c2ce918d001a19341d3871b08c5008e1de83bb0baa0514a43802900430eec31040098776008400485cd0bea25e40198023009e1e5c09f802b02260ea41f483eb06fe105c155878b0669008e1dd8009004217344bc80330bea0f041de840305160a3c407807900f60a7414c80df088202c42d688571c46039447991950046452203cc02100120a3c14583bb0b9a25e40198f8307824e2c22b807910ae08747af83bb101e17344bc86f280f3173409740338bea3da4af6871f0b0a117413092da8053368419591cc80430024070807b0776008439988ab07da1f84130874d25b6039c1ab81130759008600480e100fa01ec1de83bb004258c414788e309b600a41c580e70bfa17ec07582a300f1008600480e100fa0ef41dd810f01ce00cc19c8347053a013c05083a90db20082050c12700da050408d92f115ee0e2c0948045257e16d46d08a9b1ad64792019d1a3006500de8ca80b92a724da47c8403380660eec00480e1077a01f408780e7075600861f5949f004100ce1dd800901c20ef403e810f01ce01ec143828b0532214c019839d07461ca401b813307c100de03e83eb01b60ef408783bb293e139405083cd05d64b243658036814306fc03c403385320a1c1dd842725e25bcc01983cf01424f7423140338776109c978807b050e214c14c828b077a01f40878f83265649dc81785e50326405c81586fd19a200cc19584c923a646548e387051b3d064e1dd96f3050e388c0c993c305b1064e1dd96f308c5043e1dd85fd0bf617bc07582a300c1039e03d80e7050e013c3a440eb91125412073c853138a131c2ce40e1801203841dd873307da555c455874d04c21f847f48d3d077a0e04073834509e624d42b581f103ea409c1d6835725b611742d0958119a20cac84491171db6438c75f8f9081cf0eec39983ed2aae34f47f4842724be3abc15940e1877a0eec2098cf080f3004c6d0406f802633c2030c01319a1013e38f8636806f15543bf402189ca334a004c3bb00121ccc1e088ef07da555c7f480c112a6064c2428021053a3f548a840218776002439983ed2aae254c14581931fd2121406087e10782109c0f588c511724542004c3bb00120fac010828f009e00dc1a2807f003200740ab940d2ddd00de0278009077600840378037051e0fac03093db11620eec2a9965f00f203fc349843311c501861dd94ab0e6a09840ab801904ea11e2027c0090776008439a8261006e52ac193828f07d60fa40278345075d013e1dd8fb8806f0084147800900de0eec11284172cbd008600483eb00de0ef41dd8381004252ac027957f006e0d1c1a282a30bbe01fc88b8f9100360064023832702ae4044b689425211100de027803707760fac1f484290e9a0184196884280c355fc2ef965f22ba0aac06381ff1c5612148e991892a72232415d404f806e0fac1dd838105620d1c49a85df0a2645741578edb222e0184a7080e72312))) (q (ReplayFast.packedGroup 6 0x44742488e9c8c1f17b493c45158ba233420ecc1d916c1016602c85d114a9016628a805914a5145628a832b2d52183c0b98a4e8c1f5aa4307813b149d183eb548a4f0a2a1abc52845158a2a5aa452745158ba2145416a801f1341145652b8385a172183a02cc0590b9a293202cc5b500b2007c39f889b0ffe0d6c51540598b6a1cfc1278059286e293a02cc89b10ee093c1c285cd0d72016422184570986592c5408e1680b3007c35c8a2b1136460c50b8059009a292a02cc8a310e222843bb85b5148e004c8378d3900b21b5c3008a4b283210aa1c2ca570e621bbca9a85150e62198437786a304ee16d439d889910120e141478a3a8a2b14542da832b0d725aa451f8aad1a822c1c13b84690e7e2264404838507b252dc86b45158b6a2a4c398862114f2145435c96a9151914563a088a111461ddc43885148c4327b454441459b9a53ca057d1a324f216d48de863508b602bca43859d0e4618842da814502aa49e409a94368c4316d48de92790c6a02bc310859c815f16d4ab18465027e00ac22d85b5028a34b40578637ab5e1d9a31ac5b50b46046402986808c431c7c95d436b8dbe0daa30fc22b1bf114de29b8094809b3b042c0805b009a1eb22edc1b10f59176622d85f51efe173402981188baf491ca6c868083c3261c0f045cb9d2616be0af8e62878311bc1e0400180021e7c4fe45adad8619ea2cfd6032021162600f83c8821b04347644137826e17dc3a785670b12007c19e8347286a49ac1eb4589a05204de2fa81368af715ec258849b23bd04dea1b874f026e52522bdcee51dc515ae2b58f9d093638d22b5c499096238ba2aaca8514d628421e9c6150bcd04de2aa87152a7e1c6c2b989490cb622a433c81372d7a0f4c0f787888aab15ac2aa81370bea172a2b5c5550cb65b24a1b8679026e17d4a528e2b028625cc2c088c08aab1e8ca34865b286e54fc15187111d62410c371865b0cf24e6404f426384c61d8a2a9d19d22e6427c89291df1c7a3bda0ecc1d918f5150e112821d0876446406d4539a62a58249b5430d861a315a24ec01f17890656ab8845f1f0a24ea07cd5f9032a1c7c07c410fa75a043c8ec849d1dbd147e21d851e80c7004c17b80628a6f15a4959452390a24f82026c04d022a06bc09f451f8cb219bca6f867a8a2f015c2e884668a2700bc00e827487533a841d4450983d222e20f0c1e106324612282d48f03fa58242f244ff918e1396309823906361d72263c4c71c05136e8ba921b0d164812265d1770d12481a263c8c922bd07c606481f1024a00c2260d0730c3d12ae25c926c894712540604493808e007c09f447d893a030223cc49b0181118e00f800d02b5046609f81190b35112e25180c0888b12bc06044418e564d3c9e8875a886f245c9da4433831216243d6422f839608ba214c25b2969108e3fe835c883b07d43f34413880e208438543cb805a00f402d84ea83f707ec507424384860f2a1f5c4fd248a3fd42ba8b05007a55bca4943e999e202a467243e585421d2a1efc5e113990f4e295903c824b1c8c392812487830e041d7c147075d01ee244807b2cc2120c28d802d02b23c521d7c489075e01ecb3084830a3600b40ac869c875f427c3df931500224494812816b1ded0eb61d68bf90d5a2fda1d6c6bb0d6a30b21d4c5af1861094600d8250866b0ea419a43ab87560eb474b84931d310eb624b849b224d0eae88f8e93095a44821d4c3a9093a125474b43a9a23e12bc749438baa7e0e2a1d1c01f073b5464006438d8bbe40421c5c01f00190dfe15d867a86db43ec353436b8cc21e8c936914a866316942d590ac817f005c05f420f871a0f220aac20f248a193a070c09101c210fc0aa84eb018e035c225415581c2055438d41a388b603020aac3470662068c09b81550a0a10fc048922b067a068c2ed8369803e3c5a19ac4ab1d390cc6070867b0d8a1c4a178c71d0e4a5bdcb7941a38cb619ec21f809125aa1d340d182f0865b27d45a9430d95be025c5ad42f18bca162469b41a3868e17842eb943701c21d3c38986c505c6024433c8431003e25b417283d71a6e04cc0e1413781c2024438d8713267a14cc36286790cf655d402b81370bda17840d18652826f04dc3b8825f0b0d038604885270cb64f84a1b82f12aea10c40708573115201d44a2818b1a6d038632d946301c1098ea70871481c34f84a1b85272aea0bc432d80910b0217bc03a82ff01c208ec46d82631cb6505a131c7930ba9038632d93e1286e149caba858105e201d417f815501c21cbc8a180750bde16042ea88db04c62a92070d3e10862149c32d94372aea1604178807505fe11fc12c8577020a03fc2f780e102aa0c3439b4329a2de169c833430d84be4e843a188da861304b427d42ff8e5208fc090891c85e3024432d82f102aa1f9c454883285e3149c9f095750cb61854a31960c82ab1fa4370853127c21c4c38a95750c3a0552175c2f9116d090e5068ae30406344a0fdcb2f04062a7c68a41a58e5607f40d28efa827707eca8c832b0d7a198415f87a30dbe4f3c09d87db0d42090c21b82eb01524172175c0c10b021b540e08031085612e409990b2827719ac0fd86df06621ce419582d50f460afc2fe871f05e204ec09c8133079202a417f88412a8208f412186a505d63d4c15742ffaa324f3c66942f183f61c7c35e87cd2c8a) (q (ReplayFast.packedGroup 6 0x295a097c5b3025e294c35d85ed018104be2d9860b01821ac452889870e5a264452b86e72ac204bc331460b8b6617b602c85ec8c1316cc7278a568bdb558c52b45b386fa295a27dc32b0e790df627d8a4906fa293c00f8a2b14aa50dc1278e8b03490df652a801f145613ec0d2837d0b6617b416a966a8bdb2924a2a88a310e2226c3e1832b1e82285c52585810bde521c09392791486503c6ee89fe8b6701642ea45b19496099600081a480530efc13280288a0b196c35a832523723ac48ce44ff8232168a27dc001149513e6b6a88f889cb1cb43a195db22a10986970826089a743ac643937f03d618a427186968923051c825412982521242249c74d12fd0b4e36f82d28903079427c406787aa019a1d7c0d7075d0f4e2f683d288db199479644378dd23e82217c4891df90f9e34f8b2a80e71c7403943c98d6a5a1a1d7c0d913510e8629689aa86f3173ca54426384c650da1a1c87b07410d060b090a8864704bc6a0431f90ce4abc1a742d38e5a4cd44cb40d38e7a226c45087eb0eee0b4c06983228637213c15d9436863322748a141ddad52450a0d7c58100b63b040ee81af0f590c5e06c84ea8613193407242b78b6208ac643864d1dd9033e81891a11e0a3e9c8f380cf225906960d2801f17aa0c1409596a919aa0c2466d817327820ada184c12b2d520c220d2c12b034a5aa466a41a5860a0df40d28cda860b0c1466d826502550c1619583050256049c18b8cc910622af4221845b2866335a18bc127003e2f540958aeb025a0164b054305803e4ac45ea420f8902598432e8678825704ac66d8305003e2f5421b820e8257083cb6a8987261604aa182cc9f149a16fc65e420f949a007c66a830919b6327c35e820f17aa17241828c8f1e821d045b7889b114a1ffc4129237049e0c5c8f789e8862f5c2457543058612336c64f801f19aa0c1435e8bd51e822dbc1dd8339246e093c572902a861333544c381a4841f0c2466d89870612336c66a81a5834a083a184cc9f195e335422486bd0295083e1078a4c825729340958cd5041f335c10785d1193e1ac465e8cd7188e327c23783ae825704ac5264305993e1af405486eb195d069666e958f2ac64e242da8c9f060a0c7c0d2430589121cb435d8cd913221b6c66e41a5932229346238c8f19ba069465e801f028e2f5482f87b104ae2bac15bcddd16dd09fe3968747270e08e6aa59337097210bc985420faac63372095ccbd165a327c2df89872daa4c2c66b846f003e2f5409587fd126104ae65e8c47028e202442a92a30b660f643008efb19b900063098069060a000207cc0f916162cd207cc6b10d6a2cda067c19f115d000600f823901f25c0c09580cf0002545430982b7148a1ccca76894309ca0f9c06d80ff0b0201d49f6805b04fe0bfc1078c42856f000400f8239019e03e4b8195150c260f2415b8b8106320c2402d8943248e3d8a15bc0f92e06033c30982b717020c26061807527da016c0f787e91fe90ade00f8001079208e407c9703025654544a182b72dba036a15bc6f70473000430994d304721d7c38f871d1fc61f1c3674207840e3ea20f6c6b5018106361bc8b20830f182c304846d0a4a484a095c6130bda149c2968342819f184c07c80cf2e0617b43e7812b000220b415b85cd110e01d2095c5811fc606c4b4040f9aa2a184c2f680f9025608840d48fe30bce1c7c27281ed09fd04ae07c801f0bda184c3e7938d0bda184c095871f0bc6002c07c8187060a007c3e78493000219341e485cd013d061e30980f9148a527c03a40f981f2534c3999515030e1bd427f418781f235e439983e704fd03e6000881f01f2061c309875f0eba1c7c7f181e52a2a12ea0c3c0f90c261d7438f85ed0bc6002c77d801f0002040c07d83c913ae027a07cc0f9030e03140c6418783d200040c3831b07ed061e0f4818701f2000411c871f1fc61f1c18480d9062e089c27c81ad1d7a184c000934f003e0f2415886130bda193c9a7801f00020f2411c871f1fc6523c2f1800b1392131c269845919d10c2630980012a2a0d0406d40f9a9ba040430985ed0eba1d7c38f830f0bc614cc07c41878002184c2f68137061204040c394dd0ebe0c3c91f8c8701f1061e85581868613000430985ed0612179c2f1871f0eba1f1c9dc43098c260c24000875f04721c7c7f187c70ec513e60d593e88683036431243098a661bdc07c818d81f60c1400f8001255503e6a8a8613138213649b98fe28003545430980f900020874492822501b61bdc3af400181f2183c30985ed2e061884000823906821d7c38f83f116ce178c0c6949f27de15bc01583270ec60f2a000c61300d217b4b8186350ade188430980c3250e15cc26b83c301fe4fbc062853b019e16d430795570a0a4af403a812b02f60634a4f87530056016c14984430002129427c8e3f01821afc61a8b3b1ad20c245d844f999d213e435a8b0d17fa2e0c1848d2689f32ed46b68b3f206613ea000c001104e13e467486b5156513e635f86b7155d0006221866f0e76226c000884709f2291a337cce90aaa2a145488ab314ea5a1c41b84f88c6b188415b861301f22d9cb8180cf0b9a1fa42bc4621879e17b43a7453f998a29540a38c4c81f3183c30995570bda036406380d70c425c0c29385570a7e14b407c92868c43035c30985ed0446139c9434491a24a) (ReplayFast.packedGroup 6 0x4d14a2f8219068e54644a4871483bf005ca4641cfaa62261c94b874b068e132438d41ab9a5a01ca002c2131fb2444488a8f4d216e001488740b184a602c2092c5890456445c09281731415064e0178669058605a20c8d3170b4105a6367949d0da5054e07482f924fe0baa0a8c1a514562b4c1018acc824b18f442d407ba3e605a403d4117a6ee1424a82410f8b46011c27f410b818a4d02080d04b02e2398a03dce6d02e2414a03bc7bd2cc2127a02fc14708de16fc03d909b262a4082011c01f1879003e1e68ddd04561d34b898c8700c2017c2e79563079a3774115874d2e26321c030805f0b9e032492a8077262e43ac9c0800f004604dc22f8f4280471d34b898ddd00c2003c02a813f0b9e0f3492a83211f06119c2b38f4700464a4c366402380461b1c396967e801f173c00740c98e9a5c4c6ee83cd0456321c030805f0b9e03240f595bb154a491449f94a281930f346ee822b0e9a5c4c643806100be054408185cf1bba0f34ab18321046a59cc3034077879a3774115874d2e26321c030803500bd01be18181df07064dd443240618ee611fa02fcddd079a43ac643822b00ee0184037805f2a2e1e9c2b384d308c25adc2cb926305c206ac07a86d312b24b2c092405f80c23bcc03b806101920f346ee90eb00de59e43d1822b026e1bfc643874d2e2619343228ebd0e22511c51781cf03ce1c8c36982df05c2004c0608ce90322017c3588d9680bf483c8ce91df213e47fc7ce914f0a3a0bec02f848c81930f346ee822b026e1d34b8986cd0da21c8c16e8a2f0c9a1c5a037c07700c20f346ee822b0dc244c40644061ace6018403b806f24ea0f346ee822b0c5643ac64382c90e9a03042ef810124c60b844658153056904061e68ddd04561d34b89864d0c8a0e5c0858a45248e1624ab5827280c301dc1e68ddd190e08ac9bc806105be3c34a4a86d30182199c3de84df04ce1fda030c06f1bba0f34115800100c103261e68ddd04560004875874d2e2651a431281f90c8628ba037c077079a3774115806f0192190c9f68cd281934954190406f80de0f346ee8077190e08ac3a697130c9a3af49bc94470ed20324080810b088611841f4810f19d20cac087873d113621dc3368cde821f198487e410b89fe02acae44101a92a51b2037c0771bba0f348758c870d061bf436882e1011e08ac037804303ca0f4c669406f80ee37741e690eb190e1a0c37e86d105be01ba03bd673022e01dc0c983e9022e064c15b84e300ee04040488ddd079a43ac643822b021640a408781e282170f34b3c8fc505e2042a15bd31701f6414403f41e3879a37740c9809103c61d34b89876905660ab41c787290d960bb428182b70181043e6ee83cd21d6321c37e81e327021d34b8987692cf208ac315824f1e1a099c47183b303ce4bc496588eb288e3f4406e85b5088603042ef874d2e26153c087873b2a6e2a640968c3e821f226c43b867113ce043a0f1cddd079a43ac643822b0e3a1cdc085835520520af416f95b2832737741e68c8704561d34b898a2f03c6190c0c980750316281215ec72106020e641cd82bd05590c0639082ab05660e9c15ed31701f627041384077822e04041e68ddd045618ac643874d2e260b2400080c103c601dc3998153244e162416f82dd055501de6ee83cd21d6321c11580770d9218943ad86430c8a43743de41e3aaea13ac7c18fd082a71c7439986cf02861efc2c495a30ea2177c8dc91a72312474484483010a42078c2d5860d10be4c4c15e40779bba1d34b898769079a08ac000809121d6321c03b83cb060e00640a981e928f623ac1fb82b70f7a45441ab8597072622ca0a9c75b0eba1b14321967f10f1045e0488ddd079a43ac643822b0e9a1c7c2c18585022e054c18383cb919a267a183c091070e22044658e830569054e2c0843d0e3e024416186c910a618943ad84610c8643740a941178b02334a085c2dd067a58da080c091079a37748758c870456198458383070d920f2c08088d305c6270403a810b13b20fa41ed410b822e5b7c2c482af02164c5c7e843cb960e0c1c36483cd1bba19840488c8707960a2408b85810b06161442983db015622021e5d6df0b120aac78682b0822f1a541478897022e0fa41e543078cc20f346ee822b0d9e1a8416f82dd0e3e1cd42c482b3262e03ec03f804b1fa10afe36f82bf05ba1c520c3c6b10181043e060810f154220540f18525060e061c4f5932e88f73cd422d942888ef03042de8d7488b3116423d44478b12378a1f1cce90d5a33b21a1c6b919d10ad630c82b52e21037e18780de8397072c23b43239d3e44bc82a42738b1247320d5c4810356321a11ac5cf0bee1d3ca4985810bb609ca097ca57014f16c42d9956300b2111c5298323025e03042a483e3149e0d0c5238a4b1c2e27b411a93ab1492029c52843e3888e294c06085490c5616cc09788b527c22944b30845f149215d4a5843438182111c529866b064604bc2d984ed068621bc52583e32b7e181a223ce4f0b650c8e2d98e4f1bba29242f680c114a615241918a5108de16cc39580330c56111c2ba8e10888f294c50b80c10b6e1524315812f247a290cae0888f149620e43f784468bdb16cc02c956286470c8c4c385b2864716cc3778991064504be2d9812f149e2cb406085ed14a21ad43048a528bdb16cc0978a4f116a))))) (q (q (q (ReplayFast.packedGroup 6 0x21400f8153035e03cc0fc81f7036a2744a1888f4835f021409b81af04ca25d49b380c1288226ea132c08501021cf435b9043018106be04284fb02e5054e01f808502a625c494d813b12e9054e18d81dc81e706d4485943111bd00fe07987eb0106021c01f890114e225c4044c265286d00fe0448e71049e00fc9408970807f022473882c90bf60214450883b10ee1ce404080a907020cac4b28355035e110c230845708a2214c4ae8ecb0b7a25d4140964b282a11bc91189770dae1a4401f853b067a44c403681530baa3ba20d7c1af12d102263ff835b12c20adc4808085108e02040448083049e004c0c994850bfa02142cd95850f990ade3f58083010e29c40f7891712e1081e1ad88fc836b255c0da8085040e0adc16a4207840e25c20dac1b512ed081e0da8207003e24b4a1b824f04d20ba44894207840e255c042952d28fa59cca1b82d706564f8470392450c461f8c4ba8ed9057906d60428957036a13ec16a820705b2271a174c083010e1fb216cc085036a1cf435f96a90181081e042895705b20b544b88207130259cc4bb81b512ae021439e86b30a3e25d2170c4fb01090b66042832b036a1cf216bc1b505ad081e0428957040e06d406082d70d6e381c4ba420792ae4f0c00f8957040e02040064207836a255c04282d5040e203c4e8924311a90b5e39e8084840f4d0c09b94370d1a4bb4b39952d28fa097c9f0865b1c0e4e442778ed9040d0b0e1d182d4856f437c4c0426592021fac0418087299d06d644d8957010a06d416a801f12e207de4c2891e83df020c04382d6836b06d44ab41bb8e7216ca0dac89b036a21dc0dd866b010200220ddc0850656197c49041b5871625c20d9c12d1e1102164b4808501e7007c48f4085856e255c04280f312f62604a1882050f8a1f2c3e4880110ea208c1ae8409024e0f6477d86012ad216d4a4340f384ca2602042c08511c9036e2e681c0810b25ec15b82c3010a260205cc00b098d021616c8081010a021c0da95d1036606ec77d934f2e361b1436490d501b6074c26c90b50172021404386e111d2113486990c90c5e2624485832513a9036e1fa808101b60e0404280870172432c46580f301ee0e4c1c88882837706cc0da82d90e5606ec0f7929f010e021486680b910ce1b149fb844d216a4324202895683df06d416c81b303761d5c043808521b21b3c04280870cc225d400590cf0d0a15420ddd5d10e561b2494f81f71bb222120d9c1b50e560b640d986c9269e4a7c0918884836706d40d9833f0106021c77d971b03de0fdc1df8f70836b0b6417081b3036a0b640428089010e434418990ff0112021404390d105b206d419382491c46431c37789750e56021404481bb21d21a2487741b585b20b84395801f010a0224043929f036a434487295af0d8e219c11e93f7089a430485e90db080a240c4918257204626320dac2d905c206ce0d981b50e9d0b8639580890106021c7ba8f4505c23bec94f81230d8e20a2170c0830112021c7ba8f450f8e0efc7c542d987aa566c4b442c392d200044c042b7856e2602103c9750106021c10382c31ec23d9436486851edd081e4ba82bd0106021c7bc86c9040d0b0e04186870d123e7c3649558857b02240418f971ecd0ade95e897a856b0aec3b141938b0a16042c1819300ce00c211ac1730bfa0ad411a82d503f21ce464b8c4116ca0df41ea8589056d0ad616a8c8b046b05cc0fc82351bba2daa11ac23503f20694a2a85b9114622944388825056a24f449c8a3b041651747d795950a7a151c954840b0c0a3f7215ac1a502e60b540fc82b5057a0b545b9869b16ed0af62fe873907aa16242d982b78a72590215ac1730e721abc0a784430b66082c3c3812700b6094e6ee8b6c846b05cc2fe80a905aa07e439c82350d5e32ac6228b6907aa162429c8252846b02a465580a903f22da40b980a9046a17f416a873907aa162429c8c4504a7350c5234235815205cc35c8cb3027632d20fcc2b5046a02a419581f9056e0ed47a081a504a602a4195814a856f0ad4054832b046a3d040fc801f034a28ac5f78a3504161d0445288251d8a30f409d8c39029e094e221825283f30ad4054832b046a07e47a0801f15b50ad60318235056a33ac0d2823502760adca2a873d02761ae46c542b7803e08d444d87ff056e1ae49a38c3c856f007c11a8f4117bd0ad69ad93f5046a2f7a139c443035d08d61398257276a08d47a082c9065602a414e909484e708d400f82c904e60cac35c80a9053a2f6a139c01f17a6007c11a8bcb046a0694174874104e6007c2f988a5104a228c43882b517b620b485c86010c3a186c319853b12b6540a15acec5041628aa139c1a505d21d044518871003e07e4164817315a2052c16c8443049e09cc0094235834a007c16a832b1e8208d4ae78740846b007c16a88ef0dae06941958f41046a2f6c45087770e0e14ec837814b08862f4c9478bce846b437c16a41f9832e05cc1958f4103f2093c009814b0886007c0d2823517a509ceac387230969094e61182358b02525c2da8741114621c4ac341f9832e078e16c8172839f073c1d1880f1c0e0d1c38d8715252e163c2b986e500fe0c4415541cf873a078ca8c81cf1c0e0d1c38d92970926491c08784c90ba9073e7038347130e1d1c0e795190e3e1c6c94b878d0926491c2d041e3879e) (ReplayFast.packedGroup 6 0x1d5449a8763084e566494440418e72021402d8001134d00160028b2d00810386759812881431694b2c405f838a2412002d43700be59cc07082cf0522122400280a10e7219ac37f82a105461d1c38e867909723b448dc86c31f11038602f8347003e59cc070943705421d1c2f581e1254a114cb6583d683c3017ca1b80af130e0d1c17040e180be59cc1a380a1286e0a843a3871d0cf2038415180af09ca34ba070c7af295d0016a1b805f000a261c1a39673026e0a843a3958f0e3e1c7433c81e903c20b3c070822b057659dc4b941e983d2595a0f0c05f2ce60a843a382a301420d1c0f084e5018107863d782b481430f94a454005800a017c1a38987015e0fe2002c05f000a0a84a1b400580be1d1c38e867b054619e42d6874b1df611a44c3827f06920d1cb3981370ba2165cab880b301c20174ad6811b02b6174cb0691510142001202fc71b00be078426480ff0bad078602f81e10e3612f438a852d074a552c10741e180be261c38a8f3303c20f1c14282e92dfe1b8409b969b2cca0382174c71b09864f82142d6732d5650da0f0c2b103c20aca02fc71b270e1d1438e86790c4659cc3f1874b2ac61c54a9f948b04de0a5c152824f2952261ca63801f0a7604dc4548b2d05d20bac093931512be045401691bd11f201d4b4d89152cca2a6c6118361100a21c417882850ef2366c59282fb00be0c3217dcd53012e2e42178c5bf0b8a15ac6a98b91012e2c72175cb2d0e8a1c74454871b2ac61c54a9f948b0e960a944c38137237a521c54d960d122a056c0b642e9965a0302170d67305bf0fe407096aa85b327c41d842d789961a1c342916c85a3377418d41cf878e073a0e2d1610389048e09181c2857b1afc4ca42b787a2121a148c2e501ee53fc34042798162129419a84af092a16bc724426581aa03641f786ed2a55098eb548290842b50dc127832b263100fe01f92ce840f58d40d241f7ab5a04ba0f7d1b127e246e2067c08b019d06d61158e8c8077085401d41af97e22fea0cbc12f025a065caa78d3a8347250c3524193973e307a0b0ce4f0139052e42a8809028e4644951412b92861f4a073d2bd19a5027652581ab19a6563c1e3809d077e052c66780150d76334c395812b1ae6340403c80e7032605844fb83d925b104ae00a809d19a60efc0a58ccf0d7604acab180150a92039c0b2814718a222541928b591bba187a073c0150a92334c39593970912039c854412b802a0274244812a82970efc04e8cd3199e005435d83c70296072caff81931bf237ac0a38c65041631420c9ccd30e561d1400a84891ae634042a4820b01ce44a20a5c3c7013a005466786bb0912334caff8e6d0326051c6b9814b1a01064e2448c6518a2052e2a4820b1e02039474e409d9e7a334a03cd56319a50056669801500f202740d18d9c813b334c00a80790182393c85c93cf19d21b840c19435070a1d941c395f1248a493c04e92270a2a131c15384d080f301e466780c1029602bc665414b8296007c5e98f41246e2db41278ddd0025052e1958859046901e606083dd199d00560d7967319a606bc0da8ccb018207bc0d586b921624ac40a58443024e1ae46469237049e25ac00a89e900f204b45744015802a064c3e640158d7200520f7d673199634f416a41b599a6068c66841af99a606ac0d180c12d52332c66886b906c906ae00f8bd2834758ac06041718a9258720b3c2cd05a244da0a9c4a9018104a675c8ef70d163c2a08cd3b517ad03ce2958798815f1b84131407980b21032029c2a506e63e0c029867900f219649c540898646059c0b88e6e80f3196415284d480a70dcc22d82a50cee094422f8597001a014c09f81df1f0659fc03c85750112068c3de869924da1b32044c45b08be15d403bc077018101e622d867708be09a4150838710a618c42778737072a0382006c00d06e617d412881df00a6214c042859a801b0dcc2ec81370bea165c22f800d113e09e2006c05306e604fc33b8f83026e1764152845f2cfe165c2218079001a4f9404480771cee492c322852b0af206ac39b81ff06561b3c67482df0d6a0e2c5da8d6d167e2acc19d8d2281130dcc2ec80c080f300341b985d9026e014c09f824f024e1964b3f8731018233c435f8bdb0f7248e2006c08506e6176415285f50cd609440ef805310a64f9409f92851f0604648de86772cfe00343f287310b12021c93c889f13f64f9c14b85c700f626b49d880c10ad611ec2aa400d80a60dcc09f85d90bea046433b967f237a0a9409b811504a2077c42993e51f0601e40068589072a1ccc1cc82a1011202bc6438aa5094d02be3228fc0811301ec4d68553018215ec24d8c9d203500368de82a50bea100c93c874f0b8e106c00684f1015e1cda043c8dd0b1102162cb93e0810704a40604081a2862b6a01fc085007e226c27d8085036a00fc44d873d13022074040840707b2020c4bb86e12582098c4ba929b12e1020e04281b5007e226c39e898108061acc34d8974810306d4042831d070e25dc19286b9120259cc4b8403f803e247c0448087049e020c01f87ff010a020439f835d0b6a049ca1b8971015205cc0c99644811300fc17040878ffe054a041c01f011203cc01f87eb010a06bc041891322b62432041c1b50106021ca1e892d04ae277a0d7c7eb03de1ffc103415386b6247a079c03f0f86)) (q (ReplayFast.packedGroup 6 0x32b2033c07919a601241688cca8093333c0d58cd101a601247a08015091201e40988b6d07aa52cc0339681046a13ec1aa889b10a621dca2d900081a7034c665404980923342098ccd10092093c0c1824f19a2034c00f8197026213ec0c688a0832f007c0698c1d19a2300c00a844929a10636aa98c1c8263334405493191839034e00f80b519a2034c687813117c9060e98c8cd081a73344b50953f2ce6007c00a9437049e097c0c186bf01a64c645a4418380f23344a1b824f18424ed42da84f882630af400a41298cb605a41bf94df062e0a62092c1690c6e0b14a6f40b58252334203cc12f00f2005204ecc67000a31aa03cc07919a22ba493481aa80f301e42e7801f013a02d40028131024a3072098c131013a02d40028cd302c21cac00a8b271b1e2a5c2e294c12a3504c607380b5013a00140928d0a816b039c64681a519a204c40c184fb114a20944518871013a2ba465d80b519a504c6098809c8307039c04c817318cd027666780e7191a007c5e981a5013a2ba20b8c5c502e10276102809d19a600542a4818319a2500431d886b0ffe0d6c127951b0319027604e8205002a15246688173045a13ea0c6d437152d060e2a485c3206905be5a481f91839039e09480e719a104c60578cd28253001c669412582c2334a04cc01f070202640b981a681330e040b98131025205bc04c8739003e063456a8c1103060494093965d1455060e0b98c110bf61a0c39c80c10502060a0c6c38102e632fc39c8381025205bc09880992562049c0c6812583aa04920c6c12902de1ce41c0813101324ac40938fc30d060304241818388de16248dc4099803e1a0c1c081730e721acc35b818307521f546c38099155105be094801302de1b8485c8363070e1c74b63416f8252004c1278381003e04c40b9816f2632301c5ed8c11183a00040d28c25034105be12786830e721acc1d48237276904c61c0817319ca0e0434d838102e6007c6168351166904a61c0817319c903c607882090c7504663568342822306bc0d24109851e1cd4330836c81eb007c195804081c74ed45ed40b999623384387809b96e233841928c90804f0cac01340699b5629141b740278082009c5e940498d7e0052022c01f00834c645e9402784f6332a00bc017132204bc00b87310dde1d6c20a84111e9613cc034843b118a150c4da8007003e009c10f8bdd008201146a84041aa0633b43df8cc520e2010463940278e621bbc7a58069076e26fa00bc0170092106cacd80170092088c20a80272a32086425d809a8093009c00b841b082a5464024821d097618fc3af4049804e005c1dd87bf078e001c0978415003e08a493b81eb0fd246ec5ee81a500923312013c01707761efc1e38007025e106c20f801f044a040ca818027182e2f6c0d28bc7181616ec2a28147214a175496a8514804f005c20f81032a0603d410f822507761efc1e38007025e33a40138ff72056093c0d28049164236246c1812d1c9501260208044804f04bc0138045034a01060208c4c808b31646af8db1163101060a38db1167e15146f34027964206340cb401b99c6095c5ee4017802e50dc00d96a91e19006eac78007025e005c1c594c7282e4f8467482b1068a4fe43df801b0caa0874094859902dd006e05c9468802f001cac78ce9002e0f3469e833905de3c841f783f1274203ec49384bb28320a4c263800b0081005e003958f19d20cdc00f84030222005c8ca801b004e0ac402280491f2209d415480e304664624a9c82b8804f093c11d8e231c4254e45a88baf1dd62ed200dd19505660aac8a480451c463e44ac19188802f0444ac78007003e0d141998417002e4524084892f03b2009c9138293003602ccb688b74804f1efc72240178222007c289829505ca3e4408c8027002e09d208cc41706660d14003958f19d20adcac780072372131c37a886109763f148e88219211216ac0c64111866e563c0038ce32b1e001c1f1407386823c02004c2d709b5001e004967300120e2c00494370012097c0039097001254fc6a28009000e01cc32d801f0e520d64b3f947e800f01cc0048007003e50dc1d1865b026a16a44f9823f02223972039c0732b8a0462039c0090232007c0e280090262001c72e8009026250dc00394df047a56bc1f78072838b3e0c1bd413180121c7433c845f0011046638e81310012001c08c943682635bfc0044129ad52175208cc135058210fc72e407380e61d7a04dc75b0ebe54ac2a68072808314d47f54009800e002427d88a10eee23bc36b804107da0cac1e7800707761e749ee8421063a1c244e54041800e0104042c4890029014e187842480830e8c16a8007164e0e8c16a8007003e11dc60e9709152d002616a8cca800f543c00f91a300a6049c00380010e72002416a8ff90026093c0204053aa1e468c0298601000e000400f800905aa2a7439f889b11461ffc43881a5025e0d7495a8ad480a7014c08c821f2a660214061893501360f64aab82d5000e000454e95210ef6312405392a3197d04660429533124e10b43af871f0cea12ea042c4e7069649f2029c007003e014c3ae83f10262004c83e8eae80a7001c38f943b0026093c000955705aa007c020ca9d0231001ea1b94610bde543c2c080010e72007c0209487292e115433b800723461d3c885813f154a014c13684e70ea2) (q (ReplayFast.packedGroup 6 0x368c1e48d76817313ec45087770656001c00580b88167007c05981552ce650dc12f80bb27c102ce0aa819307aa026c00694370cb6077413196a104be525477395db11b2031406c80b3027a129c9f0413da86e097ca9f814f09d204f41ef86431371064e04d800d0e7250141ea8155286e54fc32d81dd04c65a8412f8ee710a6035406c90010c4e10ac253418d8016338204dcddd03260634b54800700161ce454e9521104a069404d8c912bce16ca0c9c007009a0a74b548154831b5aa400a8183801605ce0008ce482e3002c9da8518800f10640034027803e009a003c00d2d52001c0aa403f89f6228c43888a10eee0cac0058305196225bc01f8ce082ab002c672414fad42531c215413b80163662098c00b18f9036e10a8bde819b0134006403f8a8a517401f407985a20c62021c5810029002e0218079002637740054079aa32002c12d826702e20bdc335807901b608d2054c4e30029010e05484fb113621dc195866d04e60052019c01909c6161c0198043014a06da034c4330029018e2f1801480170b0c03181f9001601a4a8e808519dd02de03a801480d3018c0fc80850b81018e5bb806300022db2031c01f046a0cac27d889b10ee1ffc5bb8b45246e0054127858100c6004c3368e1b06b9018ea87847507f5002e005817309f6229441280630c5607e455b8b65254e0f64034873310cd01a600580630c56060a005c0692172002a034c0690305002e05b81550656033443b86e10e6636ac2b0813b0b0243fc05e800b028619a4a2d813c816f01a40fc815509f6229441280b716ee04c45b240b7a1722462034c0b702aa545c0348b0f065603340a7918317bd053ea8b806916ed02de58781550656063405b814e831b00042b0418b8c2a00520aac0cd0cd601e411a80a9161e06340a7818b16ed0336335889b09f601e411a80a9031a17e43a7856d019a17347d28de52b7606e4a43887902aa1c8c9a986cc831b0004135825d1bca14c4aba8e9483171ffc9a3418383f22dda0a7c13b181a30e40c1814e80c706940b984fb113621dc195866d00c6007c22183d7002a12d49478723249650ea0c1c44308920304483801482e3093c0f1416fa90e00520b4d2bd26fd04a601587f2824b416c156858b15f103e607c80c0823f1cac00f898703b503c6a1f865681cf095c13040e3ad52003201fcd3920de1c3c29282fd007d034e2c481b4814f007c1284087ab560692026c01f08ae013400a4081982e04b4590405b80b60052033c1e70385003603c800d0cb655c40c5816e801b003403c80d3054617d415294d91e1a019c00f80a704d23c5a033c007258a109a006c0a701a6007c03c87390cb6060c0e2826f01020604006806727c1020639c80790102034c09481830bea007c05381c501e209a4003829904de4d240c6865b2a7e093c060926d01ce04942c08611023e021c3b1816905fe1cdc0dd80e303ca577a071c0e3094905a6a4380750c824dfc13c807d1425021e93680c129be05c406280870af209e409741258cb60492078c0f1030617d4053836881cf271402d823d02d1019e060859700ce039caed418d81a6007c06085c914560d4c06080810d7e1ee20c1c1830317020400f8079018217242a582bd1455060e094816f810215d4069824f003e03049da8bdb02221afc70b416181821edc0f7852900c104a6b7f807881cf11fc34c852f28d1038e35f80e2814f01e407380d3003e03c40b08007079e029ca6380bb88aa54fc2fe80bb026612fc0c4812882c301e439c816127c2531c23284552a7e175447c41618e72162407880792a7e039c069801f014e11542328161017623e4099816f0ec605c6a7094df1c4621720b7c65b018256bcac993b902d214cc0008189085619049bf89ef22a10586a63807881e359cc03c40e7832a01e2069d43700f102d62f88014814f4f8403c408180f259cc03c831b0102196ca1b957105bd020603c813706361404a969437049e14ec00f80a7276a28ac040864b2485029e09b81a4813b1e8c36f9185297501e600f809d00f2021411a409d80f2030435e94290e82226c11a817317be460c8348b7680f3312467280a700f21ce404e8d310b12175405a92e7197d02d600891c0813b3394042c001002901e616a800719c900fe69c8faf01e2075c01f4067abc648bc24c84b11da101260ce9416806718540c582d8802b039c00a804901a6001468780331a1a019c62880850182296c35a83c11a0100ce024827f01a5005600a825300f100560248cd302c2019c00a84890e5602d4633809d116a31a462e803308de141205ac0b501a701246698161199502d605a804919a60014ab18ccf064a22d400a80490b9e034c66686b50781034e0b88d72816b029c6694067930e0126024807919a60b44665801519a2019c35b80d300f2377400f80b502de2de45f28c512306226c27d416f802a334403386b701a601e40248cd31bba0b4400f873d113621dca93818302de300c5e0892900d320ac30b80688307019c00a8cd10d6e1cf444d88772a4e229441280d300f201246698ddd1e8224245ac8b89026336ac399831e80cf01e40248cd11bba007c00a813100cd034e024807919a60b4485c80d303064f3c6c9418381a601e40248cd11bba007c00a81318d7a04ec0c99319183d034e6688381002a019c054814f0892) (ReplayFast.packedGroup 6 0xcc0668c6f053a49940b84033801e009e9f080e309f6226c3ff824f06b6116c0608007003e06942e180e30656009439c85d504560544896400f89f6226c3ff824f0002007c005801506b6053c7574003804a001c0058003001a5aa404c8c48800700940038001003e0f5c9ca800b0006003c0b98001004d003e00180250026093c195801f0082036a001c0250026093c000801f034a02e407a80db2a321ccc2394001804a002c164800f002609a4001803300022a7401f8a4e80670094003800f002609a404c800b1891000601985cd004a003c009824f003e13ec44d87ff00720004a43812706c22f7a01cc32b004a003c009824f0089000e001833d000e003c012801304d2026419583870261000e0199057004a001c115800b001e004c1348a0b067a1bfc24480990592445c8838297054a440474e82f91e7203a40014033801e1ce4012801304d2099c01980390016003c012801304d2332a019c025001e004c019800d0656093c00f80418002010201ccb7f08ce260a019c025001e004c1348154801f03340198267003e00943b485fb00d20bd4471825b10a60134195806104d200e415082a5001e4e549d3857f0a2214342cb80c9020e194c04a8531004a01f4a5f862903ea09c203ec04d0182002c01285e100fa2bb2034c03304d2013401280cd001e007c3b4826700d227649e48eca80d30134066832b0072002c06094e709f6228441d85fb0116026a030c00f009a0094066832b006609a401c82670bf613b41648007003e1ce403093830ad2159c10893a7222e01fc171816108d63b6c7dc859702d60e32030c00f006609a4066832b004a013406085fb00160184140944d237245442cb80cb1e1a55fc2cf4061819a00cc133801f004a1da42fd82f504b6214c765400f809a0334195803304d2030400594e7239a00cc134804d01820094066800b29ce099c12d832b070217ec00f829705420a9400796af1ace4c240678d32801f0334195803304d2013406080250016539c1528f050bf6001c00f8c8700c21aa4007940a8073030400594e7004a001c39c85d5141608ac8964033809a0304005943729ce17ec0478033009a00e4049857f00d201347e040698bf6023c0348033286e03341958025009a001c005807f01f6195c505912c807300cc066832b1f4e0134abf801f0066009403485fb09fe023c01c9437009a0304003800b01e2140c505822b24aa0eac14095932762557c09d408f806601a4012808f09fa495400a408f8bf6009400f84fe80d300cc012804d018217ec00f84610f2e043c38f8727028100ce2fd9437019a13ec450883b06560134060800b0e7216d4034808b0066118405585d501361442045d6fd137a0bd442689da80670094066804d286e17ec00f87390ed21754045808f00664e5416e82e70146143406486530a6232841aa86cf03ea07c2051c0cd01370fcc0aa40338e7250dc0268033019a007c012876911c617542fd82ad24e601fcabf80c3018e15a428882ed0a1a194c2c5818303a21b2c394408f8e7201a4026808f019a00942ea800716020e8437e8a45012a0fcc65094b8811f022c39c804d0baa50dc19e80a30136023a051c04d0e7203342ea94372262159c2fd850d014a085c0aa409b8ace140c0be408f819a17ec1aa89c4811701342cb85fb011655fc843408b809a00cc00f8025027e0454089858d0b2e033439c85d500d217ec0608007055a10bc19783f314be230400a4033803e00943b480cd050e00c41458739009a17542fd8033002901a60668025003e4f24034808b0ed2238a045c0cd00d20d5c39284fb286e17ec0268f1927920a3c39a88a10eee0cac00e8461015615fc28785110d5614ec0c686d70d921c3418e888080d303342fd804d279201a423080ab0a1e1444293810880d3033400f80250ed201a436e8941002901a6066801f004a1da42c28eca804b026c00680250e3e1c7439980690166159466940698bfa1d3c012871f016604d403481ad0f5a0052034c3d50e3e026c00687350e661c74059808b00d203b480e80a280d3026c00687350e661c74059808f00d237cc27e84e081470f540598461017617f4003801f01da194c1ff84fd248e08c4156408f8e3a190405184e309ba0742045d079002901a605994a51bee159c1234025808602cc920809b001a191c059813508c202ec00f8e9b004a01a409e4025816602ec04d800d065617f4003800b011e0094045890f05ea56943d7892a827b191c4a641358e72026c09a8043200102b61ea80ad12363a3c777833d0ee904d609a80b30bfa04f41ea891b1d1e5bf41978557118e08441fe413d827a02cc04d800d0a6e02ec0aa413d817602cc04d800d09f622843bb832b000e002c285898f121e545c29d922913c104d6021801f017604d409e85130136002c05985fd2dfa093c00684fb11361ffc90f8795041a238c12081270e520d840a7c733186504f605985fd2dfa0f5474784f5042200e209ac01501361ce44e940bb832a02ce04d800d01661ccc05d9673286e54fc32d96a104be214c394813511c613a400a40bb816602146ee809b001a02cc39987390176219c0a490b90dc236aca25933907ea160487f895b200253e4281833f2c1e540a05dc0b3013600346eb800b1a6213ec450883b01821ce401385812002110c05c8d591b4a)))) (q (q (ReplayFast.packedGroup 6 0x491c03a812501b649040bd80f9034a04bc0d98bda8113347c0c38d1c80e3008c0148037009a130cab183810ec2056c6d78d8b156a16ec0684029806e008c044802901ba01c463c40dd88b6562a038c0370052022403881870986558c6424089930e02249238093878e4a5a044c005005e31f4011807108860224ad4802f030e130c049822b148200bc63185bb18aa40545704093805e3774b2281270126039c5b14093803e2f22044c02f18e901c601b802918fe00bc6404029804600a201bc03700e20224356955d2ac63202044c0712ac600dc044845b2aba31f2044c071006e1bfc01181ed0aea117caae8c7680e300dc37f80230ba207b4074857508be00a463b40378dfe008ca8c8381006e07b407491390aea117c6d1801f185a01c42c58cc1248e2a9c6d880f91b6a1cac095924100ea0492038c0e903da558c6da40378986116cab180370d5a33aa02fc089064642bc0b28f06806f558c67240238c46110c01b84c50986116c049805f004601c400f8085186501c604286ad003e30e2011c56d010a008a02fc56d0ab6116402f8035024e02146da8423070200d498a808506f236140388aac80bf0374356805e81bb00d40938381262a0de406e8d1f191629842118071828e202487c80710d12040484d40dd806a049c1c09315010a0de46c58dbf01ce2edc093835d0ffa20242fa951900e219440c58ca1156a00ec0a392a321f21014ad04093806e15b422d84c30126557422c40938ada02140498c7d010a1ab46424093810a320202fc08519d500de3118037006a1e34948872f262a173c042805f026e024c55681871561024e09b809301ba03d467580f31c250376660818718bd024e0408cc1030e361202fc037006a4a4439793150f1a173c042862300be33046408ab1010303d40a3909b08fa39a202fc03706f2462c01a92910e5e173c04292930bea07b40c3808100e2017a040c45f1b71017e4d7818703da1e34042857903fe36e402f81350d0a11f4783405f9ffa017a038c6450206019405b405f8fc64c543c68085003e18ac31189af0af2037408281ff2cca07b4a8c948b298e0a5c4af80e100be045408390ed22423e6c086819b00e100de04a803703da04dc0124037812a061c000401da316165c326812f248e56b40498095006e006400e81590e6a03b201bd18b2a3219342cb9247025e56b40498095074a00dc084800101d2162c2fa80810ace119c094843502b252f41cf96de8103491c09795ad023602040948dc502ad042609b845f17fe2bea049c64d0b2e491c8c5812f2b5a046c1d285f503da061c000813708ca117c047801f038e03cc049900a81db19342cb9247231604bcad6811b074a162c01b80ed0032055c0ac81f31e3d03b6320864d2a3200c408e87290cb200043fb80e901da02062838213038601f201bc02b08da0562016d247005a00dc76b847d074a46d201bd247005a041c09a83a51da100b601692471db600dc8e68479074a46e201bd2471db60524422402da38e00dc76d8109027647348dc802d2cc100de07780fb222e007cabf91c7231604bc0a091b911ee47340168597012a4044079815f010200dc844402d8b16165c0979011028619049d98643238e46e488b813b02be3b6c844804b017e4cfc008802d1d95050e0a68edb028605242559117237219340a7c13b238d05362fa925b248e194a0a0d3a524da4ecc063814101de3b6c0a1c143222e05262cb812f02d640420a1c6490b16018a0a0c0c7238e473408480ef1db5033e0428002815f1bd406780af1fd501862448060818312cc060413d8916030209dc497018104d624c80c08263123c060410f8a920302084c4ad0181041e25880c081eb16fc06040f388de0302078c5b7018103a635d80c0802b179400a40e38bce005206dc5e90029033e2738014819b02140e540cb810a08ba064d66d039102ee00f81ce817317ecb6640b3811a03ca052c0a501663dcc1658f7c8167059c3ec40a1814202e405990a081731a1419840a1814242842d3920c81670ca42d38687241500be301802e815f186c00a40abae32168203ac24506e100be7278639005e01d438e855880eb050c41e86e10d9a139c0a1824b217202bc04282c500ea1fa430e895b0ae2550203ac143058a00ac37086cd049601d43aa85dd017901d62f78075105a4a54a78402f8c721b8405581490e3a050c36680b3017200bc85389cd09d61c5c3f480d7298902e604282c7064e47f43f440b3810a1c4c1329145214d02ae31c90b90dc202141ee80ab068e1c4c13290ff069e491438f89e4815750d431c826b07ba007c92281cd07ae09740429000814b44dc7ac82cd227d028e2a080c08137062400a40018002338a043c001010d020600080808037000400d4099800214fa04ac00119d1024e0009032811f00046c4408b8002331203fc001192901f60008b3e80d300045ee406180021b02022c001177101060008dc2807f00046b84039800233c2019c001196d009e0008b74804b0004676401380023132007c001190500360008af0801700045a140078bde0052001cc3f000300940018013250200940018013000e0004115800b141603341958df88003009400f8001000e0532001c027000604dc0078025000e000c09b8099001600344a59042804f093c0018001004a001c00580270132) (q (ReplayFast.packedGroup 6 0xe40178001009a017c2ef85fb0502025404580f31c29017e0008059809a058a01bc0010071009600380248067010c068403181521432013c0a928d2196c369831529be19fa012d10301b5006e36280da802f03cc0f680c0801b03cc9024001801a01fc04281a5003e01a401780250002009c01b820b025d00368d1802f004a00cc04281a50a8a0004013801f001a229c2389349003637fa006c001001a00c400b80851ba2021c09740379d8a20743ff835b049e095c01b4001ace60004009c00724f10006000803300fe007c042802f034a009400980591bae025202cc0690a8a010c00380592c96018443e887f09ae21c4403806306ba180409394771a7101662a2844313f216842cd81270b6a01647ed945c802700040198013003e02140d2802f004a1514034805f012a010c00380670dae41bc43994ef1119019e04a8007008602140d2802f004a151403386cd0da2036c38e87c70eb5019e003804309ae018422185a1262a02642234061aa92592a02fc0010066004c37787310cc2506400f80430e520d6408e80990b124222009c085034a00bc01281190dde1cc43309275134a2c1c6a084d704ee004c2218043000e1684b3f83e68027004c2a284f71092203404c838880af015c23e84a31da9015e0a78eda80a704f42258ed0808b3934816847d203d01060878706807f1d643ae86d707b2104a01dd0f51d46059482c4037a86e000200ad609002900c60138097006500a6808802920125984805847d0946390c80680ff01dd00a62508131201a146c80540238cda58a4060401d803a447c894847d1d2d007600e813b09463a7200ece93088a449200cc0b1094a111425185ca801f420c0af91108017115422d930a8007008c001872d2522002c00280dc8017000c4c383a5001e002c00c85fd0046546400e87250cca1b744cc91330252141c014815b013609c2016ca2501d22882014c6dd030a019c1e2401d8006003c005801900461cb494895190d4e09144c882d3005200743944029889e11442ba401d8bfa00c447c81212cfe174418481290a0e070a00cc02300061cb4a8c8853074a57ba007c00f0046000c2619386801f000c011836b000600642c9858b07d6003c06d401980064e1c011400f8006008c3969291001e44e491683eb01a2058c3f3400f80060b4c011400b80061174011872d252211841b585748007008c00c800300161174230846500aa01446e28001074a007c074808f17b604bc0148277051e003c00e96e521f201f4316880a805354640d1905a8017002c001802308be148c01c401d8006162400e400b8006008c014843109fa1fdc23392e9001615bc02185f52a3200b446886a51122062c05b88db0d9210a2016c0430bea0a34144885711b6062c05b400b805213f4001802325d22c1c26b8001088600b400f80cf007e002c2668044805b00a421884fd0076119a014c02d000200a407484b70046000c01d800101d217d498d9133003e00da01dc4b7089e130c001856f009a1314011951911f211b414486a50076088c1e780c9139e014c059403b8b12547a016c001005203a425b80230006113c26184c52a3200ec47c966d08da096c144802c8077008c0018001005203a425b803b26363da201dc003003e17d42c88037827e045406d402d8b120aba014c019004649d4020400380520064001857d0aea118427e8023074a4c6c0688b072211000e25b845d00464c6c00c8029009a53dc06e84b70986131400080230886001c0268b071c5a034405b88db0b3a049c00f8289055a093c584880706be000a014c0230a5214b4352828f0a52035c00c80dd000204bc92380290b2e4b7401680e9001e0204047402d889e035c01492dd0b2e0154923812f004614a429686a5018e1a0ca8c828911f239dc114807900be3a34201829b00761c0c72c8fcd00c220643fd4029a48e04bc01185290a5a1a9406b9519005200b422e815b02da49dc14481c0805b006401185750512118421b40298986175200cc029005a01c404480190096015401b80c701ae157c0ae812f0baa08a40b64037804602241d2803700ae00a4a94829b0039015e04484650002015c230802d0052008c2bb809d057e4b0a04ece77003e00bc01f800b00061eac0224089811200a4011809d026e00f458288ff0f4502760178089005258343f38023074a4c6c0698001013a5352069c66b007a2c1447f80d1800e018a044c02309fa1e8a03cc12f04561624746859703ed01c681f8022805b00a4011802d20c618c201bc6a50e22416a016d5190052008c0168289006e10c43d1403780f2119c47c85670ba900b61d28259004500a60119519098a130c22e84b700520704144846d0d4a1c4415891a30b1100a6011845d096e4c6c22784c30ada1314a8c80072266381c81f8259051200c408980d3025d007600e802c804700a401b802301ba116201bc02f007200a601181a5005200dc2b1855d2b5200bc011853b0886007c03885fd1ff6049c044835d17bd0226401884b197213dc26b84c100c501c60148071006e130ca548023005e413c11583b9025d01c6014802f198d00de0148005006e00bc6724037830e00bc6754029804601c406e803700524aec39591f6805300dc01180dd00e20224014838107d6007c2ba85fb227214eca8c91f70e56558c09585b50b16) (ReplayFast.packedGroup 6 0x2a400b805d000a5364abf80ff0172023a054c0170cf61c740334023820a4e8200bc05d016a02cc054806102e6069400b820b004603cc0bd8c7d030e445c06791b8804702a40b980b5034a005c105817d016636140c38e792112445ca138ddd01a1005e05a80b3002e060c6c2401782fa05cc05a81a50166018408685b501e62ab40c38e791452008c55a8177021e3bac2fd8e0b002e093c14080e5088602b409a910c8307061c707417d816a02cc054806102e6007c5e48a2b034a007c1058c1902f703cc0a39081208e033e0948484816b03d408640b380c2017467540a981da02cc02e80ce802f005cb14964a805b00bc2ba80b5015200b2059d64100ba02ca047c575011e382a082c10501b105e65c5810f171905de08680f50aea0dd47054173813a043208fd42b0e9d03768d480ef1da100c605a8030814333ac66380a11315010602080dc811f023c0d24001823e000206fc0df0001003e007883e82e3003c1214005800a000207ec00f01f905b600796da819b003c066800082d308e40004167801e0c220b2c5170001058645a80008197000400780ca82bf003c220800081cb003c072415d801e074a0abc00f037d0086007802082ab003c0cc4153801e1f420a8c00f2ce9053e007869a829b003c200414baa1600020a4d5ff0001050e007925280cb003c0324141801e07ea09fd36d000104f600790ba826f4a440004135801e413a096c00f226904ae0078a588253003cb3e4125a69a0002090d2b900010476ad4800082374d3c0004119aac6000208bd38900010456949800082274e1c0004111801e0f5a086c74b000104263a28000820f1d0c00041018e5a000207cc72b000103d62e8800081db003c64540eb801e33da070c00f19f503760078acc81b3003c1a640d3801e089a068c00f0455033e0078a648193003c5f640c1801e2ef205dc00f1a2902ce0078c54813b173c000409b801e310204cd175225242a481b91e2812f003c6bd409582f218ea01bc00f006d005600083bf291e07f400a408f821e3522034c0d7018e0364295806881174ecc01c4087801e0f5407582f280b3001cb30843880832f7c0078a2b011608040438085045601040009389010a01642ba81111be901060498001010a06943958a2b04022fcca858041182a30d40798987093a4e5c2484041800202140d2872b021e517403587a510de0f6419287770eb61b5c02080e90e0d010602081ed011d010604280410349023e5a696731859022e0078a2b010e322c5f68bef010a0694115820301162fac04981ed011d024eb158000811f0004a8580f32249022e0078001191628ac04281a50b76080c9c4810f1cfe21b443487b3130e003c0008c8b145602140d285bb0e562ef49cb81470296414c23e817681130b4c0004087805e2f7a01ac035000101fe4c3800080f30efc00040678e8e0002031c0010e560ebcb0d405dab1e0002016c0af00cd00a69a58c4e80470004a98827d2371003e00083c7001d002e00580008027000c8d684a4801f0004a548013001e468c73b85d12afe008a007c0012952004c2c9927900c2000400994a9001e491c00185930b2e468c2e88379080600b48d6857522725424231802929b63b6c88b90892c06389a016c001130e01fa011c001002652a42e8953100c5003e000805d001e261c011952d1449008e00091a3295217441e1837901762d7c5cb8ba7169e36c4561400f80020174a5485d100262644b30859723460f0c1bc86ff0746008c95d845f0e5601e451491b30052015c92d8011001d008e00086ff0026110ca5485d106f216d40438a231442286c50f802d01e6043c0114087800252a48d185d107860de404380e901120692043cba316962d7455f8db11725017600083bd00022644a5480130b2e468c2e883c306f2017405d80872576117c39580290116023c0d281af065a3e32047c12d1666043c8e381ed1679022e61e812d1681021e02e8001017652a42e883c31322004c2cb844323460de4ac78029010e022c09681a5075a0222045c0012b1e03e45998089821e471a043c08701f22cdc3eb8ad8810f04b461e405daa5a0004009805d08be52a42e883c31456264422180010102563c3eb8aac810302045548187155d020607487c080e300ac141830a80bb0004a5491a306f2017493b81690002004ca54925b23460de4acc899100e24e8203fc0011322024a02ec001295217448d18013132259842cb837900fe54b402e407fa57a000202ec3751426017480f8f99033e447a03cc07d00f20dd203ec0a306ce2e9a03ccb57168e2e2c5c38db11571013e027800080d3251401940138002468ca5485d107860ef41e389912576563c38f871d002601a403c84272a0a19e42d092c504aa09444ee4079800252a42e8834500f25c6402d407980b6000403c840f242252a203cc00100d2004c95d871d0e3e26441e383bd234652a42e883c31f66168433c825104aa0c2a034c001078e468c1bc80690002563c99580719c8202da034c0012952468c1bc959925761c7c4c883c7077a17449d08117032100ee01d837680cf56dc2ba403b8076054c0988ea480c75984031805f80ae017c8dc40639db63b44001805680c354c4000405f888a46ca01bc1a90455009e0008b2d000a15d2000c0012ce600dc000845f004d00e693680328003))) (q (ReplayFast.packedGroup 6 0x1fc017808500c615f2008c005003e01fc07c80c703b6004400a91f88023001407c80110b2e0422008c00501f2007c03f80c703b602140038a2b272e000c02e801b01a1000e00c80030949001e008800502c6001a000c0570001001e008800500fe00bc042801f01f2052c08c85b5000e004c2fe80170aea006c8fc923f00da0334044957f00fa02fc0478061001e049c2c6813302725c641f0815d06b209241ae8233100a1ed4012808100ce01bc0ba4025805e02142ba91f5125600aa007c5fd000a01fc07c85a10246003a00dc005005e021400b85750bfa01fc08c81490296007c07c81451b9a04740b2846700ea416c025805101be021c0a180d900320574040837501323c0200bc005023201fc017808501f2005c920811d0b2e11840108af900ea054415680df009e036407b80308027001403f8119029200440a5802f010a006c00b859700420094009812e804b034400c812e804355fc9238030802f00140a5801523f255fc00b401b800a0464008814b00fe00bc042801f01f215d401085970b1a16540ef8f8304a247e46ed80ab008e031490a801b02bd0086002807f0022007c07c804300b601d46e6803d08ce2c14012905b06b2037c39486c502bd001e0028443002200540a591f900fe007c07c80070086016c0558047018a030c0af813d00421e1400d81808043001c221800501f20464008814b002a47e402180ab018a016c093957f002e01f4044806d0b6a48fc05e8029004224ac09880a4804302140178ba3004228840158094805327e45b48257125612847ad40178bf6047a00ac005010a00b2008c093000900260ca8026800b01fc00b862b0022017400a8ce5000a5aa409487bf02ae039424280490011005652b801100ba005c3158015197201343d08ceb030e1efc09484850052427a00ac01100ba33ac00b862b09da005409487bf14ae4e6401980f523f6165c92d8187014601cc0224033802e00443158036802b13b400b862b0022017409480650f42028c4fc80fd090a47aa008c0170c56004407a800700663c8c021816f0b36113c01a8bcd002a3e1a01ac01101ea001c021859b08865aa4672811719d605bc0938bdf012e2ddc1ae880310f619b4b2580031de633ba019c01101ea001cb54804302de02dc019859b024e236c2218015179a025c91f8b76802b029c0b74011802200543c6924700b5005600880350072165c2c98003025e005425240398072004401a808d00aa005c315803b02690156046801f015a020a01dc01f00d202dc019805b036227ccb384039802200d4046801f002e18ac20e8f2322125a5c92b852b000e010c00281db098202a44f985a10156020c5ef8a5719ca080c57981332482268c5bb82570075004600b862b002244240038043007203bc0554039806a023400880170c5601540fe910923f2165c01c812e80ab007c8cc93b08073010c00385a1011603bc00c40118086001c01a803914ae00448fc8597002a006600c805f0161004601a80110072023404793b6802300d4046801f002246642414011806a005c02c85a1002200743d08a5700aa3bc40b5901e80ab18bc02f816b1de9004604680170022022402a80ee80b3023400b93150b2e133c04480ab00ab023c06280c70e36501c004ccc719d61e8452b80092142051c0878c84806b005c315800702121c7c080859d00b24c5401a80770112023cb8c80c5018e442438d86fd014100d6084810100b2001c38f859b002e000c66387a101e2482a00bccdd002e01c403d80350f1a4c5404e81090e3e528c001805480f7337400b8071013a042401a871f262a3a5400184c500ab01ec52b401799ba02742fa801719ba027408480350e3e0154a514017802e027c2cd40ad8a52076a054c52b0fce3f4c260409f8e3e0422038c5f5013a195a032c0f50242001cb33401782de113c02e8017090e188c9de813f0251005e2c8845d00e201f404780cd01f6019400b409799ca039c5ef4017800e02dc06d81eb0a624df44a880d3022a049446c87210499005600a80168123477400b408f853e005a046c107002d0226153801680fb0a9400b4079852e005a038c055009a113cb54956d020604b403280b680ab015400f8071262e017405b812d00ed01c60d4921480bb040402e813701a1017e02f84a3088a392202fce530276409202ec05f20d20172033c067094204c48ec4067a3ae128c8ea4061a2ce45a4251916a80bb044c080805f024a190c32480610442086c02e4061811a0244071405d802e198403c801f0202378402e86a11c46466475d405f822e044c044816700be17fc3a781bd0061017e00b8079029e005c08b81130112059c330812902da01e400f805f0202076c3509407053e47e42c5803d112d017e00b816902250176080866102fd00de094937d02de00dc05b40578df214d408d405381da055409587a8805701f40bc401780fe043407a802b00c2001400b801f0022056c0ac807101aa0cf49d0402b802e056c06b815900ce04040a480d50dfa00ac149871d00a64e840a682db0d9d014e00b810d01ea0042011c10f0146038200bc0b500c2005c0548269000a05cc02e808f00ae014c085802280af005c0548269000a063c24280970561014e02b8e0b00a6017c06e408f80ba005c0548269000a031406393a1090a041404f405d82e6) (q (ReplayFast.packedGroup 4 0x4e54013800701220072003c001000a0214001801f001204449ca802701f201fc05796a903b600bc0298141000e05c4087800c801359cc0004007800a00bc0018085028201fc07c801f015e0004b5481db03da05c432c9591001601e433e400380025aa4002802f010a065400382070005001e0028085034a001c000800500fe00bc6ee8195023216d4b5480f9001232d4087800f147a2d5c10583251d8a00fc8b88822801f04bc0a38caa8013001c000800500fe00bc6ee808500125aa40078c4b025e051c661400f814601fc08c85b5003e03e405781db001e04bc105806b1c2237d470b838308fa05849f0804924b63ad2007c12f00fe082ca2e88752c462d52003c07f01360014042802f00025aa40ca8007000603b40a3812e800f008c07583670175000e0008005003e01fc042800901f24e5c05796a903b64264854847d0122399a000c0050126001400f8085000e069403f802f01f24e5c5158001019a55fc00180110026054c10580ed018201040648147001e03a43c690a88027001400f807f000203340038a2b01f24e5c0178bd117762f6c5eb814701d2414a008c1a5021e2f6a001c005003e01fc00080f91b9a012c01084668003001400f807f0002001c51580f9272e0044065801323f204242cb800280030014000814a8027) (ReplayFast.packedGroup 1 0x28085034a00140008161000a021400180d100fe03e400f80af00025aa40ed80090222)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38084 : (runProg 6 (evenMask 217) (s38084,get4 s38084 0) p38084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h93 h106 h107 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s38084 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,Z7121,(R u1 Z5 1)⟩,⟨Z770,(R Z4739 u76 76),Z7823,Z770⟩,⟨(R Z1605 u93 93),(R Z5364 u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2401,(R (R u61 Z6395 61) u116 116),Z2401,Z2401⟩⟩,⟨⟨Z194,Z3784,(R Z7250 u28 28),Z194⟩,⟨(R Z942 u20 20),(R Z4854 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1814,(R Z5502 u63 63),Z1814,Z1814⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6775,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4199 u29 29) u93 93),(R Z7421 u116 116),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),Z4989,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1954,(R (R Z5617 u45 45) u107 107),Z1954,Z1954⟩,⟨Z2884,(R Z6876 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),(R (R (R Z4419 u29 29) u63 63) u93 93),Z7636,(R (R Z623 u29 29) u45 45)⟩,⟨Z1341,(R Z5249 u107 107),Z1341,Z1341⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5804 u107 107),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3353,Z6988,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3617,Z7154,(R u65 Z26 65)⟩,⟨Z799,(R Z4778 u76 76),(R Z7852 u116 116),Z799⟩,⟨(R Z1654 u128 128),(R Z5394 u45 45),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2449 u107 107),Z6714,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z287,Z3862,Z7277,Z287⟩,⟨(R u84 Z1007 84),(R Z4886 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1830,(R (R Z5526 u29 29) u93 93),Z1830,Z1830⟩,⟨(R Z2660 u116 116),Z6794,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4262,Z7470,(R u65 Z430 65)⟩,⟨Z1191,(R Z5027 u107 107),Z1191,Z1191⟩,⟨(R u7 Z1995 7),(R Z5646 u63 63),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z6900,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4494,(R Z7728 u116 116),(R (R Z675 u30 30) u46 46)⟩,⟨Z1384,(R (R Z5291 u45 45) u63 63),Z1384,Z1384⟩,⟨(R (R u106 Z2187 106) u122 122),(R (R Z5837 u45 45) u63 63),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3413,(R Z7025 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,(R Z7186 u116 116),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),(R (R Z4812 u63 63) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,(R (R Z5418 u29 29) u93 93),Z1706,Z1706⟩,⟨Z2485,Z6737,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z319 71),(R Z3982 u76 76),Z7314,(R u71 Z319 71)⟩,⟨(R u117 Z1053 117),Z4932,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1853,(R (R (R Z5554 u29 29) u93 93) u107 107),Z1853,Z1853⟩,⟨(R Z2691 u20 20),Z6825,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z493,Z4322,Z7517,Z493⟩,⟨Z1223,(R Z5055 u63 63),Z1223,Z1223⟩,⟨Z2041,Z5699,Z2041,Z2041⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6923,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z695,(R Z4610 u107 107),(R (R Z7757 u28 28) u116 116),Z695⟩,⟨(R u84 Z1431 84),(R Z5319 u45 45),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2252,(R Z5868 u63 63),Z2252,Z2252⟩,⟨Z3449,Z7052,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,Z7214,(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,(R Z4835 u76 76),Z895,Z895⟩,⟨(R u106 Z1756 106),(R Z5476 u107 107),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6756,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4062,(R Z7358 u28 28),(R u7 Z336 7)⟩,⟨Z1110,(R Z4965 u63 63),Z1110,Z1110⟩,⟨(R u117 Z1903 117),(R (R Z5574 u29 29) u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2853 117),Z6852,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z548,(R (R Z4379 u29 29) u93 93),Z7598,Z548⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5220,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2067,(R Z5737 u63 63),Z2067,Z2067⟩,⟨(R Z3263 u125 125),Z6959,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z723 7),Z4684,Z7781,(R u7 Z723 7)⟩,⟨(R (R Z1576 u29 29) u63 63),Z5340,(R (R Z1576 u29 29) u63 63),(R (R Z1576 u29 29) u63 63)⟩,⟨Z2336,(R u61 Z6183 61),Z2336,Z2336⟩,⟨Z3505,Z7078,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3572,(R Z7129 u28 28),(R u1 Z13 1)⟩,⟨Z776,(R Z4744 u76 76),Z7827,Z776⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5370,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2424 u45 45) u63 63),(R u61 (R Z6543 u28 28) 61),(R (R Z2424 u45 45) u63 63),(R (R Z2424 u45 45) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3823,(R (R Z7255 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z947 84),(R (R (R Z4868 u45 45) u76 76) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1818,(R (R Z5510 u29 29) u93 93),Z1818,Z1818⟩,⟨Z2623,Z6780,Z2623,Z2623⟩⟩,⟨⟨Z387,(R Z4224 u45 45),(R Z7444 u28 28),Z387⟩,⟨(R u71 Z1158 71),Z4995,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1971 u118 118),(R Z5625 u45 45),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6881 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z632,Z4443,(R (R Z7650 u28 28) u116 116),Z632⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5260 u45 45),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2128 121),(R Z5814 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,(R Z6994 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R Z7161 u116 116),(R u65 Z30 65)⟩,⟨(R Z806 u76 76),(R (R Z4783 u63 63) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1658 u128 128),Z5400,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2453 u107 107),Z6719,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨Z291,Z3868,(R Z7285 u116 116),Z291⟩,⟨(R u84 Z1017 84),(R Z4891 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1834,(R (R (R Z5531 u29 29) u63 63) u93 93),Z1834,Z1834⟩,⟨(R Z2664 u116 116),Z6802,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z443,(R Z4284 u45 45),(R Z7481 u116 116),Z443⟩,⟨(R Z1203 u20 20),(R (R Z5035 u45 45) u63 63),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2010 71),(R Z5673 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6906,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z679,(R Z4510 u63 63),(R Z7741 u28 28),Z679⟩,⟨Z1388,Z5296,Z1388,Z1388⟩,⟨Z2198,Z5844,Z2198,Z2198⟩,⟨Z3425,(R Z7036 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,Z7193,(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,(R (R Z5425 u29 29) u93 93),Z1724,Z1724⟩,⟨Z2493,Z6741,Z2493,Z2493⟩⟩,⟨⟨(R u71 Z324 71),(R Z3998 u76 76),Z7332,(R u71 Z324 71)⟩,⟨Z1076,Z4937,Z1076,Z1076⟩,⟨Z1862,(R (R (R Z5559 u29 29) u45 45) u93 93),Z1862,Z1862⟩,⟨(R u117 Z2761 117),Z6835,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z509,Z4346,(R (R Z7529 u28 28) u116 116),Z509⟩,⟨(R u84 Z1227 84),(R Z5200 u45 45),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2047,(R Z5706 u63 63),Z2047,Z2047⟩,⟨(R (R Z3120 u122 122) u128 128),Z6928,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z702,(R Z4630 u45 45),(R Z7762 u28 28),Z702⟩,⟨(R Z1443 u76 76),(R Z5326 u63 63),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2262,(R u61 Z5971 61),Z2262,Z2262⟩,⟨Z3456,(R Z7058 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,Z7223,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),(R (R Z4840 u76 76) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1765,(R Z5483 u45 45),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6760,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4078,Z7377,(R u7 Z340 7)⟩,⟨Z1119,(R (R (R Z4971 u29 29) u45 45) u93 93),Z1119,Z1119⟩,⟨(R u117 Z1914 117),(R (R Z5579 u29 29) u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2858,Z6859,Z2858,Z2858⟩⟩,⟨⟨Z555,(R (R (R Z4391 u29 29) u45 45) u93 93),Z7607,Z555⟩,⟨Z1319,(R (R Z5224 u29 29) u93 93),Z1319,Z1319⟩,⟨Z2071,Z5744,Z2071,Z2071⟩,⟨Z3321,Z6966,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z739 71),(R Z4690 u63 63),(R Z7796 u116 116),(R u71 Z739 71)⟩,⟨Z1584,Z5346,Z1584,Z1584⟩,⟨(R Z2346 u125 125),(R u61 Z6219 61),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3522,Z7086,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3606,(R (R Z7135 u28 28) u116 116),(R u1 Z17 1)⟩,⟨Z780,(R Z4749 u76 76),Z7831,Z780⟩,⟨Z1635,(R Z5384 u107 107),Z1635,Z1635⟩,⟨Z2429,(R u61 Z6635 61),Z2429,Z2429⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3829,Z7265,(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,(R (R Z4874 u76 76) u107 107),Z958,Z958⟩,⟨Z1822,(R (R Z5515 u29 29) u93 93),Z1822,Z1822⟩,⟨(R (R Z2637 u49 49) u59 59),Z6785,(R (R Z2637 u49 49) u59 59),(R (R Z2637 u49 49) u59 59)⟩⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4234,(R Z7448 u28 28),(R (R Z410 u25 25) u41 41)⟩,⟨(R u71 Z1167 71),(R Z5004 u45 45),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1976 u118 118),Z5632,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2914,Z6888,Z2914,Z2914⟩⟩,⟨⟨(R Z649 u93 93),Z4450,(R Z7692 u28 28),(R Z649 u93 93)⟩,⟨Z1372,(R Z5278 u107 107),Z1372,Z1372⟩,⟨(R u106 Z2171 106),(R (R Z5822 u45 45) u63 63),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3380,(R (R Z6999 u28 28) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R Z7168 u116 116),(R u65 Z34 65)⟩,⟨(R Z810 u76 76),(R Z4788 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1692 65),Z5406,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z6725,Z2472,Z2472⟩⟩,⟨⟨Z295,Z3907,(R Z7290 u116 116),Z295⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4897 u63 63) u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1838,(R (R Z5536 u29 29) u93 93),Z1838,Z1838⟩,⟨Z2669,Z6810,Z2669,Z2669⟩⟩,⟨⟨Z472,Z4308,(R Z7486 u116 116),Z472⟩,⟨Z1212,Z5040,Z1212,Z1212⟩,⟨(R u71 Z2018 71),Z5687,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3055 121),Z6913,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z684,(R Z4549 u63 63),(R (R Z7746 u28 28) u116 116),Z684⟩,⟨Z1392,Z5304,Z1392,Z1392⟩,⟨(R (R Z2213 u41 41) u59 59),Z5854,(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3433,Z7040,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,Z7199,(R u65 Z68 65)⟩,⟨Z869,(R (R (R Z4821 u29 29) u76 76) u93 93),Z869,Z869⟩,⟨(R u106 Z1743 106),(R Z5435 u45 45),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2503 u128 128),Z6745,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4022 u76 76),Z7337,(R u71 Z328 71)⟩,⟨Z1088,(R Z4944 u45 45),Z1088,Z1088⟩,⟨(R Z1868 u116 116),(R (R (R Z5564 u29 29) u45 45) u93 93),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6841 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z519,Z4362,(R Z7559 u116 116),Z519⟩,⟨(R u121 Z1270 121),Z5206,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2054,(R Z5723 u107 107),Z2054,Z2054⟩,⟨Z3254,Z6938,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z707 7),Z4651,(R (R Z7766 u28 28) u116 116),(R u7 Z707 7)⟩,⟨(R u126 Z1544 126),(R (R (R Z5331 u29 29) u93 93) u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u106 Z2282 106),(R u61 Z6043 61),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3471,Z7064,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z163,Z3762,(R Z7238 u28 28),Z163⟩,⟨Z907,(R Z4844 u76 76),Z907,Z907⟩,⟨Z1779,Z5489,Z1779,Z1779⟩,⟨(R (R Z2584 u49 49) u58 58),Z6764,(R (R Z2584 u49 49) u58 58),(R (R Z2584 u49 49) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),Z4095,(R Z7390 u116 116),(R u7 Z344 7)⟩,⟨(R Z1127 u118 118),(R (R Z4977 u29 29) u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1928,(R (R (R Z5586 u29 29) u63 63) u93 93),Z1928,Z1928⟩,⟨(R u117 Z2863 117),Z6864,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z564,(R (R Z4399 u29 29) u93 93),Z7615,Z564⟩,⟨Z1326,(R (R Z5229 u29 29) u93 93),Z1326,Z1326⟩,⟨Z2075,(R Z5752 u63 63),Z2075,Z2075⟩,⟨Z3326,(R Z6972 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z746 71),(R Z4706 u63 63),(R Z7801 u116 116),(R u71 Z746 71)⟩,⟨Z1589,Z5352,Z1589,Z1589⟩,⟨(R u126 Z2382 126),(R u61 (R Z6311 u28 28) 61),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3545,Z7096,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R Z7143 u116 116),(R u65 Z21 65)⟩,⟨Z787,(R Z4772 u76 76),(R Z7846 u116 116),Z787⟩,⟨Z1643,(R (R Z5389 u63 63) u107 107),Z1643,Z1643⟩,⟨Z2437,(R (R u61 Z6695 61) u116 116),Z2437,Z2437⟩⟩,⟨⟨Z268,Z3858,Z7273,Z268⟩,⟨(R u84 Z999 84),(R (R Z4881 u45 45) u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1826,(R (R Z5521 u29 29) u93 93),Z1826,Z1826⟩,⟨Z2656,Z6789,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z422 65),(R Z4252 u63 63),(R Z7459 u116 116),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),Z5010,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1987 7),(R Z5637 u63 63),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6892,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z653,(R Z4478 u107 107),Z7713,Z653⟩,⟨Z1376,(R Z5283 u107 107),Z1376,Z1376⟩,⟨(R u106 Z2180 106),(R (R Z5827 u45 45) u63 63),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3386,Z7017,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R Z7178 u28 28),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),(R (R Z4798 u63 63) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),(R Z5411 u63 63),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2479 u64 64),Z6732,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z3955,Z7298,(R u7 Z314 7)⟩,⟨(R Z1044 u29 29),Z4926,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1846,(R (R (R Z5541 u29 29) u63 63) u93 93),Z1846,Z1846⟩,⟨Z2677,(R Z6816 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4313 u29 29) u93 93),Z7507,(R u106 Z484 106)⟩,⟨(R u84 Z1219 84),(R Z5046 u63 63),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2023 71),Z5693,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,Z6919,Z3071,Z3071⟩⟩,⟨⟨Z690,(R Z4598 u107 107),(R (R Z7752 u28 28) u116 116),Z690⟩,⟨Z1424,(R Z5312 u63 63),Z1424,Z1424⟩,⟨Z2248,(R Z5861 u63 63),Z2248,Z2248⟩,⟨Z3441,Z7048,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z87,Z3722,Z7207,Z87⟩,⟨(R Z887 u20 20),(R (R Z4829 u76 76) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1750,Z5462,Z1750,Z1750⟩,⟨(R u121 Z2535 121),Z6750,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4038 u76 76),Z7342,(R u71 Z332 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4949,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1893 u45 45),(R (R Z5569 u29 29) u93 93),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2831,(R Z6845 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4373 u29 29) u93 93),(R Z7593 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1282 u93 93),(R Z5214 u45 45),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2059,Z5732,Z2059,Z2059⟩,⟨(R (R Z3258 u125 125) u128 128),Z6952,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4674,Z7777,(R u7 Z716 7)⟩,⟨Z1553,(R (R Z5335 u29 29) u93 93),Z1553,Z1553⟩,⟨Z2325,(R u61 Z6107 61),Z2325,Z2325⟩,⟨Z3498,(R Z7072 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3778,(R Z7246 u116 116),(R u84 Z179 84)⟩,⟨Z928,(R (R Z4850 u76 76) u107 107),Z928,Z928⟩,⟨Z1791,Z5496,Z1791,Z1791⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6770,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),Z4110,(R Z7413 u28 28),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R Z4983 u45 45),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5603,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2868,Z6868,Z2868,Z2868⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4414 u29 29) u93 93),Z7627,(R Z572 u28 28)⟩,⟨(R Z1337 u122 122),(R Z5239 u45 45),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2079,(R Z5799 u107 107),Z2079,Z2079⟩,⟨Z3337,(R Z6980 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z754,(R Z4734 u76 76),(R Z7813 u116 116),Z754⟩,⟨(R Z1601 u93 93),Z5358,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 Z2390 126),(R (R u61 Z6343 61) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3550,Z7106,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3568,Z7123,(R u1 Z6 1)⟩,⟨Z771,(R Z4740 u76 76),Z7824,Z771⟩,⟨Z1606,(R Z5365 u45 45),Z1606,Z1606⟩,⟨Z2406,(R u61 (R Z6411 u28 28) 61),Z2406,Z2406⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,(R Z7252 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,(R Z4856 u76 76),Z943,Z943⟩,⟨(R Z1815 u107 107),Z5506,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2613,Z6776,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z369 71),Z4203,Z7427,(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),(R Z4990 u63 63),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1957,(R Z5619 u107 107),Z1957,Z1957⟩,⟨Z2885,Z6878,Z2885,Z2885⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R (R Z4420 u29 29) u63 63) u93 93),Z7639,(R (R Z625 u29 29) u45 45)⟩,⟨Z1358,Z5256,Z1358,Z1358⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5805 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3355,(R Z6990 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3618,Z7155,(R u65 Z27 65)⟩,⟨Z800,(R Z4779 u76 76),Z800,Z800⟩,⟨(R Z1655 u128 128),(R (R Z5396 u45 45) u63 63),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2450 u107 107),Z6715,(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨Z288,Z3863,Z7280,Z288⟩,⟨(R u84 Z1008 84),(R Z4887 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1831,(R (R Z5527 u29 29) u93 93),Z1831,Z1831⟩,⟨(R Z2661 u116 116),Z6798,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4263,Z7471,(R u65 Z431 65)⟩,⟨Z1196,(R (R Z5028 u63 63) u107 107),Z1196,Z1196⟩,⟨(R u7 Z1996 7),Z5650,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z6901,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4502,(R Z7736 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨Z1385,Z5292,Z1385,Z1385⟩,⟨(R (R u106 Z2188 106) u122 122),Z5838,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3415,(R Z7029 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,Z7189,(R u1 Z45 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4813 u29 29) u76 76) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R (R Z5419 u29 29) u93 93),Z1712,Z1712⟩,⟨Z2487,(R Z6738 u28 28),Z2487,Z2487⟩⟩,⟨⟨(R u71 Z320 71),(R Z3986 u76 76),Z7320,(R u71 Z320 71)⟩,⟨(R u117 Z1056 117),Z4934,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1855,(R (R (R Z5556 u29 29) u93 93) u107 107),Z1855,Z1855⟩,⟨(R Z2692 u20 20),(R Z6827 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z497,Z4326,Z7518,Z497⟩,⟨Z1224,(R Z5056 u63 63),Z1224,Z1224⟩,⟨Z2042,Z5700,Z2042,Z2042⟩,⟨Z3107,Z6925,Z3107,Z3107⟩⟩,⟨⟨Z699,(R Z4614 u107 107),(R Z7759 u28 28),Z699⟩,⟨Z1433,Z5320,Z1433,Z1433⟩,⟨Z2259,(R Z5872 u63 63),Z2259,Z2259⟩,⟨Z3452,Z7054,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3755,Z7216,(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,(R Z4836 u76 76),Z899,Z899⟩,⟨Z1757,(R (R Z5480 u63 63) u107 107),Z1757,Z1757⟩,⟨(R u121 Z2547 121),Z6757,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4066 u29 29) u93 93),(R (R Z7360 u28 28) u116 116),(R u7 Z337 7)⟩,⟨Z1113,(R (R Z4966 u29 29) u93 93),Z1113,Z1113⟩,⟨(R u117 Z1905 117),(R (R Z5575 u29 29) u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2854 117),(R Z6854 u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z550,(R (R (R Z4386 u29 29) u93 93) u107 107),(R Z7603 u116 116),Z550⟩,⟨Z1315,(R Z5221 u63 63),Z1315,Z1315⟩,⟨Z2068,Z5738,Z2068,Z2068⟩,⟨Z3317,Z6960,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z725 7),Z4686,(R Z7789 u116 116),(R u7 Z725 7)⟩,⟨(R (R Z1577 u29 29) u63 63),Z5341,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R Z2342 u125 125),(R u61 (R Z6195 u28 28) 61),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3517,Z7079,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,(R Z7130 u28 28),(R u1 Z14 1)⟩,⟨Z777,(R Z4745 u76 76),(R Z7828 u116 116),Z777⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5371,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2425 u45 45) u63 63),(R u61 (R Z6551 u28 28) 61),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3824,(R Z7256 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z948 84),(R (R Z4869 u76 76) u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1819,(R (R (R Z5512 u29 29) u93 93) u107 107),Z1819,Z1819⟩,⟨Z2632,Z6782,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z389 1),Z4227,(R Z7445 u28 28),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),Z4997,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1973 u118 118),(R Z5626 u45 45),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6883 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z638,Z4446,Z7668,Z638⟩,⟨(R (R Z1367 u25 25) u59 59),Z5261,(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨(R u106 Z2164 106),(R (R Z5815 u63 63) u107 107),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3373,(R Z6995 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,Z7163,(R u65 Z31 65)⟩,⟨(R Z807 u76 76),(R (R (R Z4785 u29 29) u76 76) u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1663 1),(R Z5402 u63 63),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R Z6721 u28 28),Z2454,Z2454⟩⟩,⟨⟨Z292,Z3875,Z7287,Z292⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4892 u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1835,(R (R (R Z5533 u29 29) u93 93) u107 107),Z1835,Z1835⟩,⟨Z2665,(R Z6804 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z446,Z4294,Z7483,Z446⟩,⟨(R Z1205 u20 20),Z5036,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2012 71),(R Z5677 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3045 121),(R Z6907 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z680,(R Z4511 u63 63),(R Z7742 u28 28),Z680⟩,⟨Z1389,(R Z5297 u63 63),Z1389,Z1389⟩,⟨Z2207,(R Z5846 u63 63),Z2207,Z2207⟩,⟨Z3427,Z7037,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,Z7195,(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R (R (R (R Z4818 u29 29) u45 45) u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1731,(R (R Z5428 u29 29) u93 93),Z1731,Z1731⟩,⟨Z2495,Z6742,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z325 71),(R Z4002 u76 76),(R Z7333 u28 28),(R u71 Z325 71)⟩,⟨Z1077,(R (R Z4938 u29 29) u93 93),Z1077,Z1077⟩,⟨(R Z1865 u116 116),(R (R (R Z5560 u29 29) u45 45) u93 93),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2764 117),(R Z6837 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z514,Z4348,Z7547,Z514⟩,⟨Z1228,Z5202,Z1228,Z1228⟩,⟨Z2048,(R Z5707 u63 63),Z2048,Z2048⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6931,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z703,(R Z4640 u45 45),(R Z7763 u28 28),Z703⟩,⟨(R u126 Z1539 126),(R (R Z5327 u29 29) u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2264 u42 42),(R u61 Z6003 61),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3458,Z7059,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,Z7224,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),(R (R Z4841 u45 45) u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1767,(R Z5485 u45 45),Z1767,Z1767⟩,⟨Z2560,Z6761,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z341 7),(R Z4086 u107 107),Z7378,(R u7 Z341 7)⟩,⟨(R Z1124 u118 118),(R (R Z4972 u29 29) u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1919,(R (R (R Z5580 u29 29) u63 63) u93 93),Z1919,Z1919⟩,⟨Z2859,Z6860,Z2859,Z2859⟩⟩,⟨⟨Z557,(R (R (R Z4392 u29 29) u45 45) u93 93),(R Z7610 u116 116),Z557⟩,⟨Z1320,(R (R (R Z5226 u29 29) u93 93) u107 107),Z1320,Z1320⟩,⟨Z2072,Z5745,Z2072,Z2072⟩,⟨Z3322,Z6967,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z740 71),(R Z4691 u63 63),Z7798,(R u71 Z740 71)⟩,⟨Z1585,Z5347,Z1585,Z1585⟩,⟨(R Z2347 u125 125),(R (R u61 Z6227 61) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3528,Z7088,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,(R Z7136 u28 28),(R u1 Z18 1)⟩,⟨Z782,(R (R Z4750 u63 63) u76 76),(R Z7832 u116 116),Z782⟩,⟨Z1637,(R Z5385 u107 107),Z1637,Z1637⟩,⟨Z2430,(R u61 Z6639 61),Z2430,Z2430⟩⟩,⟨⟨Z247,Z3830,Z7267,Z247⟩,⟨Z969,(R (R (R Z4875 u63 63) u76 76) u107 107),Z969,Z969⟩,⟨Z1823,(R (R Z5518 u29 29) u93 93),Z1823,Z1823⟩,⟨Z2651,Z6786,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z415 65),Z4243,(R Z7449 u28 28),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),Z5006,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,Z5633,Z1977,Z1977⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6889,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z650 u93 93),Z4458,(R Z7693 u28 28),(R Z650 u93 93)⟩,⟨Z1373,(R Z5279 u107 107),Z1373,Z1373⟩,⟨(R u106 Z2173 106),(R Z5823 u45 45),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3382,Z7005,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R Z7170 u116 116),(R u1 Z36 1)⟩,⟨Z811,(R (R Z4790 u76 76) u107 107),Z811,Z811⟩,⟨(R u65 Z1694 65),(R Z5407 u63 63),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6727,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z296,(R (R Z3919 u29 29) u93 93),(R Z7292 u116 116),Z296⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4901 u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1839,(R (R Z5537 u29 29) u93 93),Z1839,Z1839⟩,⟨Z2671,Z6811,Z2671,Z2671⟩⟩,⟨⟨(R u106 Z473 106),(R Z4309 u63 63),(R Z7488 u116 116),(R u106 Z473 106)⟩,⟨(R u84 Z1213 84),(R Z5041 u63 63),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2019 71),Z5690,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3057 121),(R Z6915 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z686,(R Z4551 u63 63),(R Z7749 u28 28),Z686⟩,⟨Z1393,(R Z5306 u63 63),Z1393,Z1393⟩,⟨(R Z2214 u59 59),Z5855,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3434,(R Z7043 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,(R Z7200 u116 116),(R u65 Z69 65)⟩,⟨Z871,(R (R (R Z4823 u29 29) u76 76) u93 93),Z871,Z871⟩,⟨Z1744,Z5440,Z1744,Z1744⟩,⟨(R Z2504 u128 128),(R Z6746 u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4026 u76 76),Z7338,(R u71 Z329 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4945,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1869 u116 116),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u93 93),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6842 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z531,(R Z4366 u63 63),(R Z7562 u116 116),Z531⟩,⟨(R u121 Z1271 121),(R Z5207 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2055,(R (R Z5724 u63 63) u107 107),Z2055,Z2055⟩,⟨Z3255,Z6939,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z710 7),Z4654,(R (R Z7768 u28 28) u116 116),(R u7 Z710 7)⟩,⟨(R u126 Z1545 126),(R (R (R Z5332 u29 29) u45 45) u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2285,(R u61 Z6047 61),Z2285,Z2285⟩,⟨Z3472,Z7065,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3763,Z7241,(R Z164 u20 20)⟩,⟨Z910,(R Z4846 u76 76),Z910,Z910⟩,⟨Z1782,Z5492,Z1782,Z1782⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6766,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),Z4098,(R Z7393 u116 116),(R u71 Z361 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z4978 u29 29) u63 63) u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1931,Z5591,Z1931,Z1931⟩,⟨(R u117 Z2864 117),Z6865,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4402 u29 29) u93 93),(R Z7616 u116 116),(R Z569 u28 28)⟩,⟨Z1328,(R (R Z5230 u29 29) u93 93),Z1328,Z1328⟩,⟨Z2076,(R (R Z5789 u45 45) u107 107),Z2076,Z2076⟩,⟨Z3327,Z6975,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z748 71),Z4722,Z7808,(R u71 Z748 71)⟩,⟨Z1597,(R Z5354 u107 107),Z1597,Z1597⟩,⟨(R u126 Z2384 126),(R u61 Z6323 61),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3546,(R Z7097 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z7145,(R u65 Z22 65)⟩,⟨Z788,(R (R Z4775 u76 76) u107 107),(R Z7848 u116 116),Z788⟩,⟨Z1644,(R Z5390 u45 45),Z1644,Z1644⟩,⟨Z2441,(R (R u61 Z6703 61) u116 116),Z2441,Z2441⟩⟩,⟨⟨Z269,Z3859,Z7274,Z269⟩,⟨(R u84 Z1001 84),(R (R (R Z4882 u45 45) u63 63) u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1827,(R (R (R Z5523 u29 29) u93 93) u107 107),Z1827,Z1827⟩,⟨Z2657,Z6790,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z424 65),Z4254,Z7461,(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R Z5011 u63 63),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1990 7),Z5638,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6894,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z654,(R Z4482 u45 45),Z7714,Z654⟩,⟨Z1377,(R (R Z5284 u63 63) u107 107),Z1377,Z1377⟩,⟨(R (R u106 Z2183 106) u122 122),(R (R Z5831 u45 45) u63 63),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3388,Z7018,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,Z7179,(R u1 Z40 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4799 u29 29) u76 76) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z5415,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6733,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z3967,Z7300,(R u7 Z315 7)⟩,⟨(R Z1046 u53 53),(R Z4929 u45 45),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1848,(R (R (R (R Z5551 u29 29) u45 45) u93 93) u107 107),Z1848,Z1848⟩,⟨Z2678,Z6817,Z2678,Z2678⟩⟩,⟨⟨(R u106 Z485 106),(R (R Z4314 u29 29) u93 93),Z7508,(R u106 Z485 106)⟩,⟨(R u84 Z1220 84),Z5048,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2030,Z5695,Z2030,Z2030⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),Z6920,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z691,(R Z4599 u107 107),(R Z7753 u28 28),Z691⟩,⟨(R u84 Z1425 84),(R (R Z5313 u29 29) u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2249,(R Z5862 u63 63),Z2249,Z2249⟩,⟨Z3443,Z7049,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3727,Z7208,Z88⟩,⟨(R u84 Z891 84),(R (R Z4830 u45 45) u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u106 Z1752 106),(R Z5463 u63 63),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6753,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4042 u76 76),Z7347,(R u71 Z333 71)⟩,⟨Z1103,(R Z4951 u63 63),Z1103,Z1103⟩,⟨Z1899,(R (R Z5570 u29 29) u93 93),Z1899,Z1899⟩,⟨Z2832,(R (R Z6846 u28 28) u116 116),Z2832,Z2832⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4374 u29 29) u93 93),(R Z7594 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5215,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2061,Z5733,Z2061,Z2061⟩,⟨(R (R Z3259 u125 125) u128 128),Z6954,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4676,Z7778,(R u7 Z719 7)⟩,⟨Z1558,(R (R Z5337 u29 29) u93 93),Z1558,Z1558⟩,⟨Z2330,(R u61 Z6143 61),Z2330,Z2330⟩,⟨Z3500,Z7073,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3780,Z7247,(R u84 Z183 84)⟩,⟨Z935,(R (R Z4851 u45 45) u76 76),Z935,Z935⟩,⟨Z1794,Z5497,Z1794,Z1794⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6772,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z4114,Z7416,(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),Z4985,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5605,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2869,Z6870,Z2869,Z2869⟩⟩,⟨⟨Z599,(R (R Z4415 u29 29) u93 93),(R Z7628 u116 116),Z599⟩,⟨(R Z1338 u122 122),Z5241,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2080,(R Z5800 u107 107),Z2080,Z2080⟩,⟨Z3339,(R Z6982 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z758,(R Z4735 u76 76),(R Z7815 u116 116),Z758⟩,⟨(R Z1602 u93 93),Z5360,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u126 (R u106 Z2391 106) 126),(R u61 Z6347 61),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3551,(R Z7108 u28 28),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3569,(R Z7126 u116 116),(R u1 Z7 1)⟩,⟨Z774,(R (R Z4742 u76 76) u107 107),(R Z7825 u116 116),Z774⟩,⟨Z1614,Z5366,Z1614,Z1614⟩,⟨Z2408,(R (R u61 Z6527 61) u116 116),Z2408,Z2408⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3799,(R Z7253 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z944 84),(R Z4857 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1816 u107 107),(R Z5507 u63 63),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2619,(R Z6777 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z370 71),Z4206,Z7440,(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),(R Z4993 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1961,(R Z5620 u107 107),Z1961,Z1961⟩,⟨Z2888,(R Z6879 u116 116),Z2888,Z2888⟩⟩,⟨⟨Z626,Z4422,(R Z7641 u116 116),Z626⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5257 u63 63),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5806 u63 63) u107 107),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3357,Z6991,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,(R Z7156 u116 116),(R u65 Z28 65)⟩,⟨Z804,(R Z4781 u76 76),Z804,Z804⟩,⟨(R Z1656 u128 128),Z5397,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2451,Z6716,Z2451,Z2451⟩⟩,⟨⟨Z289,Z3864,Z7283,Z289⟩,⟨(R u84 Z1010 84),(R (R Z4888 u63 63) u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1832,(R (R Z5529 u29 29) u93 93),Z1832,Z1832⟩,⟨(R Z2662 u116 116),Z6799,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z436,Z4266,(R Z7472 u116 116),Z436⟩,⟨Z1197,(R Z5029 u45 45),Z1197,Z1197⟩,⟨(R u7 Z1997 7),(R Z5651 u63 63),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z6902,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4506,(R Z7737 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨Z1386,Z5293,Z1386,Z1386⟩,⟨Z2194,Z5840,Z2194,Z2194⟩,⟨Z3422,Z7030,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,Z7191,(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4814 u29 29) u76 76) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1713,(R (R Z5420 u29 29) u93 93),Z1713,Z1713⟩,⟨Z2489,Z6739,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z321 71),(R Z3990 u76 76),Z7325,(R u71 Z321 71)⟩,⟨(R u117 Z1062 117),Z4935,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1857,(R (R (R Z5557 u29 29) u93 93) u107 107),Z1857,Z1857⟩,⟨(R u117 Z2757 117),Z6831,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z500,(R Z4334 u107 107),(R Z7520 u116 116),Z500⟩,⟨(R u84 Z1225 84),(R (R Z5194 u29 29) u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2044,(R Z5701 u63 63),Z2044,Z2044⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6926,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z700,(R (R Z4618 u63 63) u107 107),(R Z7760 u28 28),Z700⟩,⟨(R u84 Z1435 84),Z5324,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2260,(R u61 Z5959 61),Z2260,Z2260⟩,⟨Z3454,Z7056,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R Z7217 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),(R (R Z4837 u63 63) u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u106 Z1758 106),(R Z5481 u45 45),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u121 Z2548 121),Z6758,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4067 u29 29) u93 93),Z7364,(R u7 Z338 7)⟩,⟨Z1114,(R (R Z4967 u29 29) u93 93),Z1114,Z1114⟩,⟨(R u117 Z1909 117),(R (R (R Z5576 u29 29) u63 63) u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2855 117),Z6856,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z551,(R (R (R Z4387 u29 29) u93 93) u107 107),Z7604,Z551⟩,⟨Z1316,(R (R Z5222 u29 29) u93 93),Z1316,Z1316⟩,⟨Z2069,Z5740,Z2069,Z2069⟩,⟨Z3318,Z6964,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z733 71),Z4688,Z7791,(R u71 Z733 71)⟩,⟨(R Z1578 u63 63),(R Z5344 u45 45),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2344 u125 125),(R u61 Z6199 61),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3519,(R Z7080 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R Z7132 u28 28),(R u1 Z15 1)⟩,⟨Z778,(R Z4746 u76 76),Z7829,Z778⟩,⟨Z1633,(R Z5372 u63 63),Z1633,Z1633⟩,⟨(R Z2426 u63 63),(R u61 (R Z6555 u28 28) 61),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3827,Z7258,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z950 84),(R (R Z4870 u76 76) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1820,(R (R (R Z5513 u29 29) u45 45) u93 93),Z1820,Z1820⟩,⟨(R (R Z2634 u49 49) u59 59),(R Z6783 u28 28),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩⟩,⟨⟨(R u1 Z392 1),Z4231,(R Z7446 u28 28),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),Z5000,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1974 u118 118),(R Z5627 u45 45),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2903 u64 64),Z6884,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R Z646 u93 93),Z4447,Z7669,(R Z646 u93 93)⟩,⟨Z1368,Z5265,Z1368,Z1368⟩,⟨(R u106 Z2166 106),(R (R Z5816 u63 63) u107 107),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3375,(R Z6996 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R Z7165 u116 116),(R u65 Z32 65)⟩,⟨Z808,(R Z4786 u76 76),Z808,Z808⟩,⟨(R u1 Z1672 1),Z5403,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,Z6723,Z2461,Z2461⟩⟩,⟨⟨Z293,Z3881,(R Z7288 u116 116),Z293⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4893 u63 63) u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1836,(R (R (R Z5534 u29 29) u45 45) u93 93),Z1836,Z1836⟩,⟨Z2667,Z6806,Z2667,Z2667⟩⟩,⟨⟨Z452,Z4303,(R Z7484 u116 116),Z452⟩,⟨(R Z1207 u20 20),Z5037,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2013 71),(R Z5678 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),Z6910,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z681,(R Z4512 u63 63),(R Z7743 u28 28),Z681⟩,⟨Z1390,Z5300,Z1390,Z1390⟩,⟨(R (R Z2210 u41 41) u59 59),Z5850,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3428,Z7038,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,Z7197,(R u65 Z66 65)⟩,⟨Z859,(R (R (R Z4819 u29 29) u76 76) u93 93),Z859,Z859⟩,⟨(R Z1734 u42 42),(R (R Z5429 u29 29) u93 93),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2498,Z6743,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4014 u76 76) u107 107),Z7334,(R u71 Z326 71)⟩,⟨Z1079,Z4939,Z1079,Z1079⟩,⟨Z1866,(R (R (R Z5561 u29 29) u45 45) u93 93),Z1866,Z1866⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6839 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z515,Z4350,Z7548,Z515⟩,⟨Z1232,Z5203,Z1232,Z1232⟩,⟨Z2052,(R Z5719 u107 107),Z2052,Z2052⟩,⟨(R u126 Z3209 126),(R Z6936 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z704,(R Z4642 u45 45),(R (R Z7764 u28 28) u116 116),Z704⟩,⟨(R u126 Z1541 126),(R (R Z5328 u29 29) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u106 Z2279 106),(R (R u61 Z6023 61) u116 116),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3469,Z7061,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z141,Z3760,(R Z7225 u116 116),Z141⟩,⟨(R u84 Z905 84),(R Z4842 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1770,(R (R Z5487 u45 45) u63 63),Z1770,Z1770⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z6762 u116 116),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z4093,Z7379,(R u7 Z342 7)⟩,⟨(R Z1125 u118 118),(R (R Z4973 u29 29) u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1924,(R (R Z5584 u29 29) u93 93),Z1924,Z1924⟩,⟨Z2860,(R Z6861 u116 116),Z2860,Z2860⟩⟩,⟨⟨Z559,(R (R Z4394 u29 29) u93 93),Z7613,Z559⟩,⟨Z1322,(R (R (R Z5227 u29 29) u45 45) u93 93),Z1322,Z1322⟩,⟨Z2073,Z5750,Z2073,Z2073⟩,⟨Z3323,(R Z6969 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z742 71),Z4698,Z7799,(R u71 Z742 71)⟩,⟨Z1586,Z5349,Z1586,Z1586⟩,⟨(R u126 Z2377 126),(R u61 Z6231 61),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3530,Z7090,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3610,Z7138,(R u65 Z19 65)⟩,⟨Z783,(R Z4769 u76 76),(R Z7838 u116 116),Z783⟩,⟨Z1638,(R Z5387 u107 107),Z1638,Z1638⟩,⟨Z2431,(R (R u61 Z6647 61) u116 116),Z2431,Z2431⟩⟩,⟨⟨Z262,Z3832,Z7268,Z262⟩,⟨(R u84 Z997 84),(R (R Z4876 u45 45) u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1824,(R (R Z5519 u29 29) u93 93),Z1824,Z1824⟩,⟨Z2652,Z6787,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z418 65),Z4246,(R Z7450 u28 28),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),Z5007,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1984 7),Z5635,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6890,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z651 u93 93),Z4462,(R (R Z7695 u28 28) u116 116),(R Z651 u93 93)⟩,⟨Z1374,(R Z5280 u107 107),Z1374,Z1374⟩,⟨(R u106 Z2175 106),(R Z5825 u45 45),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3384,(R Z7014 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R Z7172 u116 116),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),(R Z4792 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5409,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6729 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z297,(R Z3939 u107 107),Z7295,Z297⟩,⟨Z1023,(R (R Z4902 u63 63) u76 76),Z1023,Z1023⟩,⟨Z1842,(R (R Z5539 u29 29) u93 93),Z1842,Z1842⟩,⟨Z2672,Z6813,Z2672,Z2672⟩⟩,⟨⟨(R u106 Z476 106),(R Z4310 u63 63),Z7496,(R u106 Z476 106)⟩,⟨(R u84 Z1215 84),Z5042,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2021 71),Z5691,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3059 121),Z6916,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z687,(R (R Z4590 u45 45) u107 107),(R Z7750 u28 28),Z687⟩,⟨Z1421,Z5310,Z1421,Z1421⟩,⟨Z2242,(R Z5856 u63 63),Z2242,Z2242⟩,⟨Z3437,Z7044,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,Z7201,(R u65 Z70 65)⟩,⟨Z873,(R (R (R Z4824 u29 29) u76 76) u93 93),Z873,Z873⟩,⟨(R u106 Z1746 106),(R Z5442 u63 63),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2505 u128 128),Z6748,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4027 u76 76),Z7340,(R u71 Z330 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4946,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1870 u116 116),(R (R Z5566 u29 29) u93 93),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6843 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4370 u29 29) u93 93),Z7584,(R Z540 u76 76)⟩,⟨(R u121 Z1276 121),(R (R Z5208 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2057,(R Z5729 u45 45),Z2057,Z2057⟩,⟨Z3256,Z6941,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z713 7),Z4663,Z7769,(R u7 Z713 7)⟩,⟨(R u126 Z1546 126),(R (R Z5333 u29 29) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R u61 Z6095 61) u116 116),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3473,(R Z7066 u116 116),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3764,Z7243,(R Z165 u20 20)⟩,⟨Z915,(R Z4847 u76 76),Z915,Z915⟩,⟨Z1787,(R Z5493 u63 63),Z1787,Z1787⟩,⟨(R (R Z2586 u54 54) u58 58),Z6767,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z362 71),Z4099,Z7403,(R u71 Z362 71)⟩,⟨Z1129,Z4979,Z1129,Z1129⟩,⟨Z1937,(R Z5597 u63 63),Z1937,Z1937⟩,⟨(R u117 Z2865 117),Z6866,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4403 u29 29) u93 93),(R Z7625 u116 116),(R Z570 u28 28)⟩,⟨Z1331,(R (R Z5233 u29 29) u93 93),Z1331,Z1331⟩,⟨Z2077,(R (R Z5790 u45 45) u107 107),Z2077,Z2077⟩,⟨Z3333,Z6976,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z749 71),(R Z4726 u63 63),(R Z7810 u116 116),(R u71 Z749 71)⟩,⟨Z1598,(R Z5355 u45 45),Z1598,Z1598⟩,⟨(R u126 (R u106 Z2386 106) 126),(R u61 Z6331 61),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3547,Z7100,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R Z7150 u116 116),(R u65 Z23 65)⟩,⟨Z794,(R (R Z4776 u45 45) u76 76),(R Z7849 u116 116),Z794⟩,⟨Z1646,(R Z5391 u45 45),Z1646,Z1646⟩,⟨Z2443,(R (R u61 Z6711 61) u116 116),Z2443,Z2443⟩⟩,⟨⟨Z270,Z3860,Z7275,Z270⟩,⟨(R u84 Z1002 84),(R Z4883 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1828,(R (R (R Z5524 u29 29) u45 45) u93 93),Z1828,Z1828⟩,⟨Z2658,(R Z6791 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4258 u29 29) u93 93),(R Z7466 u116 116),(R u65 Z427 65)⟩,⟨Z1182,(R Z5022 u107 107),Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z5640,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z6896,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z657,Z4486,(R Z7716 u116 116),Z657⟩,⟨Z1378,(R Z5285 u45 45),Z1378,Z1378⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z5835 u45 45),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3410,(R Z7020 u116 116),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3658,Z7181,(R u1 Z41 1)⟩,⟨(R u65 Z843 65),(R Z4802 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z5416 u63 63),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2482,Z6735,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z317 7),(R Z3971 u63 63),Z7301,(R u7 Z317 7)⟩,⟨(R (R Z1047 u29 29) u53 53),Z4930,(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨Z1849,(R (R (R Z5552 u29 29) u93 93) u107 107),Z1849,Z1849⟩,⟨Z2680,Z6821,Z2680,Z2680⟩⟩,⟨⟨(R u106 Z486 106),(R (R Z4315 u29 29) u93 93),(R Z7510 u116 116),(R u106 Z486 106)⟩,⟨(R u84 Z1221 84),(R Z5050 u63 63),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2032,Z5696,Z2032,Z2032⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z6921,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z692,(R Z4600 u107 107),(R Z7754 u28 28),Z692⟩,⟨Z1427,Z5314,Z1427,Z1427⟩,⟨Z2250,Z5866,Z2250,Z2250⟩,⟨Z3445,Z7050,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3750,Z7210,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),(R Z4832 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 Z1753 106),(R (R Z5473 u45 45) u107 107),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u121 Z2541 121),(R Z6754 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z334,(R (R Z4046 u63 63) u76 76),Z7349,Z334⟩,⟨Z1104,(R Z4958 u45 45),Z1104,Z1104⟩,⟨(R u117 Z1900 117),(R (R (R Z5571 u29 29) u63 63) u93 93),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2848 u53 53),Z6849,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4375 u29 29) u93 93),(R (R Z7595 u28 28) u116 116),(R Z545 u107 107)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z5216,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2062,Z5735,Z2062,Z2062⟩,⟨(R (R Z3260 u125 125) u128 128),Z6955,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4682,Z7779,(R u7 Z720 7)⟩,⟨Z1559,(R (R Z5338 u29 29) u93 93),Z1559,Z1559⟩,⟨Z2332,(R u61 Z6151 61),Z2332,Z2332⟩,⟨Z3501,Z7075,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3782,(R Z7248 u28 28),(R u84 Z186 84)⟩,⟨(R Z938 u20 20),(R Z4852 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1797,(R Z5498 u63 63),Z1797,Z1797⟩,⟨(R (R Z2610 u116 116) u122 122),Z6773,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z4191,Z7419,(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),Z4986,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1951,Z5606,Z1951,Z1951⟩,⟨Z2876,Z6874,Z2876,Z2876⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4417 u29 29) u63 63) u93 93),(R Z7630 u116 116),(R Z620 u29 29)⟩,⟨(R Z1339 u122 122),Z5242,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2081,(R (R Z5801 u63 63) u107 107),Z2081,Z2081⟩,⟨Z3351,Z6985,Z3351,Z3351⟩⟩,⟨⟨Z759,(R Z4736 u76 76),Z7819,Z759⟩,⟨(R Z1603 u93 93),Z5361,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 (R u106 Z2393 106) 126),(R u61 (R Z6363 u28 28) 61),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3563,Z7111,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3570,Z7127,(R u1 Z12 1)⟩,⟨Z775,(R (R Z4743 u45 45) u76 76),Z7826,Z775⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5367,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u45 45),(R u61 (R Z6539 u28 28) 61),(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3800,(R Z7254 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z4858 u63 63) u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1817 u107 107),(R (R Z5509 u29 29) u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2620,Z6779,Z2620,Z2620⟩⟩,⟨⟨Z386,(R Z4218 u107 107),(R Z7442 u116 116),Z386⟩,⟨(R u7 Z1149 7),(R Z4994 u45 45),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1963,(R Z5622 u107 107),Z1963,Z1963⟩,⟨(R (R Z2899 u54 54) u64 64),Z6880,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z629,(R Z4434 u107 107),(R Z7648 u28 28),Z629⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5259 u107 107),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2126 121),(R Z5808 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,(R Z6993 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,Z7157,(R u65 Z29 65)⟩,⟨(R Z805 u76 76),(R Z4782 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1657 u128 128),Z5398,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2452 u107 107),Z6717,(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨Z290,Z3866,Z7284,Z290⟩,⟨(R u84 Z1013 84),(R Z4889 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1833,(R (R Z5530 u29 29) u93 93),Z1833,Z1833⟩,⟨(R Z2663 u116 116),Z6800,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z440,(R Z4278 u107 107),Z7479,Z440⟩,⟨Z1202,(R Z5030 u45 45),Z1202,Z1202⟩,⟨(R u71 Z2007 71),Z5661,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z6904,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4509 u63 63),(R (R Z7739 u28 28) u116 116),(R (R Z678 u30 30) u46 46)⟩,⟨Z1387,Z5295,Z1387,Z1387⟩,⟨Z2196,(R Z5842 u63 63),Z2196,Z2196⟩,⟨Z3424,(R Z7032 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R Z7192 u28 28),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4815 u29 29) u76 76) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1718,(R (R Z5424 u29 29) u93 93),Z1718,Z1718⟩,⟨Z2491,Z6740,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z3994 u29 29) u76 76) u93 93),Z7326,(R u71 Z322 71)⟩,⟨(R Z1070 u93 93),(R Z4936 u63 63),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1859,(R (R (R (R Z5558 u29 29) u63 63) u93 93) u107 107),Z1859,Z1859⟩,⟨(R u117 Z2758 117),Z6832,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z503,Z4342,(R Z7527 u28 28),Z503⟩,⟨(R u84 Z1226 84),Z5197,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2045,Z5705,Z2045,Z2045⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6927,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z701,(R Z4627 u45 45),(R (R Z7761 u28 28) u116 116),Z701⟩,⟨(R u84 Z1438 84),Z5325,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2261,(R u61 Z5963 61),Z2261,Z2261⟩,⟨Z3455,Z7057,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,Z7220,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),(R Z4838 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1761,(R Z5482 u45 45),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6759,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4074,Z7366,(R u7 Z339 7)⟩,⟨Z1116,(R (R (R Z4970 u29 29) u93 93) u107 107),Z1116,Z1116⟩,⟨(R u117 Z1911 117),(R (R Z5578 u29 29) u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2856,Z6858,Z2856,Z2856⟩⟩,⟨⟨Z553,(R (R (R Z4390 u29 29) u45 45) u93 93),Z7605,Z553⟩,⟨Z1317,(R (R Z5223 u29 29) u93 93),Z1317,Z1317⟩,⟨Z2070,Z5741,Z2070,Z2070⟩,⟨Z3319,Z6965,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z736 71),(R Z4689 u63 63),(R Z7792 u116 116),(R u71 Z736 71)⟩,⟨(R (R Z1579 u29 29) u63 63),Z5345,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R Z2345 u125 125),(R u61 Z6215 61),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3521,Z7084,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R Z7133 u28 28),(R u1 Z16 1)⟩,⟨Z779,(R Z4748 u76 76),(R Z7830 u116 116),Z779⟩,⟨Z1634,(R Z5383 u107 107),Z1634,Z1634⟩,⟨(R (R Z2427 u45 45) u63 63),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3828,(R Z7263 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z4873 u76 76) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1821,(R (R Z5514 u29 29) u93 93),Z1821,Z1821⟩,⟨(R (R Z2635 u49 49) u59 59),Z6784,(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩⟩,⟨⟨(R u1 Z398 1),Z4232,(R Z7447 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),(R Z5001 u63 63),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1975 u118 118),(R Z5629 u45 45),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6885,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z647,Z4448,(R Z7671 u116 116),Z647⟩,⟨Z1369,(R Z5267 u63 63),Z1369,Z1369⟩,⟨(R u106 Z2169 106),(R Z5817 u45 45),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3376,(R Z6997 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,Z7166,(R u65 Z33 65)⟩,⟨(R Z809 u76 76),(R Z4787 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1689 65),Z5405,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z6724,Z2463,Z2463⟩⟩,⟨⟨Z294,(R Z3895 u76 76),Z7289,Z294⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4895 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1837,(R (R Z5535 u29 29) u93 93),Z1837,Z1837⟩,⟨Z2668,(R Z6808 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R Z462 u42 42),Z4306,Z7485,(R Z462 u42 42)⟩,⟨(R u84 Z1209 84),Z5039,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2016 71),(R (R Z5686 u45 45) u63 63),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),Z6912,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z683,Z4546,(R Z7744 u28 28),Z683⟩,⟨Z1391,Z5301,Z1391,Z1391⟩,⟨(R (R Z2212 u41 41) u59 59),(R Z5851 u63 63),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3430,Z7039,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,Z7198,(R u65 Z67 65)⟩,⟨Z864,(R (R (R Z4820 u29 29) u76 76) u93 93),Z864,Z864⟩,⟨(R u106 Z1740 106),(R (R (R Z5430 u29 29) u63 63) u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2501 u128 128),Z6744,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4018 u45 45) u76 76),Z7336,(R u71 Z327 71)⟩,⟨Z1082,Z4941,Z1082,Z1082⟩,⟨(R Z1867 u116 116),(R (R (R Z5563 u29 29) u45 45) u93 93),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6840 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z518,Z4358,(R Z7550 u116 116),Z518⟩,⟨(R u121 Z1265 121),Z5205,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2053,(R Z5720 u107 107),Z2053,Z2053⟩,⟨(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),Z6937,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z705,Z4650,(R Z7765 u28 28),Z705⟩,⟨(R u126 Z1542 126),(R (R Z5329 u29 29) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u106 Z2280 106),(R u61 Z6031 61),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3470,Z7063,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3761,Z7226,(R Z162 u20 20)⟩,⟨(R u84 Z906 84),(R Z4843 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1773,Z5488,Z1773,Z1773⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),Z6763,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z4094,(R Z7386 u116 116),(R u7 Z343 7)⟩,⟨(R Z1126 u118 118),(R (R Z4976 u29 29) u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1925,(R (R (R Z5585 u29 29) u63 63) u93 93),Z1925,Z1925⟩,⟨(R u117 Z2862 117),Z6862,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z561,(R (R Z4397 u29 29) u93 93),Z7614,Z561⟩,⟨Z1325,(R (R Z5228 u29 29) u93 93),Z1325,Z1325⟩,⟨Z2074,(R Z5751 u63 63),Z2074,Z2074⟩,⟨Z3325,Z6970,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z745 71),Z4702,Z7800,(R u71 Z745 71)⟩,⟨Z1588,(R Z5351 u63 63),Z1588,Z1588⟩,⟨(R u126 (R u106 Z2380 106) 126),(R u61 Z6299 61),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3534,Z7094,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3611,Z7142,(R u65 Z20 65)⟩,⟨Z784,(R (R (R Z4770 u29 29) u76 76) u93 93),(R Z7844 u116 116),Z784⟩,⟨Z1640,(R Z5388 u107 107),Z1640,Z1640⟩,⟨Z2435,(R (R u61 Z6683 61) u116 116),Z2435,Z2435⟩⟩,⟨⟨Z267,Z3854,(R Z7270 u116 116),Z267⟩,⟨(R u84 Z998 84),(R (R Z4877 u45 45) u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1825,(R (R (R Z5520 u29 29) u63 63) u93 93),Z1825,Z1825⟩,⟨Z2655,Z6788,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z421 65),Z4248,(R (R Z7451 u28 28) u116 116),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),Z5009,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1986 7),Z5636,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6891 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z652,(R Z4466 u63 63),Z7701,Z652⟩,⟨Z1375,(R Z5282 u107 107),Z1375,Z1375⟩,⟨(R u106 Z2177 106),(R Z5826 u45 45),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3385,Z7016,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,Z7176,(R u1 Z38 1)⟩,⟨(R u1 Z817 1),(R Z4793 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5410,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6731,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z298,Z3947,(R Z7297 u28 28),Z298⟩,⟨Z1024,(R (R Z4923 u29 29) u93 93),Z1024,Z1024⟩,⟨Z1845,(R (R Z5540 u29 29) u93 93),Z1845,Z1845⟩,⟨Z2674,Z6814,Z2674,Z2674⟩⟩,⟨⟨Z483,(R Z4311 u63 63),Z7505,Z483⟩,⟨Z1217,Z5044,Z1217,Z1217⟩,⟨(R u71 Z2022 71),(R Z5692 u63 63),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3069 u107 107),Z6918,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z689,(R Z4594 u107 107),(R Z7751 u28 28),Z689⟩,⟨(R u84 Z1422 84),(R Z5311 u63 63),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2247,Z5860,Z2247,Z2247⟩,⟨Z3439,Z7046,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,Z7204,(R u65 Z71 65)⟩,⟨Z882,(R (R (R (R Z4825 u29 29) u63 63) u76 76) u93 93),Z882,Z882⟩,⟨(R u106 Z1749 106),Z5457,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2506 u128 128),Z6749,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4030 u76 76),(R Z7341 u116 116),(R u71 Z331 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4947,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1871,(R (R Z5567 u29 29) u93 93),Z1871,Z1871⟩,⟨Z2825,(R Z6844 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4371 u29 29) u93 93),(R Z7592 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R u121 Z1277 121),Z5211,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2058,(R (R Z5731 u45 45) u63 63),Z2058,Z2058⟩,⟨Z3257,Z6942,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z714 7),Z4666,Z7771,(R u7 Z714 7)⟩,⟨(R Z1547 u93 93),(R (R Z5334 u29 29) u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2323,(R u61 Z6103 61),Z2323,Z2323⟩,⟨Z3489,Z7069,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3776,Z7244,(R Z166 u20 20)⟩,⟨Z917,(R (R Z4848 u63 63) u76 76),Z917,Z917⟩,⟨Z1788,Z5494,Z1788,Z1788⟩,⟨Z2596,(R Z6769 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z363 71),Z4102,(R Z7409 u116 116),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z4982 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5601,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u117 Z2866 117),(R Z6867 u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4411 u29 29) u93 93),Z7626,(R Z571 u28 28)⟩,⟨(R Z1336 u122 122),(R (R (R Z5234 u29 29) u63 63) u93 93),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2078,(R Z5796 u107 107),Z2078,Z2078⟩,⟨Z3335,Z6978,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z751 71),(R Z4730 u63 63),Z7812,(R u71 Z751 71)⟩,⟨(R Z1600 u93 93),Z5357,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2388 126),(R u61 Z6335 61),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3548,(R Z7105 u116 116),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,Z7153,(R u65 Z25 65)⟩,⟨Z798,(R Z4777 u76 76),(R Z7851 u116 116),Z798⟩,⟨Z1649,(R Z5392 u45 45),Z1649,Z1649⟩,⟨(R Z2448 u107 107),Z6713,(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨Z285,Z3861,(R Z7276 u116 116),Z285⟩,⟨(R u84 Z1004 84),(R Z4884 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1829,(R (R Z5525 u29 29) u93 93),Z1829,Z1829⟩,⟨Z2659,Z6792,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4259 u29 29) u93 93),Z7469,(R u65 Z428 65)⟩,⟨Z1184,(R Z5023 u107 107),Z1184,Z1184⟩,⟨(R u7 Z1993 7),Z5644,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R Z6899 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z663,Z4490,Z7723,Z663⟩,⟨Z1381,(R Z5287 u45 45),Z1381,Z1381⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z5836 u45 45) u63 63),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3412,Z7021,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,Z7184,(R u1 Z42 1)⟩,⟨(R u65 Z845 65),(R Z4807 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),(R Z5417 u63 63),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2484,Z6736,Z2484,Z2484⟩⟩,⟨⟨(R u71 Z318 71),(R Z3974 u76 76),Z7302,(R u71 Z318 71)⟩,⟨(R (R Z1049 u29 29) u53 53),Z4931,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1851,(R (R (R Z5553 u29 29) u93 93) u107 107),Z1851,Z1851⟩,⟨Z2683,Z6822,Z2683,Z2683⟩⟩,⟨⟨(R Z487 u76 76),Z4318,Z7515,(R Z487 u76 76)⟩,⟨Z1222,Z5054,Z1222,Z1222⟩,⟨Z2035,(R Z5697 u63 63),Z2035,Z2035⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z6922 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z693,(R Z4602 u107 107),(R Z7755 u28 28),Z693⟩,⟨(R u84 Z1429 84),(R Z5318 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2251,(R Z5867 u63 63),Z2251,Z2251⟩,⟨Z3446,(R Z7051 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3752,(R Z7213 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z894 84),(R Z4833 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 Z1755 106),(R Z5475 u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 Z2542 121),Z6755,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4055,(R Z7355 u28 28),(R u7 Z335 7)⟩,⟨Z1107,Z4959,Z1107,Z1107⟩,⟨Z1902,(R (R Z5572 u29 29) u93 93),Z1902,Z1902⟩,⟨(R u117 Z2852 117),Z6851,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z547,(R (R Z4376 u29 29) u93 93),(R Z7596 u28 28),Z547⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z5219,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2064,Z5736,Z2064,Z2064⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6957 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4683,(R Z7780 u116 116),(R u7 Z722 7)⟩,⟨(R Z1574 u29 29),(R (R (R Z5339 u29 29) u63 63) u93 93),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2334,(R u61 Z6175 61),Z2334,Z2334⟩,⟨Z3503,Z7077,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3783,(R Z7249 u28 28),(R Z189 u76 76)⟩,⟨(R Z940 u20 20),(R Z4853 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1813 u107 107),Z5500,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6774,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z4194,Z7420,(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),Z4988,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1952,(R Z5607 u63 63),Z1952,Z1952⟩,⟨Z2878,Z6875,Z2878,Z2878⟩⟩,⟨⟨(R Z621 u45 45),(R (R (R Z4418 u29 29) u63 63) u93 93),Z7631,(R Z621 u45 45)⟩,⟨(R Z1340 u122 122),Z5245,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2082,(R Z5802 u107 107),Z2082,Z2082⟩,⟨Z3352,Z6987,Z3352,Z3352⟩⟩,⟨⟨Z765,(R (R (R Z4737 u29 29) u76 76) u93 93),(R Z7821 u116 116),Z765⟩,⟨Z1604,(R Z5362 u63 63),Z1604,Z1604⟩,⟨(R u126 Z2394 126),(R u61 Z6383 61),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3564,(R Z7118 u28 28),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38084 ok38084)
