import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s40068 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (node (lf 8191210140627843104918) (lf 136354744238144) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288670369) (lf 138003608961118) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967070927) (lf 828750302701420570) (lf 14967070927) (lf 14967070927))) (node (node (lf 80999653353768227677749252) (lf 1144040757645852683) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1368227) (lf 1117024664016519264) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 8781316786604770230280) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676941) (lf 8781587019075087368230) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 1144050655263965212) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 1130496974353940492) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 972852292208869384) (lf 6375989319) (lf 6375989319)) (node (lf 2105565) (lf 1071964470836527172) (lf 2105565) (lf 2105565))) (node (node (lf 7969714099905612644488) (lf 123157382774880) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819161239) (lf 1130511269347491872) (lf 12819161239) (lf 12819161239)) (node (lf 990910679573102740) (lf 7231844334202947633172) (lf 990910679573102740) (lf 990910679573102740)) (lf 3162395))) (node (node (node (lf 1335443) (lf 123154362793995) (lf 1335443) (lf 1335443)) (node (lf 123705863938201) (lf 136354744303688) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235375299) (lf 13154189380) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212065) (lf 792721502327144480) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 253969) (lf 1026926278357811224) (lf 253969) (lf 253969)) (node (lf 101166882275492) (lf 136355548889194) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829174317131) (lf 828750301493461000) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192058063) (lf 1071957878195994672) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108257235077) (lf 125358554054700) (lf 117108257235077) (lf 117108257235077)) (node (lf 62126769446929) (lf 1130494775867523092) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192777) (lf 828743704692031500) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249067233) (lf 999913473465630800) (lf 17249067233) (lf 17249067233))) (node (node (lf 102814874558611) (lf 8043645209526441345082) (lf 102814874558611) (lf 102814874558611)) (node (lf 136902151184565) (lf 137999715713060) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711950553) (lf 882786895523250196) (lf 16711950553) (lf 16711950553)) (lf 3326247))) (node (node (node (lf 10000343173) (lf 14228553863) (lf 10000343173) (lf 10000343173)) (node (lf 11208532131) (lf 1117024662674341964) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 1130522267685158992) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005126304) (lf 999887084515278880) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1695879) (lf 7379472334386467536924) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 16846028880) (lf 102815948431523) (lf 102815948431523)) (node (lf 119860459299010) (lf 7674593206973476683784) (lf 119860459299010) (lf 119860459299010)) (node (lf 1657386792661942320) (lf 111063023042630) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1252017190627065862) (lf 9372026947921477763116) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 132503030833297) (lf 1130500273559961622) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085556881) (lf 7674566187574735667212) (lf 123709085556881) (lf 123709085556881)) (lf 3293443)) (node (node (lf 86322065875085) (lf 1117004870256787514) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956091) (lf 1130525563401519142) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610379350219) (lf 7231844335302459260950) (lf 122610379350219) (lf 122610379350219)) (lf 3522881))) (node (node (node (lf 1368199) (lf 1080976069815566412) (lf 1368199) (lf 1368199)) (node (lf 125906229436579) (lf 139652204839018) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 6493884492663606050824) (lf 1646665) (lf 1646665)) (node (lf 61029942616135) (lf 7674728330355460833316) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9731940489) (lf 8043681221830785957916) (lf 9731940489) (lf 9731940489)) (node (lf 130304007577741) (lf 137997836664840) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301325) (lf 936849886690279432) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 972881979022819390) (lf 1859763) (lf 1859763))) (node (node (lf 101715094462613) (lf 136353133527116) (lf 101715094462613) (lf 101715094462613)) (node (lf 99517816152213) (lf 1130507970409906202) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794259) (lf 909804095509413900) (lf 1794259) (lf 1794259)) (lf 3211535)) (node (node (lf 2080595991) (lf 9371981919621785370682) (lf 2080595991) (lf 2080595991)) (node (lf 17114325179) (lf 138001058758704) (lf 17114325179) (lf 17114325179)) (node (lf 14832803997) (lf 999900282413105174) (lf 14832803997) (lf 14832803997)) (lf 3391835)))) (node (node (node (node (lf 548875) (lf 3252619) (lf 548875) (lf 548875)) (node (lf 53328528777241) (lf 136352327614528) (lf 53328528777241) (lf 53328528777241)) (node (lf 869299194036617376) (lf 1130511271360757822) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 17114587295) (lf 828755800259641370) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293082253) (lf 1116978479695626264) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503581351) (lf 136354878750822) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745161) (lf 7231799291609604079624) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 792726997603581994) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 7379535393577343860780) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 1130511268005314572) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 7674755336560062316552) (lf 14966989007) (lf 14966989007)) (node (lf 69826438225983) (lf 972891874627551302) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 32437539397651) (lf 131956697628784) (lf 32437539397651) (lf 32437539397651)) (node (lf 104465954029718) (lf 1130514567882424352) (lf 104465954029718) (lf 104465954029718)) (node (lf 14899937490) (lf 6272631656766815633428) (lf 14899937490) (lf 14899937490)) (lf 3293467))) (node (node (node (lf 1089541) (lf 702645113813434392) (lf 1089541) (lf 1089541)) (node (lf 123708011454617) (lf 9371981927318366765128) (lf 123708011454617) (lf 123708011454617)) (node (lf 1459208065340948484) (lf 138002668585030) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 141302345490641) (lf 936849888300892192) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 385035) (lf 136353670168600) (lf 385035) (lf 385035)) (node (lf 101166882259080) (lf 16845438984) (lf 101166882259080) (lf 101166882259080)) (node (lf 58829979607107) (lf 7969714090555602108424) (lf 58829979607107) (lf 58829979607107)) (node (lf 1144046262788341966) (lf 936845484885590064) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 117110136348821) (lf 981879283881033772) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124835161333678096) (lf 1130507970007253012) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461298487312) (lf 6051207673089068548108) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17249018049)) (node (node (lf 981871590655615122) (lf 9371810782835944980538) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526425) (lf 137999715991588) (lf 12953526425) (lf 12953526425)) (node (lf 16711884953) (lf 972858889278636052) (lf 16711884953) (lf 16711884953)) (lf 3309867))) (node (node (node (lf 11074117765) (lf 102261695397895) (lf 11074117765) (lf 11074117765)) (node (lf 11476983971) (lf 125359359688800) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167502018) (lf 138003205652568) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 8191291205416773091360) (lf 15369789603) (lf 15369789603))) (node (node (lf 927837191354318982) (lf 7084387479601361141788) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102266125508770) (lf 1130484879457419272) (lf 102266125508770) (lf 102266125508770)) (node (lf 44535388921869) (lf 828755799051681800) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057660081) (lf 12348883014) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253401) (lf 116561118920768) (lf 1253401) (lf 1253401)) (node (lf 132504104607889) (lf 137998776188950) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178546321) (lf 828755799320117260) (lf 132505178546321) (lf 132505178546321)) (lf 3178761)) (node (node (lf 121506840682645) (lf 8265123232001670463546) (lf 121506840682645) (lf 121506840682645)) (node (lf 96114251527134608856825886) (lf 138001058709546) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9224371956933029675210) (lf 8781370837496880168982) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162439))) (node (node (node (lf 9740205138888510980100) (lf 131955623518320) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148056197) (lf 1008926170412744794) (lf 12148056197) (lf 12148056197)) (node (lf 40136939708425) (lf 5534689829625983565832) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973802210) (lf 101166210678822) (lf 15973802210) (lf 15973802210))) (node (node (lf 10805715081) (lf 9371927859933582409756) (lf 10805715081) (lf 10805715081)) (node (lf 1062944631225090188) (lf 1130525561388253192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132676) (lf 1071957875511640072) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17181909208) (lf 936856480001867844) (lf 17181909208) (lf 17181909208))) (node (node (lf 119307817394327) (lf 126458065748070) (lf 119307817394327) (lf 119307817394327)) (node (lf 828761849185206420) (lf 1130517866014703642) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698569875) (lf 1071933684510670860) (lf 14698569875) (lf 14698569875)) (lf 3326223)) (node (node (lf 6375596055) (lf 9372026955618059157562) (lf 6375596055) (lf 6375596055)) (node (lf 17114325151) (lf 111062486171696) (lf 17114325151) (lf 17114325151)) (node (lf 69825498701915) (lf 7674728322658879438870) (lf 69825498701915) (lf 69825498701915)) (lf 3293535)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53328528744465) (lf 1026932878648901704) (lf 53328528744465) (lf 53328528744465)) (node (lf 1153027619828400288) (lf 1130522266477199422) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 53332689952801) (lf 101165405372442) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552966797) (lf 136351522684952) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416589991) (lf 1144046262049292400) (lf 12416589991) (lf 12416589991)) (node (lf 119311039013001) (lf 675614717875765256) (lf 119311039013001) (lf 119311039013001)) (node (lf 69826572574823) (lf 1071957877793341482) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516071190675) (lf 837764095804915756) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 1130517865075179532) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 8191291192222633558024) (lf 16040845519) (lf 16040845519)) (node (lf 141304358756543) (lf 999917870841004102) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 50031738740763) (lf 136354878357606) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622745) (lf 10738270240) (lf 12416622745) (lf 12416622745)) (node (lf 14899888278) (lf 6494019607249497178132) (lf 14899888278) (lf 14899888278)) (lf 3178789))) (node (node (node (lf 4630585349) (lf 1035911486239457304) (lf 4630585349) (lf 4630585349)) (node (lf 8265006124671624773784) (lf 1117024662405906504) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 117111747289283) (lf 138004682096710) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890961569) (lf 1071957877122252832) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 647215) (lf 1117015863091527704) (lf 647215) (lf 647215)) (node (lf 32438747488291) (lf 16845635616) (lf 32438747488291) (lf 32438747488291)) (node (lf 99740291233317385788735498) (lf 6493992579054663139336) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9372026984762097385646) (lf 104465953243198) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822230220957885309074) (lf 136354744074284) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953460911) (lf 1130517865612050452) (lf 12953460911) (lf 12953460911)) (node (lf 132505178595533) (lf 675616914617319436) (lf 132505178595533) (lf 132505178595533)) (lf 9482770504547611443392)) (node (node (lf 1286173) (lf 8486403096093294919738) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 12349390886) (lf 1531963) (lf 1531963)) (node (lf 136903762026697) (lf 909808495569223700) (lf 136903762026697) (lf 136903762026697)) (lf 3260721))) (node (node (node (lf 13221798021) (lf 116561118552128) (lf 13221798021) (lf 13221798021)) (node (lf 15235113123) (lf 16644866260) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 1130534363252768862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497681093) (lf 1071944679627227168) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 3288473613) (lf 837755299711893532) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 1130491476527284232) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323595) (lf 7231916385199915925512) (lf 130306155323595) (lf 130306155323595)) (node (lf 1085498367919390896) (lf 1071967774337515594) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 18143619768329) (lf 116561655791688) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170915) (lf 137998776467478) (lf 12148170915) (lf 12148170915)) (node (lf 8855378520966094717072) (lf 882806691430170636) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3293449)) (node (node (lf 990879889489084556) (lf 8855419042361449857082) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691405487) (lf 1130514568553513002) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305051) (lf 747680006213517334) (lf 15101305051) (lf 15101305051)) (lf 3293511))) (node (node (node (lf 13490135177) (lf 1144034161180262490) (lf 13490135177) (lf 13490135177)) (node (lf 125905692565637) (lf 136354744451162) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745223) (lf 828743704423596040) (lf 57730333745223) (lf 57730333745223)) (node (lf 130857387704486) (lf 882796793409601574) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 14027071633) (lf 1035913683316555804) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 81373255860236) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 882780298453483528) (lf 1695823) (lf 1695823)) (node (lf 140754200232120) (lf 1071964470836248644) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 101715631349909) (lf 139652205281406) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416606375) (lf 1130534358689366042) (lf 12416606375) (lf 12416606375)) (node (lf 121510599237829) (lf 675621312663830548) (lf 121510599237829) (lf 121510599237829)) (lf 3277077)) (node (node (lf 12819112095) (lf 8265123235300205346880) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028272) (lf 1130525564072607792) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913288357932668928030) (lf 972859988790263830) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919820304) (lf 8486484168583169130568) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 138001863196740) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738332016672) (lf 84669375234074) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 918828892453732493) (lf 837753100688637976) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879620745) (lf 1144040757645885542) (lf 11879620745) (lf 11879620745)) (node (lf 118760746287240) (lf 693629116385280008) (lf 118760746287240) (lf 118760746287240)) (node (lf 110620845065368920025317422) (lf 1071950177185366058) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136283283) (lf 1116998272247398444) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 1130485979774369812) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 972852293282758664) (lf 62127843434569) (lf 62127843434569)) (node (lf 1153061709118423230) (lf 936859780147445834) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 85232590957989897477251082) (lf 136355549446256) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515673) (lf 1130496975964553252) (lf 1515673) (lf 1515673)) (node (lf 14564368585) (lf 101165002440724) (lf 14564368585) (lf 14564368585)) (lf 3211559))) (node (node (node (lf 2483200005) (lf 1008892087498440732) (lf 2483200005) (lf 2483200005)) (node (lf 1335331) (lf 1117015866581188684) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 1130525565817438282) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345441441) (lf 882793494874718240) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1433745) (lf 136349643259928) (lf 1433745) (lf 1433745)) (node (lf 90068884478223274941366282) (lf 16845766704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982156300482) (lf 738665112659066888) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856913457) (lf 909834889216999492) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 1080958476085968940) (lf 1237015) (lf 1237015)) (node (lf 11879686289) (lf 1130491477466808342) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 7674539165976971395084) (lf 123709085556937) (lf 123709085556937)) (lf 3219847)) (node (node (lf 18143888187405) (lf 8043699252721969889338) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126004372998078618) (lf 137999849930790) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909840411) (lf 1071938082557460500) (lf 52232909840411) (lf 52232909840411)) (lf 3309887))) (node (node (node (lf 319495) (lf 136352327852096) (lf 319495) (lf 319495)) (node (lf 11611185315) (lf 136354878619750) (lf 11611185315) (lf 11611185315)) (node (lf 12027628456416746422278) (lf 5682227753418909384712) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 125909249589412) (lf 792723699068698660) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 5435957257) (lf 1026926278626246684) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292621) (lf 1130500272620437512) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 855785093397463048) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 118759604682840) (lf 2056419) (lf 2056419))) (node (node (lf 48930482233353) (lf 136352865091656) (lf 48930482233353) (lf 48930482233353)) (node (lf 1466515) (lf 1130494776270176282) (lf 1466515) (lf 1466515)) (node (lf 1745107) (lf 101164465848332) (lf 1745107) (lf 1745107)) (lf 3260685)) (node (node (lf 2214846491) (lf 125356808683578) (lf 2214846491) (lf 2214846491)) (node (lf 17114341567) (lf 1130525563669954602) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 882806692101259286) (lf 15101305045) (lf 15101305045)) (lf 3342667))) (node (node (node (lf 352267) (lf 16644866183) (lf 352267) (lf 352267)) (node (lf 10847144907794593103878) (lf 1080983764853407834) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 7674512142180183867400) (lf 57729796874309) (lf 57729796874309)) (node (lf 199018785882154) (lf 91266445000742) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 1812111379) (lf 136349911695388) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 87970325725196) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 882780300735184904) (lf 7449747535) (lf 7449747535)) (node (lf 2105595) (lf 936856481612562500) (lf 2105595) (lf 2105595))) (node (node (lf 101715631349897) (lf 1080983769416859738) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416508055) (lf 1130500274231050272) (lf 12416508055) (lf 12416508055)) (node (lf 990910679573217476) (lf 7674539170375017906196) (lf 990910679573217476) (lf 990910679573217476)) (lf 3277079)) (node (node (lf 14966579355) (lf 9371927879724791709760) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389089) (lf 16845832262) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321423) (lf 936831192845123606) (lf 15101321423) (lf 15101321423)) (lf 3162479))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 1035933474525855808) (lf 1318945) (lf 1318945)) (node (lf 141300197695665) (lf 16845832296) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114587355) (lf 720660607472500762) (lf 17114587355) (lf 17114587355))) (node (node (lf 81000833945388945089052676) (lf 136355549077616) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433767) (lf 1144050659827368032) (lf 1433767) (lf 1433767)) (node (lf 57730333810761) (lf 5903633718300100444168) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676909) (lf 972868785957175334) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 116560313548844) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 1130500272888872972) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 999873890375745544) (lf 7449731143) (lf 7449731143)) (node (lf 1941725) (lf 972888576092618822) (lf 1941725) (lf 1941725))) (node (node (lf 7969822190145161576584) (lf 1080987067951743072) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104465954128038) (lf 10737991712) (lf 104465954128038) (lf 104465954128038)) (node (lf 14564352151) (lf 720657308937617428) (lf 14564352151) (lf 14564352151)) (lf 3195163))) (node (node (node (lf 1597587) (lf 126452897726475) (lf 1597587) (lf 1597587)) (node (lf 106113677893777) (lf 1035937872572366920) (lf 106113677893777) (lf 106113677893777)) (node (lf 1017928978064244931) (lf 138001863475268) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 123710025179345) (lf 8781442900588476366880) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 385041) (lf 1116998270905221144) (lf 385041) (lf 385041)) (node (lf 96768164659336) (lf 1144046255204073578) (lf 96768164659336) (lf 96768164659336)) (node (lf 50032947060803) (lf 7231844327605877866504) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192058031) (lf 855780690921766960) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136316053) (lf 136353670332460) (lf 117110136316053) (lf 117110136316053)) (node (lf 11215908654132681342992) (lf 1130496974890811412) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750363153) (lf 666609715362562060) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249067201) (lf 1071971067906293840) (lf 17249067201) (lf 17249067201))) (node (node (lf 120407060603027) (lf 8265006138411358617658) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416622745) (lf 1130514568150859812) (lf 12416622745) (lf 12416622745)) (node (lf 15101272217) (lf 882786897804951572) (lf 15101272217) (lf 15101272217)) (lf 3162411))) (node (node (node (lf 11074084997) (lf 16644472967) (lf 11074084997) (lf 11074084997)) (node (lf 11476967587) (lf 1144050658485190732) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 1130525566220091472) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746396616225063072) (lf 87967910117408) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1433759) (lf 8486276978811053899804) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 16846143582) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 119860593516738) (lf 7969741112153366380552) (lf 119860593516738) (lf 119860593516738)) (node (lf 132507192107217) (lf 114361557975110) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1253527) (lf 1144050656337707052) (lf 1253527) (lf 1253527)) (node (lf 12953460881) (lf 138001058545686) (lf 12953460881) (lf 12953460881)) (node (lf 132505178579089) (lf 828752500785184780) (lf 132505178579089) (lf 132505178579089)) (lf 3318163)) (node (node (lf 121506572230805) (lf 9371864826031473524794) (lf 121506572230805) (lf 121506572230805)) (node (lf 69823216705583) (lf 137999850209318) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610379350171) (lf 720658408449245206) (lf 122610379350171) (lf 122610379350171)) (lf 3547567))) (node (node (node (lf 1122313) (lf 136353133158476) (lf 1122313) (lf 1122313)) (node (lf 12148121765) (lf 136355549708400) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 828739306377019400) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616103) (lf 936838887815823396) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10805715085) (lf 8486421093999130017820) (lf 10805715085) (lf 10805715085)) (node (lf 130303739076749) (lf 1130514566271811592) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 972878683709308936) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 104460584534078) (lf 1728691) (lf 1728691))) (node (node (lf 119307280507029) (lf 119860995981402) (lf 119307280507029) (lf 119307280507029)) (node (lf 101716973625493) (lf 1130511268944838682) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728707) (lf 936825693676290060) (lf 1728707) (lf 1728707)) (lf 3244303)) (node (node (lf 4228112411) (lf 1080966172667363386) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866543) (lf 1130507971886301232) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832738461) (lf 101165136936982) (lf 14832738461) (lf 14832738461)) (lf 3473755)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 53328528777233) (lf 1144019866924957760) (lf 53328528777233) (lf 53328528777233)) (node (lf 1153027620231119024) (lf 138001460543550) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9371954918371161129118) (lf 101165405093914) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 112711552868493) (lf 6862963498122637312024) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879637157) (lf 16644866154) (lf 11879637157) (lf 11879637157)) (node (lf 119311039013061) (lf 675614715594063880) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129856929895) (lf 909828291207708714) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7748434236364146507923) (lf 7527109346167288709164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 137998105100300) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 7969903241739952013320) (lf 16040730831) (lf 16040730831)) (node (lf 210015244632158) (lf 999913472794427462) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 50029725442067) (lf 16644866228) (lf 50029725442067) (lf 50029725442067)) (node (lf 104465551376534) (lf 114359947362336) (lf 104465551376534) (lf 104465551376534)) (node (lf 122060287918230) (lf 6493992585651732906004) (lf 122060287918230) (lf 122060287918230)) (lf 3178785))) (node (node (node (lf 872488965) (lf 918817895927611416) (lf 872488965) (lf 872488965)) (node (lf 123708011454609) (lf 1080973869248757832) (lf 123708011454609) (lf 123708011454609)) (node (lf 112713432342723) (lf 138003205521478) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025113761) (lf 972878685319921696) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 253959) (lf 1117012564556595224) (lf 253959) (lf 253959)) (node (lf 1400875) (lf 16845471756) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 720650714149552136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1144046262788341934) (lf 972874282441424944) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117110136283269) (lf 1117012565898772524) (lf 117110136283269) (lf 117110136283269)) (node (lf 11216124835161333661712) (lf 1130511268542185492) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901350691461298454544) (lf 6272568601973985820684) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17248952545)) (node (node (lf 981886983952629915) (lf 8043681238323460374586) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711688377) (lf 1130534359360454692) (lf 16711688377) (lf 16711688377)) (node (lf 123709622493385) (lf 999880487445512212) (lf 123709622493385) (lf 123709622493385)) (lf 3178801))) (node (node (node (lf 13221601413) (lf 102261695397899) (lf 13221601413) (lf 13221601413)) (node (lf 12013854883) (lf 136354475966560) (lf 12013854883) (lf 12013854883)) (node (lf 7822338331541218279556) (lf 130856380121176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 936836690403262496) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187857) (lf 7379535384781250838556) (lf 1187857) (lf 1187857)) (node (lf 102266259726498) (lf 1130485978969063432) (lf 102266259726498) (lf 102266259726498)) (node (lf 42336231399437) (lf 765686708141637640) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419117745) (lf 130854232637510) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 18143619768341) (lf 125357211942976) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827497320592) (lf 1130514567211335702) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353681) (lf 765688907164893196) (lf 132506252353681) (lf 132506252353681)) (lf 3211529)) (node (node (lf 121506840682637) (lf 1026940574290886714) (lf 121506840682637) (lf 121506840682637)) (node (lf 11732696719620923834398) (lf 1130507971483648042) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 9224371956933029675162) (lf 6272631657866327261206) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211591))) (node (node (node (lf 9740205143287027277830) (lf 16644735111) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15369412773) (lf 8855446081551400173658) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852103) (lf 5682263782215928414216) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857387704486) (lf 1071957877524906022) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 11879456905) (lf 1026943870812553244) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693858444) (lf 9127657480) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132620) (lf 855758700689211400) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17181909176) (lf 972885277557702724) (lf 17181909176) (lf 17181909176))) (node (node (lf 101715094462601) (lf 14228553834) (lf 101715094462601) (lf 101715094462601)) (node (lf 99517749035156) (lf 1130522264061280282) (lf 99517749035156) (lf 99517749035156)) (node (lf 119311307530437) (lf 1071933684510949388) (lf 119311307530437) (lf 119311307530437)) (lf 3178773)) (node (node (lf 6375858207) (lf 8265060184905422045248) (lf 6375858207) (lf 6375858207)) (node (lf 9371810785588751483038) (lf 1130514568956166192) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825364451407) (lf 8191237156723686408214) (lf 69825364451407) (lf 69825364451407)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 53330676293657) (lf 1117004871196311624) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 1130525565012131902) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 882790194058133530) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 774704907479523460) (lf 7527109335172172431384) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879637129) (lf 139654621593726) (lf 11879637129) (lf 11879637129)) (node (lf 118761216090308) (lf 5903651732698609958920) (lf 118761216090308) (lf 118761216090308)) (node (lf 69826572574799) (lf 936842186350706730) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108257235091) (lf 9371783753541599313964) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 1130525561656688652) (lf 16040452263) (lf 16040452263)) (node (lf 1071978771065200842) (lf 936823496263729160) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 140203773386943) (lf 118754235842630) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 50031738707987) (lf 131953475846250) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622837) (lf 137999447556128) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 765693307493105684) (lf 1777753) (lf 1777753)) (lf 3195173))) (node (node (node (lf 1409392645) (lf 1080947482513244184) (lf 1409392645) (lf 1409392645)) (node (lf 8265006124671624773776) (lf 9372026963314640552008) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840311491) (lf 114362765934666) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890896033) (lf 882793492593016864) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 81605370723245044590002182) (lf 125354526982168) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831894059) (lf 16845668388) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813212455107) (lf 828752500516749320) (lf 113813212455107) (lf 113813212455107)) (node (lf 1144045712428351662) (lf 909831590682116158) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7822230218758660702340) (lf 1035922479409578028) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174686383) (lf 1130525562193559572) (lf 16174686383) (lf 16174686383)) (node (lf 123709085573321) (lf 675616916899020812) (lf 123709085573321) (lf 123709085573321)) (lf 3162371)) (node (node (lf 18143888236565) (lf 900822187169611834) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 138001058676774) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930329) (lf 936830093333495828) (lf 136904298930329) (lf 136904298930329)) (lf 3309873))) (node (node (node (lf 1105927) (lf 981890277923356679) (lf 1105927) (lf 1105927)) (node (lf 8338730055520019054755) (lf 139653279285374) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167501956) (lf 138004682096744) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 125909316706469) (lf 828755800930730020) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5435957261) (lf 9371783744745506291740) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 1130493675550572552) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 792708305905909768) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445818464107209818288) (lf 972891881070067792) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 48929945346057) (lf 1008916279774150728) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148170899) (lf 1130534358420930582) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966672) (lf 101164465569804) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3178765)) (node (node (lf 990878240020267148) (lf 1117012566838296634) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691405471) (lf 114360618450986) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853205) (lf 747680008495218710) (lf 14832853205) (lf 14832853205)) (lf 3342663))) (node (node (node (lf 7379382255801213173892) (lf 1035951068658057312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125906229436549) (lf 1035947768177016922) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964745) (lf 7231790284410349322248) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454243913) (lf 909818389160575014) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14027202705) (lf 8855473069064303984668) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 1130484879725854732) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 7674728314962298044424) (lf 5436465227) (lf 5436465227)) (node (lf 2089211) (lf 909834883848290372) (lf 2089211) (lf 2089211))) (node (node (lf 119307817394325) (lf 125358956773466) (lf 119307817394325) (lf 119307817394325)) (node (lf 12416606359) (lf 1130493677161185312) (lf 12416606359) (lf 12416606359)) (node (lf 121510599237781) (lf 7674521155976508391444) (lf 121510599237781) (lf 121510599237781)) (lf 3162391)) (node (node (lf 14966595743) (lf 8486484164185122619456) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028256) (lf 138000521297968) (lf 175926223028256) (lf 175926223028256)) (node (lf 12913288357382577569822) (lf 999881586957139990) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 87046201075363972919787536) (lf 1117012567777820744) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 1130517868833275972) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401054597152) (lf 828752502127362080) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 918828892453707908) (lf 8855274908481676066840) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416491657) (lf 1117024664419172454) (lf 12416491657) (lf 12416491657)) (node (lf 972891882211803272) (lf 6051252706886319079432) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 110621361578709332567638062) (lf 101166881488944) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 99516339658901) (lf 8043699245025388494892) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416605713) (lf 1130488178797658132) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 8781623031379431981064) (lf 53331750395977) (lf 53331750395977)) (node (lf 1148555359906676926) (lf 972888577166475338) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 85232590957989897410068490) (lf 139654621200510) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2039993) (lf 1130500274499485732) (lf 2039993) (lf 2039993)) (node (lf 16711885013) (lf 936849887495585812) (lf 16711885013) (lf 16711885013)) (lf 3227943))) (node (node (node (lf 4630683653) (lf 1035913685262712860) (lf 4630683653) (lf 4630683653)) (node (lf 2617548835) (lf 136354744336460) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 138002266128458) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345375905) (lf 8781532972581023940640) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1695889) (lf 1117024659184680984) (lf 1695889) (lf 1695889)) (node (lf 90068884532267570048622602) (lf 16845881406) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 981897982156300482) (lf 828753600028393480) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856716849) (lf 936856486981271620) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256524826167014998022) (lf 136350985437228) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16174686381) (lf 1130493676490096662) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579145) (lf 828750301761896460) (lf 132505178579145) (lf 132505178579145)) (lf 3227907)) (node (node (lf 88521223397525) (lf 8265060181606887161914) (lf 88521223397525) (lf 88521223397525)) (node (lf 1126004372998013082) (lf 1130514568285077542) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 190221820584010) (lf 828747003898052630) (lf 190221820584010) (lf 190221820584010)) (lf 3350935))) (node (node (node (lf 581639) (lf 1144019866924613643) (lf 581639) (lf 581639)) (node (lf 12148056227) (lf 1144040763417411686) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 5903588682303826657288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062975421309026468) (lf 936849888569327652) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 3288604689) (lf 864776897476165660) (lf 3288604689) (lf 3288604689)) (node (lf 95119232770189) (lf 138001058430984) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 882806691161735176) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056403) (lf 130854232637544) (lf 2056403) (lf 2056403))) (node (node (lf 10330573015638421438472) (lf 116561924227148) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12550824099) (lf 1130496975293464602) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 882782497476739084) (lf 14698586323) (lf 14698586323)) (lf 3293453)) (node (node (lf 2214846487) (lf 136354744188986) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117039) (lf 138000118644778) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101305037) (lf 101165136658454) (lf 15101305037) (lf 15101305037)) (lf 3178833))) (node (node (node (lf 614411) (lf 126450951569419) (lf 614411) (lf 614411)) (node (lf 1324114368157466630) (lf 1144034160576118874) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535120437257) (lf 7969660047360073564168) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177957) (lf 909818391173873702) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812127763) (lf 1144000075715657756) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 1130491476795719692) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 8781532959386884407304) (lf 5302214727) (lf 5302214727)) (node (lf 2056429) (lf 8191327254005001420868) (lf 2056429) (lf 2056429))) (node (node (lf 119307817394313) (lf 136354073051226) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819259559) (lf 12349341728) (lf 12819259559) (lf 12819259559)) (node (lf 990910679573217428) (lf 6051252713483388846100) (lf 990910679573217428) (lf 990910679573217428)) (lf 3293463)) (node (node (lf 12819095703) (lf 1026943873228472384) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 138002266783818) (lf 106115691323553) (lf 106115691323553)) (node (lf 17114603743) (lf 972859989864153110) (lf 17114603743) (lf 17114603743)) (lf 3244399))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 53328528793629) (lf 8855473088855513284672) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197695649) (lf 15973417070) (lf 141300197695649) (lf 141300197695649)) (node (lf 14967070879) (lf 7674566195271317061658) (lf 14967070879) (lf 14967070879))) (node (node (lf 81000834017446539126980612) (lf 1144046255204073479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1892519) (lf 126459138883686) (lf 1892519) (lf 1892519)) (node (lf 48933703852041) (lf 6124994647185017716744) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906480301) (lf 1071947978162110502) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 136351522848812) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 138001058463756) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 74773770584072) (lf 7449862223) (lf 7449862223)) (node (lf 140754267504860) (lf 111057654333510) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1269787) (lf 136354475704416) (lf 1269787) (lf 1269787)) (node (lf 104465954128022) (lf 137999447277600) (lf 104465954128022) (lf 104465954128022)) (node (lf 14967054487) (lf 7674566191972782178324) (lf 14967054487) (lf 14967054487)) (lf 3244315))) (node (node (node (lf 1597603) (lf 131950455947275) (lf 1597603) (lf 1597603)) (node (lf 123705863938193) (lf 8855473093253559795784) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 1130534361507938372) (lf 1613893) (lf 1613893)) (node (lf 141302345490649) (lf 882806692772347936) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 647185) (lf 1117004867975086104) (lf 647185) (lf 647185)) (node (lf 101166211170440) (lf 139654620758122) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829979623499) (lf 720650711867850760) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203907735759) (lf 7674728336952530599984) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516339626117) (lf 1026940573351362604) (lf 99516339626117) (lf 99516339626117)) (node (lf 11216124826914795126800) (lf 1130500273425743892) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553310987325458780586000) (lf 666609717644263436) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249018097) (lf 999917871512141912) (lf 17249018097) (lf 17249018097))) (node (node (lf 120409073885339) (lf 864793390150582330) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622837) (lf 1130517866685792292) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 909808493555925012) (lf 16711885001) (lf 16711885001)) (lf 3195179))) (node (node (node (lf 13221568645) (lf 864793387331960839) (lf 13221568645) (lf 13221568645)) (node (lf 12013838499) (lf 125358957035610) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 138002668781648) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 1071944679626948640) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695903) (lf 8855211860285916020764) (lf 1695903) (lf 1695903)) (node (lf 95669055742114) (lf 16846274670) (lf 95669055742114) (lf 95669055742114)) (node (lf 1679437) (lf 747672311913824264) (lf 1679437) (lf 1679437)) (node (lf 141303419363537) (lf 118759604551750) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1237139) (lf 102266661847098) (lf 1237139) (lf 1237139)) (node (lf 16174817457) (lf 1130507970141470742) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353737) (lf 738667309400621068) (lf 132506252353737) (lf 132506252353737)) (lf 3350935)) (node (node (lf 121506572230797) (lf 981901279482298426) (lf 121506572230797) (lf 121506572230797)) (node (lf 69823216705567) (lf 1130534359494672422) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245066907) (lf 7674566193072293806102) (lf 122610245066907) (lf 122610245066907)) (lf 3178821))) (node (node (node (lf 9739988966106397196292) (lf 15302557831) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611185285) (lf 1144046260975550576) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964805) (lf 630578719320277000) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273252903) (lf 999889283538534436) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879456909) (lf 1117004868243521564) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693907620) (lf 1130517864806744072) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121509793800333) (lf 999900281473581064) (lf 121509793800333) (lf 121509793800333)) (node (lf 137454121795762) (lf 936853183077679166) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 88520954929289) (lf 123159530864736) (lf 88520954929289) (lf 88520954929289)) (node (lf 101167217918116) (lf 137999044624410) (lf 101167217918116) (lf 101167217918116)) (node (lf 1728659) (lf 972854491232124940) (lf 1728659) (lf 1728659)) (lf 3260687)) (node (node (lf 6375596059) (lf 136351924961338) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866527) (lf 1130511270421233712) (lf 140200551866527) (lf 140200551866527)) (node (lf 8265136760400524181660) (lf 1071957876451164182) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3211615)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 53330676293661) (lf 9372026958916594040896) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231119008) (lf 1130514569895690302) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843297) (lf 909828290133966874) (lf 1843297) (lf 1843297))) (node (node (lf 112710479093893) (lf 1116987275788779544) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416508069) (lf 139653278580842) (lf 12416508069) (lf 12416508069)) (node (lf 114912455598217) (lf 7674521149379438624776) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574827) (lf 936849888971980842) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1220629) (lf 8043618180232095678508) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 1130514566540247052) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 909801898499457032) (lf 14966972619) (lf 14966972619)) (node (lf 210015244632126) (lf 114356189265990) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 50031738724379) (lf 139653279023230) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 1130517866417356832) (lf 12953526453) (lf 12953526453)) (node (lf 14497235094) (lf 747678906701889556) (lf 14497235094) (lf 14497235094)) (lf 3244321))) (node (node (node (lf 1409359877) (lf 116558434197528) (lf 1409359877) (lf 1409359877)) (node (lf 7084274890716363292816) (lf 136352864485448) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 117111478853827) (lf 138003608223814) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345490593) (lf 999900283084193824) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 385055) (lf 9371927857734559154200) (lf 385055) (lf 385055)) (node (lf 58827026571307) (lf 16845553686) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291179273090748661770) (lf 8781370829800298774536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317645164718) (lf 96764003139632) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 6641530511650192507012) (lf 8486511174787770613804) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 137998641971220) (lf 11879702701) (lf 11879702701)) (node (lf 114912858317001) (lf 6493929530858903093260) (lf 114912858317001) (lf 114912858317001)) (lf 17248952513)) (node (node (lf 981886983818403986) (lf 8265042167208377647162) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136902151184537) (lf 1130496976098770982) (lf 136902151184537) (lf 136902151184537)) (node (lf 136904298930389) (lf 81370840350740) (lf 136904298930389) (lf 136904298930389)) (lf 3211569))) (node (node (node (lf 11074183301) (lf 1080966172666970119) (lf 11074183301) (lf 11074183301)) (node (lf 15235080355) (lf 15302557802) (lf 15235080355) (lf 15235080355)) (node (lf 8412634141899923931268) (lf 1130534362850115672) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 8781587015776552484896) (lf 15504007331) (lf 15504007331))) (node (node (lf 1140957193) (lf 7527109337371195686940) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 1130488177992351752) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 7674611221371986198536) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011731837136) (lf 936859785516154954) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 13745439023113) (lf 105565196730432) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482931) (lf 1130517865746268182) (lf 1482931) (lf 1482931)) (node (lf 8855446076609906966728) (lf 7453250294686092181516) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3227913)) (node (node (lf 720662262378037388) (lf 8486484160886587736122) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11732696719070832476190) (lf 1130511270018580522) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9224362949183415074970) (lf 6493992586751244533782) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227975))) (node (node (node (lf 13490004101) (lf 1008926172358901850) (lf 13490004101) (lf 13490004101)) (node (lf 15369281669) (lf 1117015867520712794) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874311) (lf 5903624711100845686792) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503999142) (lf 882796791127900198) (lf 15503999142) (lf 15503999142))) (node (node (lf 14026940553) (lf 1117015863359963164) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 137997836943368) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 7674701293364533772296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140754200232120) (lf 999906875724578884) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 119307280507017) (lf 131955623886960) (lf 119307280507017) (lf 119307280507017)) (node (lf 101167217803412) (lf 1130525562596212762) (lf 101167217803412) (lf 101167217803412)) (node (lf 119311307530389) (lf 6124994653782087483412) (lf 119311307530389) (lf 119311307530389)) (lf 3195157)) (node (node (lf 10805829787) (lf 1117004870659440704) (lf 10805829787) (lf 10805829787)) (node (lf 1581121) (lf 1130517867491098672) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 882787997316579350) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 87045020344130017658339344) (lf 125358554284104) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4765294659) (lf 138001460822078) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315920) (lf 936833390257684506) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 918820095555379332) (lf 8043618169236979400728) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416508041) (lf 1080990361923174502) (lf 12416508041) (lf 12416508041)) (node (lf 972891882211803272) (lf 828747002958528520) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 69826438324327) (lf 93465468256298) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 99516339626131) (lf 1026926279699988524) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 137998105378828) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 8781587002582412951560) (lf 1712209) (lf 1712209)) (node (lf 1153061709118554334) (lf 122052770775110) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 85231410240267290920763402) (lf 16644472938) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581241) (lf 1130534359092019232) (lf 1581241) (lf 1581241)) (node (lf 53332287234073) (lf 792714902975676436) (lf 53332287234073) (lf 53332287234073)) (lf 3309861))) (node (node (node (lf 2483134469) (lf 136349643497496) (lf 2483134469) (lf 2483134469)) (node (lf 8265006124671624741008) (lf 125358554316876) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125908377182403) (lf 1130517869235929162) (lf 125908377182403) (lf 125908377182403)) (node (lf 141302345441489) (lf 7674728328156437577760) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1187975) (lf 136354743910424) (lf 1187975) (lf 1187975)) (node (lf 58827831861283) (lf 16845684774) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410416455883) (lf 738665110377365512) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 104465953521726) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957683957892) (lf 8855473077860397006892) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607919) (lf 1130534358286712852) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178595529) (lf 828747003226963980) (lf 132505178595529) (lf 132505178595529)) (lf 3187075)) (node (node (lf 18143888236557) (lf 8855337977568157040698) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 1130507971215212582) (lf 105015911211163) (lf 105015911211163)) (node (lf 9150593986187708924056) (lf 972858890352525332) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3244351))) (node (node (node (lf 73735) (lf 1035933476472012864) (lf 73735) (lf 73735)) (node (lf 1351717) (lf 126458065141862) (lf 1351717) (lf 1351717)) (node (lf 56629748359235) (lf 5460866824533992112136) (lf 56629748359235) (lf 56629748359235)) (node (lf 129757741859012) (lf 7231889378995314442276) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 2214731785) (lf 7379562406379015110684) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 1130494775062216712) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 7969786148149640167432) (lf 121509793849541) (lf 121509793849541)) (node (lf 1153054011731607728) (lf 114361558171728) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 18143619751945) (lf 125357748813896) (lf 18143619751945) (lf 18143619751945)) (node (lf 1532083) (lf 1130491477735243802) (lf 1532083) (lf 1532083)) (node (lf 8855446076609906933904) (lf 909828289194442764) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3195149)) (node (node (lf 990879889489035404) (lf 9371927876426256826426) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12953575599) (lf 1130517867088445482) (lf 12953575599) (lf 12953575599)) (node (lf 14832853197) (lf 6494019608349008805910) (lf 14832853197) (lf 14832853197)) (lf 3195211))) (node (node (node (lf 106507) (lf 1080987064931844192) (lf 106507) (lf 106507)) (node (lf 8412526040113556504708) (lf 8855473103149164445786) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 666607516339306504) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076604459) (lf 936839987327451174) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1204243) (lf 9371981903129110954012) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 1130485979237498892) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 7969876220142187741192) (lf 5436465223) (lf 5436465223)) (node (lf 2056411) (lf 7969930296323065118788) (lf 2056411) (lf 2056411))) (node (node (lf 119307280490633) (lf 1035947773143072858) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819308711) (lf 1130494776672829472) (lf 12819308711) (lf 12819308711)) (node (lf 119311307415701) (lf 675621314945531924) (lf 119311307415701) (lf 119311307415701)) (lf 3211543)) (node (node (lf 10671579287) (lf 8855419045659984740416) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 1130534360165761072) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321435) (lf 82470351978518) (lf 15101321435) (lf 15101321435)) (lf 3391851)))) (node (node (node (node (lf 1335431) (lf 83571943604235) (lf 1335431) (lf 1335431)) (node (lf 106113677910173) (lf 1117015866312753224) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161584323) (lf 1130522266879852612) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212121) (lf 7231916398394055458848) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 139275) (lf 1116994972370288664) (lf 139275) (lf 139275)) (node (lf 12416589961) (lf 9372026979807314968678) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 6125039683181291503624) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332299202606) (lf 909828291610361904) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117108525703317) (lf 8265060173910305767468) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446957) (lf 1130491477332590612) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 999873891047030792) (lf 62127843418185) (lf 62127843418185)) (node (lf 17249067257) (lf 1071967769371410506) (lf 17249067257) (lf 17249067257))) (node (node (lf 102815008792731) (lf 7379562422871689527354) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 138001058660388) (lf 12953526453) (lf 12953526453)) (node (lf 14564368537) (lf 972878684514615316) (lf 14564368537) (lf 14564368537)) (lf 3260711))) (node (node (node (lf 4630814725) (lf 837764092583575559) (lf 4630814725) (lf 4630814725)) (node (lf 2885984291) (lf 8855473095452583051340) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 1130534361910591562) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397716005191888) (lf 936836688792567840) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1302663) (lf 1144050654995529752) (lf 1302663) (lf 1302663)) (node (lf 90068884532267569981440010) (lf 2056262) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113263389532354) (lf 7231871349203642138632) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129454063665) (lf 107764488405060) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256524826167014998022) (lf 1144008871808679980) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106114751766673) (lf 1130494776001740822) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724066449) (lf 7231844329804901122060) (lf 114912724066449) (lf 114912724066449)) (lf 3252619)) (node (node (lf 88521223397517) (lf 8486421110491804434490) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126002723126591642) (lf 1130517866820010022) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1558297154224209946) (lf 6125039690877872898070) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408193))) (node (node (node (lf 1122439) (lf 116561655423048) (lf 1122439) (lf 1122439)) (node (lf 15369281699) (lf 131955623329898) (lf 15369281699) (lf 15369281699)) (node (lf 12027736546106405347334) (lf 6051162634893771505672) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 129757741613220) (lf 101166076461092) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 5436088337) (lf 1116998271173656604) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 1130507969201946632) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 101164197134344) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056371) (lf 882809985267433534) (lf 2056371) (lf 2056371))) (node (node (lf 88520954929301) (lf 125358017249356) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824083) (lf 1130500273828397082) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 7674728317161321299980) (lf 14295916739) (lf 14295916739)) (lf 3326221)) (node (node (lf 4228128799) (lf 1035930175990972474) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117023) (lf 130853293113386) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101304989) (lf 936849887629803542) (lf 15101304989) (lf 15101304989)) (lf 3244369))) (node (node (node (lf 1155085) (lf 1080990361923141643) (lf 1155085) (lf 1155085)) (node (lf 1324114368627269638) (lf 9372026973210245202010) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57730333745221) (lf 8191020976244990836744) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177933) (lf 8781559997477323096102) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 1117024659453116444) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 1130493675819008012) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 909801896486158344) (lf 6375989323) (lf 6375989323)) (node (lf 2056413) (lf 972885278631592004) (lf 2056413) (lf 2056413))) (node (node (lf 119309428072601) (lf 125359359426656) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819259543) (lf 138001058627616) (lf 12819259543) (lf 12819259543)) (node (lf 972894631594852500) (lf 6125039689778361270292) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326231)) (node (node (lf 14966579351) (lf 1117015865775882304) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744817) (lf 13960151120) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321375) (lf 999881587628425238) (lf 15101321375) (lf 15101321375)) (lf 3285391))))) (node (node (node (node (node (lf 286731) (lf 3539313) (lf 286731) (lf 286731)) (node (lf 35736342732825) (lf 1080969471202246720) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197630113) (lf 138004682702958) (lf 141300197630113) (lf 141300197630113)) (node (lf 17114587343) (lf 828752501724708890) (lf 17114587343) (lf 17114587343))) (node (node (lf 81000834017453136398098442) (lf 1026906487148216344) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15503515811) (lf 1080990369707851878) (lf 15503515811) (lf 15503515811)) (node (lf 57729796874249) (lf 828744803935240200) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080994217999302828) (lf 828759099868315690) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12013756563) (lf 7084387488397454164012) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 1130507969470382092) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 1071931485487415304) (lf 14027448523) (lf 14027448523)) (node (lf 2089087) (lf 1071967769371164742) (lf 2089087) (lf 2089087))) (node (node (lf 50029859676187) (lf 15302295658) (lf 50029859676187) (lf 50029859676187)) (node (lf 101167016493206) (lf 111061412429856) (lf 101167016493206) (lf 101167016493206)) (node (lf 14967005335) (lf 720657311219318804) (lf 14967005335) (lf 14967005335)) (lf 3277083))) (node (node (node (lf 873787397950718084) (lf 16644104203) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123708011454621) (lf 1117019164847685704) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953832472922519257092) (lf 138002265882694) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025179297) (lf 101165807747104) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 253963) (lf 125358553890840) (lf 253963) (lf 253963)) (node (lf 101166882275464) (lf 1144050660901109872) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829979639883) (lf 7674566185375712411656) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203907735727) (lf 882802290967740464) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108525670533) (lf 8486484153190006341676) (lf 117108525670533) (lf 117108525670533)) (node (lf 91882494649641645491191824) (lf 138001058529300) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553901283135817486237712) (lf 5903633720499123699724) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17249018081) (lf 1071975465952804952) (lf 17249018081) (lf 17249018081))) (node (node (lf 837756402579759250) (lf 8855301948771138011194) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136901614280857) (lf 1130525563267301412) (lf 136901614280857) (lf 136901614280857)) (node (lf 14564270233) (lf 936830091722801172) (lf 14564270233) (lf 14564270233)) (lf 3244331))) (node (node (node (lf 10000375941) (lf 981886982408585274) (lf 10000375941) (lf 10000375941)) (node (lf 15235063971) (lf 136354073313370) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 1130534362313244752) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 7674755349754201849888) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695919) (lf 136351522717724) (lf 1695919) (lf 1695919)) (node (lf 102266259734699) (lf 1130480481410842632) (lf 102266259734699) (lf 102266259734699)) (node (lf 44535388921925) (lf 6494019600652427411464) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507191877809) (lf 122058139484230) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302679) (lf 136351925567546) (lf 1302679) (lf 1302679)) (node (lf 16174686353) (lf 1130511268676403222) (lf 16174686353) (lf 16174686353)) (node (lf 123709085524113) (lf 747674508655378444) (lf 123709085524113) (lf 123709085524113)) (lf 3514795)) (node (node (lf 88521223348365) (lf 136353670447162) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732417495893935505438) (lf 1130500274902138922) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245001371) (lf 720658410730946582) (lf 122610245001371) (lf 122610245001371)) (lf 3227973))) (node (node (node (lf 79791760533807327459983364) (lf 126458065379430) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15369347237) (lf 139654621462654) (lf 15369347237) (lf 15369347237)) (node (lf 57729259987013) (lf 7969624018563054534664) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029808136231) (lf 90166933372964) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14026940557) (lf 8486484144393913319452) (lf 14026940557) (lf 14026940557)) (node (lf 1062946280693907596) (lf 1130522262853320712) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886822541) (lf 101164197412872) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303956054201) (lf 909834881834991684) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 101715631349911) (lf 15302557876) (lf 101715631349911) (lf 101715631349911)) (node (lf 101167217918100) (lf 1130514567479771162) (lf 101167217918100) (lf 101167217918100)) (node (lf 14698569923) (lf 76972793839628) (lf 14698569923) (lf 14698569923)) (lf 3293455)) (node (node (lf 4228112407) (lf 1144016568390074426) (lf 4228112407) (lf 4228112407)) (node (lf 17114325167) (lf 138000521019440) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 882787995034877974) (lf 1826911) (lf 1826911)) (lf 3277151)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 35736342700049) (lf 954875284610973768) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620231053472) (lf 1130517868430622782) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 53332690018337) (lf 999900282681540634) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 112711552835717) (lf 116560313384984) (lf 112711552835717) (lf 112711552835717)) (node (lf 11208532105) (lf 136355549839472) (lf 11208532105) (lf 11208532105)) (node (lf 119310502109321) (lf 7969669054559328321544) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856929871) (lf 101166479114282) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10182728842672787832836) (lf 8486340038001930223660) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16040452267) (lf 114358605185036) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 7969930263337716285448) (lf 16040714443) (lf 16040714443)) (node (lf 141304358887615) (lf 1071971067906097222) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 50029859659795) (lf 126455917658214) (lf 50029859659795) (lf 50029859659795)) (node (lf 1515701) (lf 1130525562998865952) (lf 1515701) (lf 1515701)) (node (lf 14899937430) (lf 747678908983590932) (lf 14899937430) (lf 14899937430)) (lf 3277089))) (node (node (node (lf 2483101701) (lf 1008889888475185176) (lf 2483101701) (lf 2483101701)) (node (lf 8264866511433774596240) (lf 1144024264971468872) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125907571876035) (lf 16845176902) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709890961617) (lf 101165808025632) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 647199) (lf 1026943870544117784) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 16845586458) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385855918090) (lf 6272631650169745866760) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1144046262788145326) (lf 1071953475720249392) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 7822122132367603810436) (lf 125355869159468) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849709) (lf 1130514567077117972) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085573325) (lf 828744804203675660) (lf 123709085573325) (lf 123709085573325)) (lf 17248821441)) (node (node (lf 981886983952621714) (lf 1026930678686089274) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622809) (lf 1130500274633703462) (lf 16711622809) (lf 16711622809)) (node (lf 123709622493337) (lf 1071938082557181972) (lf 123709622493337) (lf 123709622493337)) (lf 3244337))) (node (node (node (lf 13221666949) (lf 1144016568994218042) (lf 13221666949) (lf 13221666949)) (node (lf 12013887651) (lf 131956697890928) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 138003608305758) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1035953273856082082) (lf 8781623044573571514400) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 2214731789) (lf 8043618171436002656284) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 87970057289736) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 765686710423339016) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153054011731837104) (lf 111063023288394) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 48929945346069) (lf 136352328220736) (lf 48929945346069) (lf 48929945346069)) (node (lf 12550840499) (lf 1130525562327777302) (lf 12550840499) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 792710504929165324) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3260681)) (node (node (lf 990879889489084564) (lf 981886980462428218) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953575611) (lf 138000118366250) (lf 12953575611) (lf 12953575611)) (node (lf 9224371956382669815962) (lf 828752501456273430) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260743))) (node (node (node (lf 13490069641) (lf 1035947770123173978) (lf 13490069641) (lf 13490069641)) (node (lf 125906229502117) (lf 9371954915616207143002) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 6124985639985762959368) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973802150) (lf 7674728331454972461094) (lf 15973802150) (lf 15973802150))) (node (node (lf 11879587985) (lf 136354743943196) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 1130534357481406472) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898083468) (lf 855758702970912776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16711876792) (lf 107759119417412) (lf 16711876792) (lf 16711876792))) (node (node (lf 88520954912905) (lf 16644735156) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819308723) (lf 137999044902938) (lf 12819308723) (lf 12819308723)) (node (lf 117112149942421) (lf 828744804740546580) (lf 117112149942421) (lf 117112149942421)) (lf 3227925)) (node (node (lf 10805829783) (lf 125358554218560) (lf 10805829783) (lf 10805829783)) (node (lf 35738356162593) (lf 1130522265537675312) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658228184424664121374) (lf 936831191234428950) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 136353670561864) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 1130534361105285182) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457250336) (lf 972862187813519386) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 918828891648401540) (lf 8264979098121896673304) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416589989) (lf 136354877751398) (lf 12416589989) (lf 12416589989)) (node (lf 114362699776136) (lf 693629114103578632) (lf 114362699776136) (lf 114362699776136)) (node (lf 69826438324303) (lf 936842187961401386) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117108525670547) (lf 864785693569187884) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 1130534357749841932) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412361) (lf 8191327221019652587528) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153061709118554302) (lf 130849266532422) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 85232590831888008332066826) (lf 139650057355370) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526425) (lf 1130494776941264932) (lf 12953526425) (lf 12953526425)) (node (lf 15101272277) (lf 792714905257377812) (lf 15101272277) (lf 15101272277)) (lf 3162407))) (node (node (node (lf 4630618117) (lf 864776894657298439) (lf 4630618117) (lf 4630618117)) (node (lf 8265006124671490523280) (lf 136353670594636) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 117111747322053) (lf 1130522267282505802) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709622460577) (lf 8191237162221244547104) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1302673) (lf 8855473066865280729112) (lf 1302673) (lf 1302673)) (node (lf 90067113590792198824411146) (lf 16845717546) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416439491) (lf 7969732104954111623176) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856913489) (lf 107764488126532) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957885309060) (lf 9371981911925203976236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953460909) (lf 1130488178931875862) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353743) (lf 693631313126834188) (lf 132506252353743) (lf 132506252353743)) (lf 3195139)) (node (node (lf 15944730714125) (lf 9371846811632964010042) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004372998078634) (lf 1130511269750145062) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1794139) (lf 999880488116797460) (lf 1794139) (lf 1794139)) (lf 3277119))) (node (node (node (lf 188423) (lf 1080969471201902599) (lf 188423) (lf 188423)) (node (lf 1315075282931302404) (lf 1080990368634110054) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 56630151028807) (lf 5534653800828964536328) (lf 56630151028807) (lf 56630151028807)) (node (lf 129757741858980) (lf 765702101304426532) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 3288473609) (lf 8043645193033766928412) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 1130496974085505032) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 792708308187611144) (lf 130305886871749) (lf 130305886871749)) (node (lf 1153054011597390000) (lf 1071971072872398928) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 48929945329673) (lf 109963243241544) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466531) (lf 1130493676758532122) (lf 1466531) (lf 1466531)) (node (lf 8855446076609772716176) (lf 936849886958714892) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3244301)) (node (node (lf 1302559) (lf 9371954898024021098554) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 1130522265135022122) (lf 12953575583) (lf 12953575583)) (node (lf 14832853149) (lf 828755799991205910) (lf 14832853149) (lf 14832853149)) (lf 3293515))) (node (node (node (lf 221195) (lf 136354475335776) (lf 221195) (lf 221195)) (node (lf 1324083581831888902) (lf 9371981937213971415130) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 48933703852101) (lf 7453151213295266594824) (lf 48933703852101) (lf 48933703852101)) (node (lf 199018987479114) (lf 972868784883286054) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 1543675923) (lf 1080949679992946716) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 1130488178260787212) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 8191237149027105013768) (lf 6376005711) (lf 6376005711)) (node (lf 2056379) (lf 8191291225207982391364) (lf 2056379) (lf 2056379))) (node (node (lf 119309428007061) (lf 119858847891546) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819308695) (lf 1130496975696117792) (lf 12819308695) (lf 12819308695)) (node (lf 121510330671253) (lf 828747003763834900) (lf 121510330671253) (lf 121510330671253)) (lf 3227927)) (node (node (lf 12819095707) (lf 1117012567240949824) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 138001461477438) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862875) (lf 8191291199919214952470) (lf 140202833862875) (lf 140202833862875)) (lf 3457387)))) (node (node (node (node (lf 1597575) (lf 112159246352395) (lf 1597575) (lf 1597575)) (node (lf 123705863954589) (lf 125357748207688) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235326147) (lf 1130525565414785092) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212113) (lf 7674638256163890004000) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 139271) (lf 8043645190834743672856) (lf 139271) (lf 139271)) (node (lf 828759099600830600) (lf 1144050660230021222) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 50033081294923) (lf 6493974564656153624584) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203907735783) (lf 101166881767472) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516071190661) (lf 1117004869317263404) (lf 99516071190661) (lf 99516071190661)) (node (lf 62125695672337) (lf 1130493676355878932) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192781) (lf 1071931485487693832) (lf 62128917192781) (lf 62128917192781)) (node (lf 17249067249) (lf 972891875701358672) (lf 17249067249) (lf 17249067249))) (node (node (lf 120407194837147) (lf 7527136375461634375738) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115288703129) (lf 1130507971080994852) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272265) (lf 101165002719252) (lf 15101272265) (lf 15101272265)) (lf 3309863))) (node (node (node (lf 9463472261) (lf 116559776374828) (lf 9463472261) (lf 9463472261)) (node (lf 2886000675) (lf 136353132920908) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 118761215164496) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397716005191840) (lf 972865486348402720) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1433735) (lf 6862963500321660567580) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 16845979722) (lf 102816082665643) (lf 102816082665643)) (node (lf 119860593524939) (lf 747672309632122888) (lf 119860593524939) (lf 119860593524939)) (node (lf 1657386792662138960) (lf 1071964475802632260) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1252013892092182534) (lf 1117024660526858284) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 132504104607917) (lf 1130496975025029142) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353741) (lf 720652910891106316) (lf 132506252353741) (lf 132506252353741)) (lf 3285391)) (node (node (lf 121506840682651) (lf 918836585679126586) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564735) (lf 1130522264866586662) (lf 1564735) (lf 1564735)) (node (lf 190221619118106) (lf 828750302432985110) (lf 190221619118106) (lf 190221619118106)) (lf 3506497))) (node (node (node (lf 1237127) (lf 136352864723016) (lf 1237127) (lf 1237127)) (node (lf 125905692565667) (lf 16644735082) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736546106338197510) (lf 6272523563778688778248) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 882795691616272420) (lf 1892455) (lf 1892455))) (node (node (lf 5436219409) (lf 9371810766343270563868) (lf 5436219409) (lf 5436219409)) (node (lf 130304007577765) (lf 1130511267736879112) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 909828288926007304) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 936853181466984510) (lf 1859795) (lf 1859795))) (node (node (lf 84122774184073) (lf 112162266497100) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973740181) (lf 138001058578458) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916691) (lf 882782499758440460) (lf 14295916691) (lf 14295916691)) (lf 3162383)) (node (node (lf 6375612447) (lf 8855473085556978401338) (lf 6375612447) (lf 6375612447)) (node (lf 12819325087) (lf 1130534359763107882) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 972878684648833046) (lf 14832804045) (lf 14832804045)) (lf 3342673))) (node (node (node (lf 42334217805837) (lf 136354877988966) (lf 42334217805837) (lf 42334217805837)) (node (lf 10847144907794593103878) (lf 136354475098208) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 666607518621007880) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177901) (lf 936839988938145830) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 9372026939125384740892) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 1130494775330652172) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 936823494653034504) (lf 7449731147) (lf 7449731147)) (node (lf 2105581) (lf 999906876395864132) (lf 2105581) (lf 2105581))) (node (node (lf 6789122479188201341064) (lf 1035951071677956192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12013854871) (lf 1130507970812559392) (lf 12013854871) (lf 12013854871)) (node (lf 990909030104334484) (lf 828750302298767380) (lf 990909030104334484) (lf 990909030104334484)) (lf 3424537)) (node (node (lf 14966841503) (lf 125357211336768) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744801) (lf 138002669437008) (lf 141300197744801) (lf 141300197744801)) (node (lf 140202833862815) (lf 1071939182069088278) (lf 140202833862815) (lf 140202833862815)) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p40068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x405e1918f7904ed401e1018ff1014e0b7437c86f70de60fac1ca84109fe32c5c053833d20122e5406780750df6405c5ef82e91fe207fc0fd81f718a22d4c5b8900702a2406a803c0571f8a3f5c80380b305ee0a2c5e24ff1814e0cf418386f70de63fc280dc29915dd3fc67f883eaa033203c3c15017962e029c19e9009172a033c7eb830700ea0b3437b86f50de60b5c1658bab0042009401a8ff916e206d404087530e6a1e0480b83eb018a07fc0fd84c318a22d4c61e80fb0b72065a80bc0a71fe20cf637d86f705ce0bac18690128117029c37d86f70de602dc05c83eb067a022c173901585d6404e12182ca8117029c37b80b70de602e41f5833d17ea0fb405d82cd0df21bd404580e701c6038425f8c47172a10445778c3d1fae0dd402a807b178a0bc47e54f43898a1bd437984d909a630c46128c4700b613d420a8463201e3144286860b0c1a3d0a808c80d0f91403e27a805b03ca403605987630e7a1f3422c500b901e1d82804c1f10dee1bcc18383fb07d5029e0538c06a00f03ec02b8ffa9fcf3f9c3b34fc18df21bdc3798fc0a00b1bdc37983eb01920fb42788215200702cc7e6878aa0031bdc37a81aa9fd71b7402f8061070d029e7ee8bdf1fd6115c5ca80a717ea0ddc1ba8b53178a015c11f82f7052e0a7413b8bab15de1e5c01780d502a23fb639a874900c9115e37b86f303e20fe41f540a79fba2f7c05382cf17560b4458b804905de3fac37b86f5172a3f5c14d8aef08ae06c404980b703560ddc1ba8b7116a62f1407d823f1fd9115e02a80db1fae0bbc03c845703fe07ec0fb8c5116a62dc47e281511fff03ec7fec0b31ff71d8c39e87770279115e17780790dee1bcc1f5837706ea0fb45a98bc502a208fc22b4ff983ee3eda22bc0db1fae016410a878b0f1a1cd439e875f0f2e1d34059827900d6115c6184feb81723f745ef80a7060e2fd41678bab05a22c5c024809306222f1411f82ed06ee2d4c14d8aef1fee2e540de81c71fd53fde02c82770f2e1cd43a480d71fae3fb40a8800100c93fb602c8151027609dc3bc87fd0f393fae5b880fb03c2016459a829b15de053401680d71fc704ec0328fb38ee620343a4476d901e1db2053cfb31fc63fb40538fdd1fd62f7a7facf630b113fce5ca83f9180d3fae7f58b529fe30fdc6034fef89a612fa7f5cfeb1f7703d407d8fba9fdb0e546034feb80ae1bdc37983eb05da0c440a08bc51fd31dec11f8fe784ee3f963a1879e9fc71b6c0ff81fb0b21205e40b87f590221fd27f0c79f01661d0c3b34fd58dee1bd47ea4fdd8dee3f6618682c6814f029c7ee8b70814f3f5c5ca81d7014e028437b86f5035606ec0d881bd166a2c5c01980810eaa1ce43d68fd7172a075c05680a10dee1bcc7ec83eb07da0fec1918bf49faf075c37b86f503b2076c7eb40ab815a02ac7efc23f04ed3f660eb80ad01561bdc37a86f3018e0c441868fd9178a2f7c628823f0c1609dc3ce873f0ef23f745b881af01ea041407f8b53166a076c09f8b95029e189c6264fdd83c23f6e7d98b529fb31bdc37a81e903ca3f5e5a98b711fab04140d74fd386463f460598fcf8f563f36406875e9f97037c19187ab0e6a1d7c05984f518613f260d881b3036a2cd458b8fc7808e024a7e2c50118613f0e1cd86ea9f8302e40758fbf88220faa7dec2850cd53eee7db8b709f7309ac7bf4fb78dee1bd40d74fb586ea301a7d9c377180d3ec636d858c9f5f1b643354fad8dee1bcc18a86b3018a0faa7d5c6fb0df21bcc1ea83450d9e1b5c7d4c50b0d651c5e38f869f0e2d3e9e21b8fa58bbe15e27d1c59b0dd9092e125824d0dc90d0e1a184109f43050c1c34f9f869a0d9a7cec357004d1fce39286ea8f7f1c9437447479ece009a1f9c7f30e8e1efc1f94f9b8ab2166c7cc43a782360e9a7ccc1290af50e9e1a783a706cd3e5e2ac859d0bc204742bd4f95869e048c1b34f938e520eac3764f918de61c5a7c7c1070dc9336666c8cc9076632521ddc6f707720eec1ad82c4866b0d2419a80c89f1b0084011864e9f17094418782c4902b1b647984813861a0b0a35fc30b0589155e38586bf10262054401454d8a9a02ec2ab4f898e3a1baa7c3c0150046112a122c24504860ef27c2c3b9077a090c7c1c30d05893e061b0810102593dfe1ce83649efb3df4687846d1a013df62418d1308e233fa7bdc3251ef31e5c40687aa877b1bdc1de4f778de61c8c3824f75817603141174483890611ac6824f7380ba03a40b780729ee304f47b7c7cf1edb1ff43bc4f6b869e0d927b4c0c1004d3d9e12282470dc93d9628684c29ec70174078817b1ec312440394f5f81d207bc0b2822c9ebb1b3436b83091eb714440644f598bb613aa378c7290de1185e2f486169eaf03a40f78165045d3d56074805d02f6123c0394f538b6e1bcc79c8f3a9ea305cc2da4f4f82ba03f40974f4d8bb613ba11bc0b5017a08ca118c237016e08c27a5c62b0a1215527a4c0c304653d1e37986f713cd3d16077834a9e8711642928f418f923cfe40687da8c7718ec31987049e7b18a430f87049e772b8c2dc8ae89e67106c7994f3983e618ac79bc5090c153cd602e80ed091a01ca799c4cf0a0e12ea130c27304c2009a798c5e30e093cbe12482c29e5b176c3824547850a0e1a299c5330a8e0322795c81510253ca62ae855f004d28e628e85211471) (ReplayFast.packedGroup 6 0xbfc02c82770f3a1cfc3bc879b0e7a1d8c3cc87390faa2c0c03a90590dea1bcc36e86db209202cc06580cf16f23ce482b838707320e5411a86370b1541662818be6a0af3f545ae805f067a3f745e38b0300ea1bd43798f3901e22fc428280b3019a2b64829905707aa032282bc16501e21bd43798f390db608d482ac6370b11414e282850717d62f9c828c675083216e425850498dea1bcc8248fd516ba07940ec8bf11e722de2827cbaf067a3f745e3823f05fe016413b879d0e7e1de43cd873d0ec62c0c03a80d309f202cc0eb90491faa2d740f281d917e22de402c807509f20bfc3cd873d0ec6034c05981d70f3e1d0c3e887990e721f545f7850d17d62f9c33a84c9083212b25f7c4f900b21bd4379860b0c4e2fbc5f3846b2097199c22e504983ae2ebc02c86f70de61b741c38b4120620e641ca81db03d23edc1f58b7917e203d407f80b9164a08d409f8627029e2fba3fcc0a70dee1bcc18887f9067a412482581d707d60e541c0828517c21be420883ed03ae028417d807900c21bd43798b0505a20c8c3d587ad0e6a1ce43d18755209e3ce4078903f019240040dd8507036202040018033057219d4597504f8df61be43698941209b1aec35c8c4492831bcc49a89411271412e05390490ff20c4403086f70de641340f8845707d60e045f08b0507da1bd4379904b09e213e428280c901e208ac3058c4292831a544a0504d86221be437b86f306ea10441f5838103fe2f8417d8079160a0b440688c011686141402b80b30ebe1cd43d583250d72300a825c07905a2034481b50498ff20cf47ee8fd6a08f1bd437984f90a0a2f5479c8bd8a08b03d407d8ff916b5410e032800102750c9e19380b2a08302041918ffb8eaa24a640787ac8ff324a414689290622057405387f903ae07fc0fd81f703e20a3c5a18be1206a3fea815c8090eed28163798a0d140e1a5450250258df61be43674ffb95b6015c17a80d716fa2d7c812815101f63fea3fcc3111f6a24a40ae8061014e1be437b86f307d603241f6841107023fdc81582cd0ff10c9e3b3832720731d0c3d947f989e21bec37c86f70dea1bcc81c80a1015a40bc81883230f561cd43fc903f1e721434369904103c22d345a586bb0cea278c0c88a78a0832da45b38b650d7619d434c866116dd40fe81e8b6d03d22cda81ec1e103ca2d3a81cd03917c140ee002845aa07340d4278903701ae1bec37c86f5051e0a145668ae120661b3c57685071ea61ae43308a74a06f0bd47e9805700b62d2281ac07700f22d6a819c0df01ae2b92815c24100921bec36e86db0db2025c8168367021609d47b484330ca924a6188815d00c2029c37d86f90dee1bcc36e86db05ca0a0449483eb07da0dd41c08fb5082203247fb902d021640ac5e48b4317c22d7c17d81e100ee13c436d86d900ae3f4c06f80d717fe2b6c01f8507012e3da426f8422a0632d740f08b40a05f2d6c0f08b3ea0572f848158b9ca05b071c7e3502b859e2f227ffc80d0ee524a6188815d014e075c0ff81fb03ee07c47eb807905f624a45cd8b3b16ae2dcc5d380db0a0a3ffc0a88b9d052a2b4a814c1b10366024c0238b1e9253029c188815d1fae0bec03c81f103f607fc0eb892916f22d045f88505204e40a456c4fff80ae3ffa814c29517c1409e02b802f01aa054480fc06501663f367e687489253029c188815d1fae08f40f881f703f607fc0eb80c50df60b941678375203e1bd404f80db01be24a45c68fef1711407e17d8079203e1eac39a875f204b2d0c60080570a0a02ca80fc2fb0dea0c9435d8b4317fe015c4948fef17f53f5e1ba8bc89f7f1ae45ed47878ffa1e1a494c2fb00f21bd427f867512520ae43d287390ec202cc06d8b550b722e3a7dac6f90dee1bcc05b80e31f7d057637b82490595029e7da808b82ba2eac5e2823b00b2029c16686fb0dee1bcc04580a1015a075c7eb8b9520122fd4172830d07d63fce1f690169fe33de4191408b82ba2eac5e2823b00b23fc404580a70dee1bcc7f98bf5060e0b645ef807905ee407c81283eb07ee09dc3cd88091fd61d8c06484f1016540960538ff105b22f7c17b807900b207fc6288fc5204702cc3b190218e7a1e6c7ef501f814e3fcc5fa9009172a0354577901b03f61b7414e8386a0370c1c37b86f3066e0faa7f9c15d17562f1411d80a70df61bdc18c82e5061a0b2c0108ff916e201dc7f98fe701b62e5422b8c069fe71bdc18682cb003a022c2788fc5019207fc6284fe785e201647edcfe701653eee3cd827682bb3fc405382db05ba2f7c5fa807905de05740eb81ff03f607c46288b53172a3f1402b80db01661d8c39e879b1f6a3f7c5e2415d9fe605247f88fdb172a3fdc5b8901b15de015405382dd17ea0b6c5ef82ef02ba1cd43b987971fbe2f141c08b531f7640760f0813a82bb3fcc0a48ff1014e0b745fa901b15de035c02a8fdb172a0b6c5ef82ef059a1bdc37986dd0e921eac032815d064600b41f68b3507d605c4803c311070d3fce7f880a705ba2fd480d8aef01ae01547ed8b9505b62f7c177808b0dee1bcc7f983eb045a0c440e38bc5166a3f7c01687970e6a1d240328c07029a0ddc5a94ff39fb63fca7fbc1bd2001057602a814902ba01940168b349fb73f6c80d8aee9fb7401c1888bc51fe2029c16e8bf505b62f7c11f82ef1fee3f6a80dc29b180d)) (q (ReplayFast.packedGroup 6 0xc3416382cb07d60cf400b837701c201cc0b28410891b02743fc86d90ce207ec7ea80a7007a1bec37c8b5b091a03b48248fbf0d9e23ca83fc03f0125413e37b86f313c21a344ee48f38dee1bd453a89df031a23ca824c05f0dfa1d0c039816502be073a3a1c6fd007e01040e9448d814e2f3c28181fb1faa40d404e87f920ee1b64338805f007a0bd437d86f90dee1bd43698bd501be1aec53a89df144a4194235846301722f5c5e6816d209d02763fc90770db219c40fd8fd5014e00f417a86fb0df21bdc37a8461013a0cf47ee90350e862c045d68bcf01a2140c49a8ad7091a1b4c5ea86bb14ea277c8328377210d123637e86fb0df21b6c24684910d9e2f6c2bc9080926b00ac81d806904f21d2400787350f92116a3a1c1fb1faa027419e8fdd206a11843fc86d90ce2029c01e82f50dea1bcc84d904920fe1d0c28384bf0a7642741688933126e1a3449a509da0ee2bfc5858ac717de140c81d509ba0f6037c0688b10813b11843fc86d90ce207ec7ea803d014e027414f9035211e426c819907aa1371d0c39fc5070e7d1d0e17a86f521321d0c06d80d715a22b345718f530cea29ca84cc4ff0a06309a3a1d0770dee1bd43a18bb916ca309c5f786750f362774539905b8e7a06448484743a1322fbc3cf903b0e862b8c3e8905aa1331bdc37a8b59177619d420c89dd14e6116c0c887458fa602cc3a28768a0771e5c3cf87350e861d243e8903aa11f1fe414f90770db219c40fd8fd5014e00f417a8bad179e2b5c28180d7211e039c84b80c70e7e2f4420c845b0f921f4439a87430e921e7c034800304f1425e0fd8fd516b640d402f80c90a1209f45ec90958f360794849c73d21231d8c059508f8df61be4369908c853f1bdc18682c705b60ddc14f508da0660bd437b86f5206a2d6c5e78bd515ae140c35d8a7513be0644842c0b30ebe1d8c39a873d0e921f3481dd03b00d102763fc81fb1faa029c01e809d20fe4212845c0b308b61d8c844c8090f99421e1868bc8a0cb07ec7ea86f70de60fac1f683290f561cd43af8797016609f483250858dee0ddc1508bc9061a0b6c16350838c16162283fc4610db219c417a86fd0df61be436d907b091a1244367857920fe420635c8a56a0ff41dc6178c231786140c20a8bef08b641f63cf87eb0fa141ee83b86d90ce21bec37c86d3013d41e637b8a9513be0abc192507780b2016c5dc409f80f20bd437b86f5013e13e435d8a9514ea277c15783250f561cd43af879701662fbc832c19116b1027e5de8c2917de140c83c409d81c211843fc86d90ce2029c01e82f5013e029406d80df013a419483b8bbd18522fbc83cc79f0e861f4422e50778df61be437a86f30a123ce4367873f17262e2435c8675152941960fd805f0dea1bcc83285091e7203241868b76a0cb07ec02f8bd5177a30a418680c90a1a09f461a879f08321d0c3e8845a813b037c04f82f50dee412404e906517aa2ef4186907584f241ae11c82caa0cb1b6c2488588a0a70ddc6005049813e0bd404e8bef06ee2eca5f7c23f04f10276052809f0f3e1d0c3e8809d06ee2fe204ec46108b900f63fc80a7175e016417f905920922fbc04e80cb007a017c0fd906b178e08fc832803f20a62fb406e8b7902ca01cc230905704f21e7c3a187d108ba2f9a82dc41908b5414e01f823f03f63f545ae82ff20b61e643cf87390e86414c3e88bf120e7142482c80590e7e2fac838cbe720df199c818505b85fe016482d506586ee0a9a829d0590f4a1f54829873f17d619d42dc82b9095e0b347f7c4c5012d1cfe37a8fee807b2fbc06580a12092029c3fc8baf05fe01645a0803d20d62f1c11f906515b203545bc8ff716ba09dc07d879d0e7e1de409d8149029a2f8459283f920db071c11650658ff2029c824803d20d62fbc0658be1007e2ebc5e3823f20b20bfc02c86fb0df21bdc36c829b0d9e19ac5f9865705ca198c04b82790f361cf43fd906517da1adc49a869920d30abc4ef506589a62fac542c675150900f65a08bef0196027482480a720b21fe45d782ff018603140fb81f116ba2de407d80dd01aa2fb456c905d05362fcc331803ca0bb1b741c3403d807e016437d86f7173608ec13c87990f3e1ce43a187370fa24174012841305960044172803d012e137c5f2505d8dea130c5f58be72063106422f4bef814e41643fc8baf05fe016437b8bef0186075c0fb8b5d00ee02cc3b1873d0f362fcc3318279047208fc1658bc697df41243fc8baf014e41a48358bc720da031c5f7903120c92fbe11f82ff00b2416c7ea8b5d20b20bfc02c86f50de61e6c3cf873d0e861d8c3e880b320ba07945bc8bf11e722fbc5f6506d8ff22ebc053904920d62f1c11f906920b20bfc02c86f70dea1bcc36e86d907d60e547f58fb5070e09dc0648fd50f362d7439e8763016607945f8850d0ce22f9c5f586670cea27740c88a72a0d71bdc379830d058e0b6c1f58395054141a637b807700f22d745e38fb7061a419e01082caa0cb416417f805901661d8c39e879b20c7016437b82771fbe08e45e39061861a0b2a818d05d2062417e7fb8b78a0bb07640ed8b5d1faa2d0282dc27920af198c5f9504f808a01ca824c7f9175e0cf47ee8bc7047e2c0c053905905fe016413b879b0e7a1d8c824807503ae07c405980cf16f141268278bed175e0cf47ee8bc7047e) (q (ReplayFast.packedGroup 6 0x28f606d80d715a10c6e01e87f9014e2ad48518a3d0cea42ac06d831b07f242c218dd0ab156a28f411f80a70cea016403d803d05ea1bec37c8fdf0f321ce43d282b906360c7c3678a06a157029c51e86752156428c55a84ff00f600f417a87f9215e075c0ed81e121720b4485883f90df61be436c86cf0cd642ec18e8a950cc62c547fb8b6ea1771bcc5018a050d22282a85cc23f00b20ae485bc7a50e721e647ef50b18df61be436c86cf0cd642945c950af847e3f9a51ed0ab21462ad402c80a709fe01ec01e82f5147a3f7485890af16ee076c05987630e7a1e6c85a8ad705362f6c5cc8663047609e285ac05903b602cc3b1873d0f361d7c39a874902a201940018bdb0cc609e2857c0a7007a027403d84ff156a428c8558a3d216242bc7ee904500b20bd43fc86fb0df21b640f8845707f202e41cc822d216a3fdc0dd8b0116460b545cc829b0d9e19ac5ed8ad70d72198c0a688b6a16b01ec81790b381661d8c39e8777028142c67ee80cb01b6037c06b80d116ee2f5456b8b0103e20fe402e8179007e01cc04b8539046942be7ee90b103b640bc8578b76a163016417a8fbf1fa142be7ee81f71f6e03fc59190010362016417a86f31fee2c0401980810ea61d5439a87390f2e1eb413e83250d161a4449e4a3da156428c55a8059014e13fc03d809d007a0bd437d82cd067a28f4172829b17b62b5c35c80d71fa2075c0ed902f1fee2dda51ec33d21562ad405384ff00f6027401e87f90df61be437b86f50db20c34165907b004208e47fc90ad1fce036c5aa86cf0cd62e4c35c866314ea23cc54a84a5012228f2856c1db03c22d52855cab5014e13fc03d809d007a1fe437b90ab167e0c34165907b004208e459c8ff901b62cdc0ec8fe6a15719d485350a98f4a24a64948324a14f1bec37c86d90d9e19ac5a890a58d72198c54a50a38ff2027482e50a19ec6162a84fc1b1032d42561678afc9ee701047b95081805a019255ac7f9156941ee36e8457070d41e65dd90698cce309a7fdcffb0109419640787549fa33f44192505b81be034482acbbd0e7e2bfa812cb591fdf198c5b7409d8ff2027455a4f578dea1bcc06d80df16ea3ce45de409d814e027454cc66715792a163338bce926f039c493c0490125243e05987630e7a1e6c13e48c380f2016411f8bef05721e6414fc80f0f4908161138410813b07ec7ea80a7007a1fe437d86f90db219c414f8205013a230c36782b491870b3c166807920ee0bd437a86f30d761ae4827831f055e2a6453988c30d26039c39f890f016606445b7490f80f241dc3b087630e721cf43ea879b17de2ee45dd8b97083212b40248fee918701e483b8bbd18522da45f7850320b61e6a15ac6f720d22a5204ec205053e01e43fc90770db219c40fd8fd5014e00f417a86fb0df202745ac823f17de1e5c3cc87350e721eac3d282b90cea2d9c39f86d316d2037c35d9078813b1bec14f82ab056a0b94133820500f202743fc90770db219c4053803d0df2230c3698a85121e4134493492d8d1a29da493c1fb1faa0bd437b86f50de623cc54a8a7513be2a74044904901221a5c81984bf018e4192487c0790dee1bd461a90991776037c35d823f1fce29d40c889de91871bec14f82ab056a0b941338205013a1fe483b86d90ce207ec7ea80a7007a0bd4073873f204a2a1446188f320921232461c6b9187512365dd8ae317de035c7bd42b5840a0a7c03c809d0ff21b6433881fb1faa00f405386fb0df21bdc37a86f3124e243c4998937212e0ad433a86970da6039c39f8bbb16ce06440c68fe71186036c06b90491ea62e22102c29f00f21fe483b86d90ce207ec7ea80a7007a0bd437e86fb0df21bdc37a833d1eae074482a908105a20344493890f1266123484b88c3056a031c369818d20f62d645aa892d040a3f9a840c07915fe2bdc57d8bef01b607647f0507b8dee1bd4493890f1266425c46186750a7e063425f8b66a0ab1bd437984f109f214142819099161630a461684bf05a2182c29f90969eaf02740fd803d014e1bd43798f5720f613e4282850318523ce46164f579faa1bd437986db0196037c06b80d116222b1c79c904920aa3d5a83dc33d053e01e43fc90770db219c40fd8fd5014e00f417a86f70dea1bcc83d80b901760fac246822b05a2182c840507b867a0a7c04e87f90db219c40fd8fd5007a029c37d86f9212a1b4c83d909705a22c2c57b8b110d7611bc4799049158d425e3798933126e1a344a0509580f241dc0fd8fd505ea1bd437986db1e724204168848d213e1622840c07915fe2bdc589909517dd123617a86f70dea1bcc493890f126624dc3469064853f1fe483b86d90ce207ec7ea80a7007a0bd437a848d053e2eb45e78ad70a06035c8408b01005624d4237847308d22f545eb8bcd1e662f4485080f1213e425a850cb0116b640d437e86f503a22ddc0da909d11e21294473509f83f605a431b83d5046942760ec81b5213702cc041908f8ebe20343a95081a10212343fc829f15ae2f3c847846f08d22f545e680e709be421e0258096a10300f424687f9053e2b5c06b80a7179e140c5d6809d20ee07ec7ea82f50dfa1bec19e82e504ce423c024846f08e611a45ea8bd7179a039c26f909708a6025406385750a9e18dc0e7429f8dee0c34163829f0679123604e81fb00be1be437b86f3091a) (ReplayFast.packedGroup 6 0x212c01e86d90df61bdc8708b5f052e195c4ec50e385160e0a870c6dd21973f541c28fd50dba42de148838a909700f437b90cb1096435c4a2c38f1289212e5af8b5d007a432c5b086f71e8e0b3437a86f30df2438405c80c3018e212c5ab82cf05aa2d6c57b82c9061e005c5b8809701261c245b6860b216e278c18e89a5044e103a85bc6f90df614fc369484b807a432c37b82cd051a433c5ac8b6116ba0bcc37b884b109242dc5ad50e185e61bdc01e884b10920b341638b5b059e2d5c1468b59216f08fc85b82bca1bf1ad435550cb859a1bdc7ee90c70fae2d6c5af839908ae0ddc865889916aa437659b815115991f5e86381f71f5621ec5f0403d8dba1f5c86e90df20b60d9c01e86f3132d437e5af90dd8fae431c43d81f7155d1f5e3eb8abaa1b72fdc1468291173e0b3c5f150d5a1463032869cc0d09fe305a4a6c6f71299433e12182c8929b0b24163802101863eda3ebd0d5077e1b7486983c1129a433c16686f70fad434e86a83bf059a1bdc8698fd50faf2d6c3eb823905912a8e07f81ae8faf0b3437a86f30df21bec37b8b5b05920b1c00b80250486092405c80c705da0c0c18784c316ae2d645ae8b7116ce0b5402c827700f613fc57b879f012e1fac26287670fae12b420b8b6309be2da436980df0d7602cc1e28aa2a1ab435486d83c1129a2d7a86dc3bf0de6434c86d90d10dba1bcc1b28996a1b72d7c37982cd0df21bec14b839507322d7450582d1063a0fbc57b8aa316aa038c02486d703de025c29f8234a1ab3f541df90d30782435286cc28d0715435e7ea86dd070943567ea86dd070a25361c783951299434e36e86f3070a43461cd8aa4a19f3f541c250cda05a1042865c29d05362d741678b569fab07d47ea50c98dea1bdc015802d160e2ca407f81c1035900f686386fd0dea1bcc37b81f720b606ac7d5887b07d600f403e81d520122f82863c315218b0c1c04e403d83ee3f5482d86dd0de600f41a2833107ee0d9c1c3828513261aac4c790c38d22029a01ec1f70df200f458183151fee430643d84109f5707dc7ea86dd0de61bdc18c809d062a21ec1f58fab070d40b6071902ca17f05440a68b1d1fee2bca85ec4df012d42d65ad867516cd3f0605b80e91f813cee79d8acca167147c2528c34a15f1bd437986f90df63ce428890ab8dae1aba840c0fb056940ce7ee9081214a0c6404e83151fd61b7437986f7070e07ec1f583ed1faa40d485690772156032c05280d101be42bc858850f0a1614448198bbd16222da46218c3518523f7c01f8097083216e43cf84c50fd61f5c25550b18db21bcc80550af97aa142c06450ad85de0bc45d650aba0ee0c8c3d788090f36429c7ef8bb2a14f41dc5d68bcf04fa19945ed50a58632027418a86f3212a3eae1428fab0d55411602b8bd9208a07a40a050978832004284ac2851f59420618c86f3013a0c5443d80c50d660a14836c6d90cd941762808bb8a0b703fc7fc4fc7816e3f1a58dd05b16362bcc0d98af6963706e40da8b1aa0b72c745aa81b715f540be36c86f310f60314805c66d0d6521ee37986f710f53f9e5c481db16952f0e8568b3703b22ce25d4c1d716ee07640ed8b5b1faa2cfa55ac0b320161e9243ec87d212a2c0254ac30d0dee0b2c11c8fe6950f0fb41944a858dea12fc85184c50056020a501c23f0cce09fa4a0c0591fbe2a1413e48b7829a04ea43ec2d505a22e6239ec78d0e7320243a6448d80b2420218dc50317710ad602b90b2813b1fe405386f50db200f417a809d063612345dd8b3d20b6015c3388bb90a0641745018bad00f20ad45ba8457018e130c0118ff916b2078407d90b2856b01e4281805705ea1bec37c81db0d9e2f0c35c8661056a3f42246c09d0ff21b7424683868e6b037c059448d80b21ce418d809d014e00f417a87f90df61be436c83990e6a0a6c367866b0e7a2d2c5718c3b0d72198c45b81511712115c1868bd1056a123239ec29b15321cf484b833d04ce1cfc8268a868e7b2a64501873d05ea21f435c904f055e2f6a43ec39900b21bcc54e887d116e0ad434b8ad7179e2cfc5ed90b5029a11d45bb8b23126a07c422b83f9160202e483647358e720c6c04e803d0ff2029c37d86f90db21b3c335873517462ea450186b90cc60b945cc82b5212d1cd636c86fb0cae1cd450182e512821ae43458bdb059e425a4a0c941059e2f3c3338a8694071bdc37a86f3061a0b2c01284c3018a21ee1ca83ea8e6b08ec02c82f50df641e461d887b04f2425c35c879705ca1cd418687ab20f60c9406d8b8890f70b341678fdd17a11fee078863704691cf606b80d120661cfc5634739813a029c01e87f90e72429c59e47398ff200f405386d90ce21ce437d86f90d9e2ad239cc7f90db2029c01e831b2156027439e80570ce201e417a823f1fbe1e6439c87a505721bec37c86cf2176429418e8c2f0cce2a5239ec0a70dee1bcc858873d17a22eec18682cb20f60fac11c8b8903ae07fc0fb80db18722d9c28280771fcd1cf602b80a705ea1bd436c8671215e031c18684c3175a2f3c01185030cce3fe4501887b04fa40bc3cd873d0ec61fec05983210d3142be37b86f30db642bc1f550b18dee1bd43798b4b167e0c3416583eb004a031426150ab813a1fe485550af83fe1642855c39520b9428e37a84bf1616134c6144ab597861ae45dc86611529)))) (q (q (ReplayFast.packedGroup 6 0x1d9482180b322462e5c892c02f00c9448e06a80b700aa0194014802b15fe249c0498baf05b642b2890c02b2255410e36e905d224109ee0a880d52236075c897912316ba09ec5ab90e7224a2d6a13dc15101aa446c0eb80c501860154379823b1fc6410c17f87eb16e21e7c13d512383ae44bc891815101aa01548688773101a1d248938b0300560192897c15101aa0bc47f1512780aa05440eb90d10ef21ff43ce8773101a1d2406a80c501861bcc8938fe300ca0bfc001802f225209ee13d912d8cbe1aca895c1b5010144a65ef90e71755449e0a881d701aa449617b8fe28f0b1e1437e820322360744891c05502a2075c89190d10ee620343a487790ffa1e740a880d503ae031406180550de63f8c03282f105ee0bfc001802f202609ec879865f0d662f7a891c15101aa446c0eb80c31fc60bc417b8b5d21e62d6a3c2c6fd0406446c0e881b102a2035409c81d7018a015437a8b5900ee03ec86887730eee203440487490f0a065c8918bbb097e1cfc26c8bb9177a2edc237803100cd448e36e85b922432f040ff838aa23f015480f511d85f20bbc5f1511b83f244667ea91178db616427f6c0551fd9445662886751871444e1808bdea2233f3435a8bcf17ce2e1460582f901ae443e1f78328a21b3f345e4828d1731442e5d5828d180d4426234845aa20f1844295506b81861bdc7ef827720d62dda7f1c05520861fac3cf82770016000c7f1504380aa1d443bd9042a20b14147e24fed9fda1d7a881c4fd016544060ca90d121ff40ac3c250fd8ece0adc3d4c7eb0f51404e37b8b9b20262f1a87dc3090d6543e687c8b70a1cf090c87350f987662f7a878c1e300ee43c23e3c8090f8d43de1818baca1eb1eec3e950f38dee0b6416350f1878e06543dc87eb0f11423e84780b2a1df02cc2958f3f0ebd43b618486cca1d72f1c1d98be2a1d310bc13050e78dee0b5c16450e586ea103a593c055019a439258fc14d164d2bce015802d163e2bcc4938b24a1cb020403390dd8e721d5a868c0fb0275432e1d982b6a1871bcc37b81f7217f0c1c1f550b980f20ada852c84b016540be7db80ff03a9400e18182ca9f9b1bdc4ff4fbb9faa1b740bf905b07093eb602a80d503b6085409d902b0f193dee37a86f703561bf47db80ff03aa01f47ea90bf1632055459c475d8f761d723adc7a90fd61d6a493c0e505ba249a557d00916b927fe124830b059524f62348b628e831ea400887eb0e8124a60598fcd00cd245e801821890971ff43b248118d8e1aba3f0c8110fc11f5e5b08fd516891e8e5a1815d9faa2d7a01ec6f50de61bdc01e884b0fae2abc7ea891717c62d1402b87a316fe036c0ed8929018603140fc8c13127a2f2c165815d004a2ed426182f1181a01ec27e8fd10d6a1abc3d6c7ad182d24f606d86f300f20bbc49e8c170d5e1ad47e8894d8a02302a49ec505127924a67ea8917168a1e8c5bf81db00ae2f8c37e86f50dee06bc0d580210036008c07f81d5129a2f2c49489ff182e24f427884ff151b130c606493d85de01e406d893c93ff1b6c4a289d98a2216424a2c6f30df21bec06486af01ce1b5a494cbe317960bbc03c80db0dea1bcc06384c3181a25141898bb5118608fc32f82b90d521e9435a8928928b2f8c5e582ef00f2036c4a28c16929b3f545a281db01b6015c37a86f7129a0b2c04880c705da0c3c25f8c17181a01ec4a2c4ff127b3f443d6c6b918291e8e48b8fd5168a015c5f186f50de61bdc0f681af03563fdc010802301fe06c45838b2900ea034401980810eaa1d4c407880d0ec21eb43d1893d0596031c176830f09860c9460b8c0d0d7613fc60780b31e7207a4609493d960e01d45f18bcb05de0ae411f823d176a2e7c1468bf692730b2c5e549179faa1b7437d838b070a0a0c0ae828d072a0b9448b49338d76278a48bc6f30dee244449e83c1122d22ce1ca840a9133016437b8fdf04ee41ac5ad487b8dba0e2a3ebc84b007a1bcc37b90c7013a1f5c5ae90a516b20164178887b07d63eb406281f10cbe1abc5aa827d0d6a036c7bd487b909600f43eb8b5d214a2d64178805920660cf404e90c70df21bdc1f6887b1fd63ed420881f10192143c2858b6716d201ec06f90b906462d6c3d782cb101208e47dd487ba18e40ba425c03d0dba1bcc37b884b218e22644598fd503ee21ec1f58387066e0d1414289390d56430c499492f87ee2d7a459c03d10961be4459833707ee1bac49d48b3807a212c8048b55218e1b7436c86f30df61bdc1f581fb166e24bc1c38399052e0a74566865702a222ca497c6f7218e1bcc1f581ff16da07ec59b81d720122d541458293212a05745ab8acd014e2d6c81a850505f6409a44cc84b218e1b7436c86f30df61bdc49e833707d607ec4978945070d212e42586dd0db21bcc37d90e116c222641e0892f070625161458657151924be37990d0913343844978337065a0cec36e8945050a22641c149458de61aac85d8b70925f43845b0884b0dba1b6437986fb127a0f0448b839507060a2c32b892e91331b6414b86fb0cae27fc19b892e90971b7437b8911066e0cb442590cb0dee25145af484b8dee1bcc1f581f7113100f636e86f30dee00f47a3884b13b2431c86e8fd503ee21ec1f58387068a0a144f189dd0d56430a86ec9d9109600f444ccb5f20122d5437b8399053a0ddc86e889893b3) (q (ReplayFast.packedGroup 6 0x2cc3b287fd0f6e0f327a3c6db16ee28360f781f30b2127d681a81d7007a27d45bb904703de282e8408b3e93eb075c1d98f470e1227d43d2880f0ec202cc89f8a078a0607cc61649f58df21bec37b82bb063a1b3c4f148c59f9a40d43d6d12b16fe2d8460981ef168a03ec0eb894d05691a4e13d8fcd1796446c81a80c500aa1bd4017823d00220ae4209867515190c9e13d80c501861bcc8af86af0ff20c9c34983ef0f591a4e8af827b018a1bcc06186af0ff21be4101840f064e23147e6915b223640d40eb80550dea1bec37b89f50d262dc45ef90f9120e26844d282e71fa63f2c2538c470e7e30f2349d11b04f63f3481a81d700aa1a4a4fad11b04f63f3481a81d700aa305c349cfd30d1f1bcc34786931415231606286f301861abc3d6831d018a1bcc06186af04f63f3488d86f7118a269487c82852175231618e80c50de6030c357827b1f9a1bdc46289a90d1a2f7c167910a918b031437980c30d5e446c13d8fcd21f20abc7df43278df2080c13d80c50de6030c8af86af0ff2103c7e6911b0dea1bdc19388c5141a27d44d38a07055e2f7c5ad8bcb0e12064c0c68bd903fa2cfc7d6c1511f5923167e683ef21b62f2a193c27b1f9a031437980c322be1abc3fc915b0df2080c207911b03ae015437e86fb064e0fbc86a8b6100fa06d40e882e711890c9e81a86f30dee0c9c50689a7140e1a5c87c8c16a1ab03141f78c1722d613e427f850321a945ae88d827b1f9a40d40eb80551fa1457e37c86fb22be1b3a8b4c15121a1426684c8c3109f630f28b3cc1303fa2d128b2c75f0165458e39f8c0ca2c3000c034515f84f6031406186f322bb0a14359490787de0ecc483515ba23a0bcc5e5515981663f443af880d0f56443c5e582cf173d3f3e7e780b2a2af1bcc0619146a2ab40d45ad9153847e3f828a6c50116c9452606b80d916f21b1c5c6427b818a030c379827b228f41b4359514381660fbc7e7cfcf06514486237852aa2130ecc4e4485b86760b1a13dc27b03f6216c49cc93905fe0c045da4939978a0bf460b485ba28e09ec0f781fb2286446c0eb80c300aa1bdc42d8bc516e22e5460b8c511f8a01dc059875f101a1e4449c8bdf05960b1c11c8243059a2eac7e4c02f04ad24e688d8b7100ee075c02a8fc501661d8440787a50f06031405b86f5076608fc15b82cd1f9206540cc800d000216e461e84bf098630c4262841b213a309458b84690e7e403c623485ba28e09ec0fd91432236216c5e08c1316da24e45ec83b32212140c616510992722f6411f911b16da01dc0eb80c500aa1bd405987610ec6203c40487a50f9a0af433a8c39098630b4209841b0cce3fbe8848c1e9273446c5b6807703ae031406180550dea1bdc16580250472130c61c84ff1fc2199c616485ba28e09ec0f781fb03ae015437a86f30df214147f7840f2242216c03b80b30ec620243e6914d12722dd45da8bbb175e1c248a94939a2921be40fd81ef081e030c37a86f30dee08e411d89390596404c3848b7717a2454e1f785b913f1452628281d72277015403b8fda90b71be413d81fb03de103c282911b03ae030c37986f716b22d845aa8b5d16b61c241f782cb10b608e489d51218df209ec0fd81ef1fde103c282911b03ae01e48a48b5916c22d545ae823f07de44ea7f7c505228e446c0eb80c500aa1bd4890803d16b23fbc81a90b50166130c3b1902516ca104c20d880916c61f348844fefa236075c06180550dee0b2c879823915ee01d47f78fe0a24314148a3827b03de07ec0eb805500ee02cc3b1876510121ff43e687e7229245348908b7f22a22e22890c505228e075c02a807701661d8c40487cd229245343b287fd0fce1d7c406875304f607ec06186f722aa1c248a985b917a20b1c87982cd22422c328aac07701861bdc5e582c721e60b348908b06a2a7075c2f951518e1216e42f9514f8dea1bcc5e58bd10e1216e453b514d818a030c02a86f50dee130c012841308360b2c5e68bad22962f3a8a4c505228e075c02a807701661d943fe87b704f607ec8a4514b8cce44228a4c1d715761c241d983cca28b1bd437b914516fd451e13d81ef03f6450c88d80c30dea1bdc06a80d7019a03645aa8b7f171e2e545bc8afb171a43cc39f8b77228b2e241d986750b72273a7f0cfe104f109ee13d8aaca28707f40ff887aa283075c89c513f8a062e1289dc2ff00aa035c059875f0ec6203440487ab0f360ca413c86b50d16197c85d513785e2031406186f30d661abc32f86b504f23de4194506b8d12027213dc27b0272446c061913720d62d8483d8b54a25707cc0ff8b7ea0d744dc895906b227544f63318c14a27724e407d81d700aa44ec89c8276a277031406186f30dee0bc417b82ff17c62f2c60b913b058d41ae895827b0272031406186f320f641ac17882f705fe2de45bb8b951fba44ee19d86aea2731e7c3f5877b028144de09c86dd077e0e2a89ac23f076644ce16682b6a0d703ec0eb805502821de43fe879d20d544c65b681f316a944ae13d813901861b745ba907b0715449e1668fc6a24b015489243c787660f1a880c0fb00ee4402891d11b16c203ec0a880d503ae01540338749101a1dcc09e493981861bdc11c823f1271410e26f80948f0b035402a806a84f7054406a81392236075c02a878504f62d6403b90d10ee61de440687fd0e92) (ReplayFast.packedGroup 6 0x75c02a88cb213e02cc3b287fd0fce1d8c404877717be2d6c85dcbd121aa2ddc85d8fefa23609ec7e68b5b03ae01547f748e98dea1bcc38485b911d143560eb81f3217745445ec509f85f2444a213cfbf1196446c13d8fcd206a075c06280550dea12fc26184cf0e7e13142138bdf179a0c04842cb370165109e2098fbf223609ec7e6903503ae015417c80b3084e2cdc5b18b090056411c84e81ef1701411e2f39116966f1d7c406874900aa1f12213d11b04f63f3481a8fbf03ae015417c80b30ebe20343a4842703e6307c3e2c03108d201a2213d11b04f63f3481a8fbf03ae015417c80b30ebe20343e28b37170200c42348426966f0be47df911b04f63f3481a8055166e07f45b68c1f210a2c4a59bc2f91f7e446c13d8fcd206a01548238b4715ea2cdc842c0312139411e88d827b1f9a40d47df81d700aa0be4059875f101a1d2419381511f8a2d8c018846900cd3f161d99101036a0a445824fbf919609ec7e6911b03ae0154281850109ea42645b88bdf014e3144623873f182e07cc0fe8b1707662e545a981b5135f054488048cb864e09ec7e6911b018a030c03186f50db21bcc37d86f70d5e1b1c465850109f613d46218bd516d2311461a81ff08ea130c607841b0766125c32a89ae91970c9c06286f301861abc36386b50d66197c13d911b1f9a40d40eb80550dea232c7df8bdb188a0be423780b31ee21d8c2938809098a1f3425f845b083230ea7dfc8cb018a1bcc06186b30cbe446c13d8fcd00aa11d47df845d206a075c3e687cf10121ff43b1877901660be45bb8b5b03de2cfc07d81409f7f015406281d704f63f3488d903501861bcc359865f119611d47df8fc50f9a1f3c40487fd0ec61de405982f916b62f647f7c1fd22d22cfa7e2c05508b93efe02a80c503ae09ec7e6911b206a030c37986b30cbe232c23a8f71064e1abc36386b5220e2f5417c8a069ee31bd43ee87df10121eec3e6876908b602cc209841905f22d462618bd0951b184487748cb84f6446c4658b6106ea2d7a465c327018a1bcc06186af0d8e1acc32f81d7151a305462281f103f611bc5c988cb16a12a3619380c50de6030c35786c70d6a1acc32f911b04f63f3481a81d700aa1bd423a8a8d1ee23efc5bf8c0f03de2d1407d845d0f921f2c3e7880d101e1ff43ed87830ef2149c295813d098a18340a484bf17ee303420085b9213e08c27dfc27b06ea07c45be4f71a256304c0f88b8e951b11d406286f301861acc32f81d700aa2a342f381ff22ce054407d8fbf1ee2116a7dfc00522452a3613d8a8d18263dbe1ba8c00951b11d419380c50de6030c35786c70d6a1acc32f81d700aa2a340fd8f6f119703ec4654a8d818a1bd460786110a561f7440487cd08b6104c20c8a8c9edf080c13d911b040227d61ba8b42919701540a8813d1ede11723d6c1b511950c9e1938ab889530be41d9800d001e066c25482bc864f446c13d8fcd206a075c06280c300aa1bd437986f90df60c9c3d686b30d5e197c35a86d70a2a27d41798fc503de07cc7df80b30ec620243e68fef206e40c461d845f0826130a81bc475140d3fbe88d827b1f9a40d417981d700aa02cc3b0880f0f0603145b28c2d179e2d241d980fb03363f442dc82d12146309a7dfc6f90df61b5c28a827b1f9a446c06286f50dee3efc5b28c2d179e30bc27e83b3184e12fc851873f1e6614ec16882e7183212044844fbf8df21bec36b827b1f9a446c06286f50dee140427d913117b2313c61c83b308ea12fc39f853b16260b9c7df4fc593ea0bcc37c80c50de6030c3d686af0df609ec36b86b30cbe0c9c88d8fcd206a075c37a86f716aa2ddc5c98b85076611d450384fb171212fc39f853b05ce2bec7dfc2d11211281e02a908493eb1eb413d80c501861bcc359865f064e446c7e6903503ae01548958a0716ee2e4c5c28b8f05de27d2503c32722561eb413d80c501861bcc359865f22363f3481a81d700aa07c48ad8c151816304c4fac4750a0223163a2845c8f5b0c9c88d827b1f9a40d43fc915b0f5a231413d8fcd0ff2456c193911b206a075c02a86f30df21bdc7df8a07016627d43b18b5516ee103c40483b3135226943e686751fdd27d60f9832704f61fe47e6915b118a3efc88d903503ae0154059875f101a1eac7e2870917b2300414689f5174d3f1688d827b1f9a40d43fc915b03ae015405987650ffa1edc0f788c507923f1459f83b3166d3f1688d827b1f9a40d43fc915b03ae015405987650ffa1edc46283c90ebe20343d5874903de0c9c7df86fb1f8a2f24886828d005e0b94191806510fa05348168b229f8b446c13d8fcd206a075c1d9803d055e40da7dfd11b04f63f3481a81d700aa2e545ef81f318a23f14059875f101a1eac88589f5859e0c8a462c27b1f9a1fe48ad8327223640d40eb80c500aa1bd446289f516e22e5487c81ef03e62d4c62880fb1f8a02cc3b08763101e20243c187cd033616e461e84c31862104c20d8f4788b211a461249f580aa446c13d83270ff23f348ad88c5206a075c06286f513ea3d1c33a8a0701661d8c40487cd1fde3efc5b384c316ca24f6209841b127a11627f7ca07018a015437a87090d2a3fbc0f98b8909862e14209841b08b611a45c04fef818a015437a8c39098630b4209841b1fdd281e89f8505140d3efe1d9911b04f63f3481a81d700aa))) (q (ReplayFast.packedGroup 6 0x11a45e64c03884e075c3b188090eee2d1c2f381ff225642ec8b34b478ec620243bb813904f6446c0eb805504020dd45be91690272031437a8b4f0b722d2c2618b3708362d1a09cc4271f7e232c88d827b1f9a40d40eb8055027207ec8b38bcb182e0bec0598761101e1f545cc905118192e6688d827b1f9a40d47df81d700aa109c4658c1717960bec05980c50dea28362618b37083630220c4c6db0312283434981ff0d2607ec88b4b3b8d2607ec13d83751f7e446c7e6903503ae0154059876310121ddc5be90bb16851a4e0d884271f7e232c193911b04f63f3481a81d700aa2f2c60b8b7f05f606cc0da80b316522c1c3b089271f8e203c5cf82cd0e6e1e9434945f38e1217ca213c27b1196446c7e690351f7e075c02a909f0166234c2138b3383de2cae0f99116963302cc584c75f101a1d2403448d39196446c06286f521b6130c59b841b16c5109e213911b04f63f3481a8fbf03ae0154465909f01661d943fe87e70ec620243bb88d317be2f545bb8b091fde2f6438486110bdd234e469911b04f63f3481a8fbf03ae0154465909f01661d8440787a50f060c9c1d9819500160adc16690429613109c88d827b1f9a40d47df81d700aa232c84f80b30ec620243bb875f101a1f6c06286f517aa2ddc2378fef17b216e43088bd10a4a2bce26284be91a7446c13d8fcd206a3efc0eb80551196427c0598761101e1e943c180b703622bcc4698b1b16120ecc556819b001603e415b8b2b059a012c0494b0996ee06cc59148d395e606c4213911b04f63f3481a8fbf03ae0154465909f01661d8440787a50f060c9c05b8b190766234c0cd8c0300162c2415b82cd01263f142378b10963306c4213911b04f63f3481a8fbf03ae0154465909f01661d7c40687db0e920c9c05b8bd516ee11bc0da8b01124e011c04a8b99098a00bc292820900cd2bce0d8911b04f63f3481a8fbf03ae0154465909f01661d8440787a5064e0c640c688d318062c64001802f15e62e6457e9127056d2c66213911b04f63f3481a8fbf03ae0154465909f01661d7c40687490dfa1be4599864103fa2cec58c8b8d16722c74237814d00cd2c660c5911b04f63f3481a8fbf03ae0154465909f01661d8c404877716312cee21386f90dfa2ccc32081fd04f63f3488d90351196427c7df81d700aa02cc3b0880f0f4a063419387631012234c601818b03621ddc59d4b3384f63f3488d90351196427c7df81d700aa02cc3b0880f0f4a063419387631012234c601818b03621ddc59981fd16762c6459c88b716392c660d990bb16312cee88d827b1f9a40d40eb8b3b21762bec5bb90d516e52cee59f8af5167643567e3823d226542ee02a81510279300e0da8b7716e608f416982b696670c9c4658fbf223609ec7e6903503ae015484f80b3084e0634469818b03621d8440787a50e6e0efc06280bd0dfa1bd437d86db0402300c0d981b5166603f458490d5217643bc2bc84310986009c27582391f8e00441668419056e2f42877c0fd0dba04bc09a816106c92cce37986f716622cd459986110e12275a86ac32704f61b7407e8163161204b41488364a177031405b86f5097e025458685b916252c2613d8fcd1196427c7df911b206a075c0278047155a2c22601c27b1f9a232c84f83bf1f7e446c81a81d7018a1bd45ca8b77171e2ab48a28b810836130a469c28b04f5109e88d827b1f9a40d47df81d700aa232c84f80b30eca1ff43f3876310121ddc21390db11a642ec5ef48d39196109c86d911b04f63f3481a8fbf03ae015484f80b30ec2203c3d283b318060adc16688d29807232c88d827b1f9a40d47df81d700aa427c059875f101a1d241938003180611d403448d391a6232c21390db076609ec19390439f8a40a623a8c038522300a7e2d11b04f63f3481a8fbf03ae0154465909f01661d8440787830ebe20343a48327016e0a2c0348001005600bc0ca8b7320522bf2556c0552109234e465842721b60ecc88d827b1f9a40d47df81d700aa427c0598761101e1f543d28783016e07bc0f988d3208e307c5a78c511872105c07d8675032a0aec25681b1059a131403f80991625234e0f981ef1196109c86d83b3223609ec7e690351f7e075c02a909f01661d84407878311a6013c0259047169e2ccc58980fb036e0652469c1f303de232c21390db0766446c13d8fcd206a3efc0eb8055213e02cc3b0880f0f4a234c11c82bd208e4452469c1f303de411c465842721b60ecc0eb911b04f63f3481a8fbf00aa427c0598761101e1e0c05e88d3004e03d40ca81b120861f543d290ef18722c4c20c910091a7232c21390db223609ec7e690351f7e075c02a909f01661d8440787d50f4a1e0c36c86db0032104c21190d511a643bc55681f315852ab655681fd15852ab655683b3223609ec7e6903503ae01540598761101e1f543d2878301f606540d890431f8a2bec5c491018cea0aec03f84ac9f8b0c9c13d81d700aa05447e250ef87660c9c13d81d700aa31440f981fd172a2d4c0a88fc5220206c482148d38db6179c46981ef0b21436e13d8fcd223642f601e90b516e1234e1df81d7016e234c0d89043217a06d48a28b94a17b2c3458b85b9096319d42585043816e410a469c3b30dfa1bcc37b8199032a16e40058c3d056e1c2416688d3217a074286ac427223609ec7e690351f7e) (q (ReplayFast.packedGroup 6 0x1bcc02f8c030a161abc3638fc5212e0324877cbeb17a20efc37c86fb0dee03c40738b89081e436e58682e721ab0b4448350978dea410c25f4fc58df61bdc16382cb0192090c7e24c0380be0ac409c86fd0dea1bec4a682f91806143c25f84c3128b032420d894509dd300e2dc81e500ee01543798c3501b213dc059876310121f3460190518d66197c61384f7201f01547e3c46f08b9300e03b85b9186a03640f2805509ee02cc3b188090f9a1d8440787a50f061d7c40687db0e9202ec613846f168a0adc59d8195168f003422c4b4580aa458259dc1b10dfa1bec1668b3b0126026402584e8967730d427b86fd0de61bec37b84eb161a01fc4e185e90a4925362dc81e500ee0d247df8bcf168a2cea1a4cc3509ee2c2461342b1832206340c982b1129a2d1c05f83150692304a5a3cb4f02721bcc37b8b4718260fac1f68fad171e115c6004b518d6a0ca25a3c6f707660d245ec801d059525360c6819100ee01545a88b470a2a300c1768309062a0c3c4fa8bcb129a2f8c066802b05a2423c0404c03968e142c09c86f50de61abc60184bf0986150c7dac01f0191300e5a3850b0de61acc32f86af0d8e2d442dc82b1032606340c8807702721bdc2138c0d17d630ec1f580d707da3eb45c4907b1f9a2f4461382ef0a0240da5a3cb5100ee1bf437a86fb1806143c25f84c30826106c277807d1f6a0bb418a89f5168e302a7dac6fb18061bd428784bf0dfa130c20d84ef003e04e4064894581ca2512601cb510b720ac40c9818d02721bcc37b8427181a0c541f583ed1f5a2e2422b8bfa96a316e437a86f70766300c00e801f017e03041658b508563064c0c8805f05620d248298c128e77310c03b84f30e762f6417b90228e77310c27980770dee0b1c54a833717e10d2603b81390de61bec37b83b317b23f3418782c71f7e0b2c5e08c390472090c17e8ba7005e0d24621850b1f8d0d2602a80d909e602cc3b0880f0e6e425c61642b180be300c1588c0b213a1bdc02f8c030562302c18a81390de60fac1bb85b90dfa1bd437d8fef0a1e12fc26180c90d5e106c1a48fb509dd0ac602f8c030b72064c0c6819100ee015437a8501201e414428a850b213a27d460680cd005612fc26184c50826020c3ab87551012203c39d876100220ac4059509d8a161b6437983150d660e0433650518b72017c60186fd0dea1bec7f7850f097e130c209841b09de01f482882ed062a2dcc4fa50518df616e47f786f50a1e12fc37e84c3083613bc02f81390de61be435780c901ca1b5a807c05f02721bd4379900f0a162e645e88bcb097e0c5435790438a860322807c05f02721bf437a86fb1fde143c25f8fbf09862f2c20d831506ee13bc06480e51f693fbe606837717f5300e2dc83b318062f3c7df8c269f8f1abc06486c71f8b039c1754fbf8dee0c3c16580250dea143c2614c03876616e40c6819100ee04e402a86f50a022cec5a2851501e2142c5cc8bd1135e12fc066802b0192131404182ed211d2d1628085b900ee04e437e86f50df62c2428784bf09860094209841b09de2d140718b7301920c3c5ea4b0980aa1bdc5e88c351f9a0c3c06c8b08967714042dc807700aa1bd43798b3b0a2a142c5cc8bd116ee26bc25f80d50056131484e82ed05e61d043574b998a161b643798fcd061e402a59dc5010b7201dc09c86fd0dea1bec37b8b3b0a1e12fc26180250826106c277807d168a2dcc4d78b81861e0b2a5b9c077168f0364237900e968b1bdc17682f301920b2c0728bc69677015437b8b8917a230d406a8fcd061e2c26165846f1776090c17e8ba304f702cc0178b0882731bcc06180c5223604e406b80cd01b209ec5ae8af716d21cfc40890da96671bcc3578be70d8e30a213dcb3304f52cae589873f18852b0e58b873f188d27d66098c0f160e16e48b149af97b22c045ea85b90e7e2f423a0cbc70d8e2f5213dc13901aa09ec3a0837516f91d0609c80d5019a2bec06c8b8d0e7e2e2413d8fcd16ee26bc5ca86750dea1bdc5bf87410766105c4e78b810946137c4df4741827203540668afb01b22e3439f8b8904f63f345bb89af172a19d406b8b790146446c81a8b7f228a0ecc5c781fd167203ec3a0828b16e51d0602a802f047a1d0415e49af8272035406280c30de6452435748d38766066a465cc31170a426427c81b521450c9e7e68bc884031da4059413982720c9c100827a8d2716e45614427969e16e45a5420185222fe20ebc1d705f2302a0ebcfcd179d062684f8fc68273446c13d8fcd206a075c02a88cb1f7e04e45b88b5b11a60bec0594139884e232c13d8fcd0dea1bdc4fa81890402273c09c81ff1796305c5cc8675181904e609c9116840327d40c48139084e075c02a8693040207fc89589af168908064fa81391f7e232c88d827b1f9a40d40eb80550402029c59580b305f63f1407d8b3e965727d45a3469393ea04e47df88cb03161a4c0ff8fc5167527d609c8b2a8313062409c84271f7e232c88d827b1f9a40d40eb8055180627d40598fef222d27d609c8427223609ec7e6903503ae1d844078783032e03ec4fa8b44980704e42138fbf1196446c13d8fcd206a075c02a8193180602cc7e28fef83fe3f1e5e582fb182d3f1613d8fcd2236075c06280550dea080405382fb16ee2cfc5ec85b921762f443bc84c30ffa104c20d87cf08b2) (ReplayFast.packedGroup 6 0x23d428a873f079a01dc02a80b30ebe20343a986f5097e13140c68087150a2bfc59bc667121d23d637e86f30df21bec37b84ef0da6024447a818d13ce278434589e891eb1bcc47a47c580aa30c43e28c24935f445437a88ff018e130c20982ed031e2f3c5ef8b73226203344d748ffa22a063c88281e500ee015437a912b11fe3f345e7909f016645447998b371799454e37c86fb0d9a448a8a8cfcd17aa441403b81e500aa427c059876310121f345ef900f0cc22f6a895c1390dee032c06b80cd01b226bc165801d0192141c5f690f3162123fe0c783bf12721bd488a86d90ce244140f2807700aa1bcc37c86fb0dee02cc3af880d0ea644ac3849131058e0b2c16680250986130428384c511fe06344f389e10d1627a436990f3228a4526015808491ff1314166805501661d7c40687530db219c437986f90df6021c8a290f301221b4c47ac8ff11f61a2c47a514596222bfc585846f2267199c50351318e12063c882807703ca0efc49c805501661d8c40487cd0ebe20343a986f5222a1b6433886f30dee2f3c5d6866713c206348078bd5135e141c0158af3010544ae03b81390dea1bdc5ef82c705960b34012824309822eac2628f43005e021458b4fc581aa035c7e28b88a24f10045fd51238de61bdc4f386d913d21a2c88dc66913c144562dc8abe93af18444eb47b385622eea1a4c37517f50ac602a8fde831f01dc09c80550dea0ac41a4818f0a1e12fc7df84c3185a13145ec84130836307c01884690f66310c39f8b13019a444c176830906262fc45e082d1047e0adc03487a78e721e9a889c50f0dea130c00f86f3212f425c35747b380ee015406c84f50f660bb418a8c1303c62c623d9c4f501b21bcc35786b30d6a197c2938f412201063e1a4807700aa30e40c782ed06120c4c18a830f17e22f046098bd901ae08fc0f18c2d09f63f843328c4e831f063c2858349187201dc09c80630de61abc3638bf11676313c5ec87b303c640f4609837707020a9a3d9c2ef0de61acc32f8c2d0e67035c27d9036831f0d2461c807700aa310c06c84f3031e0bb41898315061e2f046098bd903c6408a0c7c3491886036409c80550de61bdc0c786af0d6a1ecc5ec8733015a078c81e81d918262e3c1f5900907020fb45f88bc11ef30ca47bc8fde8e671bcc359865f069230e48868c130e6630b44a6c4f300aa10644a6510d8de61acc32f84f301b201dc02a82f901661d843b1880f10121e0c3d287cd095230b4880c055129b11bc22d47b38de61abc09c86f90df61bdc16382cb003a03241a086d6831f0d2461c8c43017630b420c846f0f66304c0c78bd9129a414e829903c98473f7c3cb903b16a3203432f87ab16a21aaa4a6c6f702721bcc1f5846f069230e420c84f301b20ac403b80550e66116c32f86ab0d6a25341778bf1135b0fdc600494d89e602cc3af8761101a203c3ed87a512991cce61c84f301b201dc02a87cd0f9e20243fe87630ef202cc17782f717e22f048048381171e45a4213418f82721bcc37b83eb1886036403b80551f9a0b2c5e0823904862e9c01780690e9220343998011031e1cea3d9c349185a11bc20c80bb09e60364158807700aa1bcc0f187b317b20be4059875f0ec21d8c406880f10121f6c3d287cd08b6197c35586b5129b149c26284a5098e132415d8c1f16261ed616690868f67015437b8fcd05962f0412182fd04f62e9a1a4c07703ca1ecc176830906260c541a48c0b17c62ed44a28c1486930d2428a87b3061e0c4c18482ed018e16e40f282b100ee1bd44a684bf0e7e133c2618413210a442c3da853f0a7626b46118c19090230ba611c47508d2308a3dac0550de61aa432f910117721ed45f3510180aa14048499100a217035c0668b02a20301543e6879b08b611a45f78bb6a10b079403b8055135e2f3c5e680cd00561404885494d86260c241768beb177630ec613894581ae140433290368f6b08fc37986f70d52197c13c8fe10f3617ac40489e90f4e1ed415b831d07910d263d9831505da031c2dc86f50692302c6068c0f0986104c5b943498f660c4c18482ed018e16e40f2807700aa1bd43798349128a12fc26184c50826106c4a6865f0d521ad48808bed1852306c06b85012109442e2348b18a203079403b805501b213dc5b980b318321d7c23d880d21df1f6c293494d83ca01dc4a68bed1852306c06b85011fdf11a4503494d83ca01dc02a80d909ee2dcc8a98bb8928b015461a8bbb01b213dc81147b38b72079403b813900aa1bcc37b894d128a142c35786b50d8e2cec6018c0d17a22fac1f580d705de0fb419487b30fd61d9c0598501184d300e37a8c02928b04e437e86f50df63fbc4a290ee935b1bcc37b89b70bd226b2877c6f31fde1abc4a685b902721bdc60683eb20a21be437d86d6a0a30cd41fb8fea9fdf25342dc86db0a1e3fbc2c84fc5a0122faa4a6c5b902721bd4379894d0a161abc5a28c038986007c84b4b458272142c37986af0d8e2cec87780c900c242c259dc6f7059600747e2494d82721bf437a86fb129a143c4a2c4bf0986007c4a2494d86920be460185b903ca0ac403b80550de6109c61a80fb01b213dc059875f0ec21d8c406880f10121d243ed87830f4a1f340ca9051186a036405d8c2708de2d1459d82b6869316e40f280770dea0d244a6850f003e130a601c5b90272))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4e0438693187127d67b78bc0935b04e437986f7060e26b41f549e180ee04e402a86f30dee3f341868fdd17820b2c1f582cd05fe08e41f682770f3e1e5c3f5880d0ece1eac059832303b22fc48048b8e93af20243e6906e909f199c22f469d9fa2128e16682c9047209da1e6d1490102128c1e4c18b0021021e0c78139222a021c42783c9079a035406680d913ea0c4484287f8879b021c0c79115109e0f244d782fb220a079403b80550dea02cc3af87630ece203440487eb0ea61f6c3e687ff079a1fe45f18c0b0a52303c7f789f48d370b447a345298a521aec2d8869a879b063c882807703ca021c88a884f079226bc17d805501661d8c40487cd0ebe20343ed8139060a2dcc1e6853d02722dcc37e86f30df21bdc8b189e713ae16c602a86f508de403c34585b0879b04e41828b7300ee079417d818d079a14f6607837517fd0f36182805501661d7c406878b02722c6402a80b30ebe20343c587db0ec620243e68305079a1bd423789e10a7a16c629384c508b2104c260453d8de61be43458a2f15762a9453083750b621bb21e6c13916e61bcc37b85e922c6303c1f5908507da08621e4c1e500ee0ecc1e6830522a21bd41e680c70986106c209830505f20aac88280550de61bec37b80b320aa1d8c3b287670e1220243fe87eb0f9a1edc3ff8fc70792448c39f82e71226305c34e853d063a2f9a60bc6f70de61bec4f386f90d161b3c4f4453d80aa1a7422d831d08d22f921e6c3cd019a036456187090a7a036409c8061019603242838c29136f1984622453d8db21bcc37b911a879b0be403082ab0dea441409c80550de61bec37b80b30ec61d9440487fd0f9a1edc1e690550e120f247e391230e7e3ccc2838c1705ce12fc06489e9122614f418e8be5136e11a45f351238de61be437d86f70da62fb482689e89f8f1bcc37b89e7220a015437c86fb0a2a1b4c4f4868b0d763f1c5f35055a20a0be402a80b30ec620243e6875f101a1f6c3a986f30df21bec37b8c3117ea415428a85290da627a4862c6bd18a5415637a8ac3188e3fbe16885071e8f2bcc8a443cda20a015405987670fd61ffc09c86f30df21bec37b8b73079a1c244f38f470d161b344f44f478d3a1ad489143cd82722dcc882805501661d943fe87b70ec620243e6875f101a1f6c6188c470a520f324f0c46f140d213e0439115031e213c4f08f4701ae033406c89f5060e44c27a3c18f222a021c42789e10dea031c261841b08260bb488281e500ee0154059876310121f34862818f135e01546058bb5229630224f0c6f5018e130c20d841305da1b6433882ab220a079403b80550de61bdc1df83b3062e3d1c05980cd01b2428c561870913c2199c82a4f478db219c437986f71e8e1c244f089e70d160ccc4f44f478ec620243e6910500aa3d1c618484fa22a04e44278fef01aa035c06680d913ea44c4842cb7320122e327f7c087031e213c7f79085220a01dc0f289af05f60154059876310121e6c501809d1769421604e8c0a9fdf063c882807703ca021c42789af05f60154059876310121e6c3e6875f101a1f6c88a86d90ce204e437e86f30df21bdc5b98fef22c642144f089e70d16459c4ebcc0b20122e1432089d6a2cf11bc3339107176a40245ba508580ee079417d8055016606348429092a2c704e437986f70a524586605915f87d645161fb8bf89fdf3fbc61450858ebe20343c58139210a2c666058b19201218445c2509382721bcc37b88f3976a23cc1f550858ec620243e68667201d2dce37a8b729fdf0bec02a8a0317792c6637986f718160fac80483ed04322e12427c18f222a021c0f2807707662c6438486f30dee279c36c867113c21a2c4f486f90df604e460b884f0da5305e2838c02909f1c2437986f713ce1bd436c867113c21a2c4f4884f02721bf437d8c17097e130c0648c031f6b106c07284ee982f1c2437986f713ce1b6433889e10d1627a437c86fb0a0e1b3258ccb19019a03645614b19978a08fc17c86f50db219c4882805501661d7c3b08763101a203c40487490fb61e943e682b716322fd43e282d108362c5c26c84c096331bd4618910502722c642948c4716e7141c0798fb5098514a602a846f0a512c6637986f713c223fe3328c528a531bd42f484590a4a104c26284c0810f1b6c04385291f9a2f2c47ac3810b2114a60c78087135e445488281e500ee1bd447f8529018e0bb418683030986302c5da8be30836199c06b8fef181114a647f818f010e26bc88a81390de61bdc895852912720bd417f83eb175e23ce1fb8bb28a531bd437b82cb004a130426284c30a0e0b1c16686d90ce244140f2807700aa1be437d80b30ebe20343a987db2292451426c90f301221b4c47a85e911e223cc2948bbd0cce30a2478c68d0d22413c0c688f0935f029c60b48ff810e44540c7910503ca01dc02a8bdf175a2f2c17f89af2256424c47f49af831e2f7c5d682ff179e445437a80c70986104c20d8b73210923fe3bb9045167e0ddc5e44087a22a063c88281e500ee015437a88ff018e0bb4261841b010e3f341828bcf179a2f1c018846901ae2c62043d1150dea23fc06384c3004a0bb437b89af06060b24043915181ae0364898d10b0e7e2fb2043c2cd031e1bd488a86d90ce2130c20d84bf220a079403b805501661d7c3b2880d0ffa1d243db87c50e12) (ReplayFast.packedGroup 6 0x182c30681e300aa13ec27a9099189230d479c8623168a2e2461b830902b22fac1f7806b0e7a086a55fc32305f2078c03b805501661d8440787830f4a1f5455f91150576309a88acabf06460be403b81e300aa02cc3af880d0fb61eac1df8087176e30c488a91118dea1bcc09c860b0c1a0c4c3578c2f215e4442617c30506321bcc59986af0d6a14ac2438c2ea22b0c8c17c807703c60154059876310121e6c7ef8bb89ff7078c03b9080976f14446184abf86460be403b81e300aa02cc3b0880f0faa1e943c18bb705762afa624c47308de30dc3118c3495670154256c00500d10aee1d982f903c601dc2548675095a0af415d84c5001608f41668195036201fc5558ab31883012404d4bb7810e1bcc37c86fb1ff631045db8c3d0a220c4c3578b450dad2ede19182f900ee078c02a80b30ec620243e68761101e1e943c1808702721bd437984a9222a031c189860b08b211cc2378bb698833fec19182f900ee078c02a80b30ec620243cd8c4117762fbc3328c3a98830c8c17c807703c60154059876310121f343b0880f0f4a1e0c3af880d0f560aac1df808702721bd437984a909462cac5e6860b062e116422f847508e6197c35486b51882188c6244c4197da3104313910f17193fee19182f900ee078c02a80b30ebe20343ed808702721bd43798ffb060a445461e85110d5e2d1430586b5186a1834890511586460be403b81e300aa02cc3b188090f9a1d8440787a50f06021c25484a317993fee04386d90de63fec61e85110d253fee19182f900ee078c02a80b30ec620243e68761101e1e943c1808702721bd437984a909462cac5e6860b0612311c22c862317af11cc6264bcd8272015437a86f31656182c22c845f08e6197c3598bb7988e188c6264b2b8a12144462344a380aa44c2191c1e3010e01dc37a86f717ae143425f84c3098a009420d84a311aa3efc16582c906060b345958c3117ce306427c803121463fec1914b2b8a0613d46128ac30f8a00c486e808491ab1bd428684c308361bcc09c860b097e0efc0c286fd0df22f3c5e6850309ea11a45ef8bd50e7e444c79c8539160207441848b77081e06d45e383ef11a9128e37a850d0986106c2098025077e015437b8b2b1f9a3efc1658939060602cc3af8763101a20243a487cd0f8a2edc2518bb8976f015422c845f08d2199c5db4b2b8dea1bcc09c850d0c161834261841b082612fc2628055179e2f3459584690f921f3440688090fb61d8c29280b317aa0bb4889909e97af021c5eb9099222a0c040f1808700ee0154059876310121f348948fcd17a22f3c8a8cfcd00aa1064595850917aa44c62378458965704e402a86f50de6182c22c847308de2caa894d1150602078c0439123079244a4898514ba1022d2a898c08703c601dc5dc830100aa02cc251c76310121e6c3af880d0f560c0402a86f717ce128c191c3010dea1bcc191832507de1aec895cb851e7230a2894c30100ee078c02a80b30ec620243cd87cd109e2eec83c8279001e117a427c07700aa02cc3b188090f9a04e437a86f30832213c7e480c70c161164239846f177f2efc3118bbc9f931d7c40687910dee0b1c16582cd0472090c7e48b96909f106402a80b30ec620243e6884e879b08e47f043c980ee015405986f70606439c58c82c705960b3411c83c9079a309a57ec0ef0c850f363b0880f0e6e1d7c406875300ee01545d08b0b005e0f321e4c07700aa02cc3b0880f0e6e1d7c406875315fa00bc5d18bbb15fe10641e44ba380aa307a57ec761101e1cdc3af880d0ea601dc02a8ba315fa106401583c987920202891c30100ee078c02a80b30ec620243e68bd1175a2f3c88dc05520dd44560438bd7187a42645ef8fcd077e24e40f1807700aa02cc3b188090f9a30c4879c1390dea1bcc20c90f308e611bc6268c470a12188c30550f380aa11627b7c76310121e6c5ef8fcd178a0efc49c8055225208ec13b4bd783c601dc09c80550dea1bcc288860b0c1a3dbc7e683130d5e2f3c82a86b517ae2f6c3e487cd08ea203440487db0ec614ac05982f30e813dbe4f0904b1ede41568298c27179e13cc5cc8c28a0a713ec27a8bd1173230d2825c2f305fa2eba7b7c51103c601dc02a86f301661d8c40487cd0f362f5c5e78f6f1fdf0c3c8964fc78de61be437d830f0d5e2cec36b4f6f80aa1bdc5dc8bcf061e41d25ebc6f50de604e4288860b00aa2c2420c845f08b2197c239846f0d660c3c595cbd50c462f5a584cbd117322c224f0c6f30a221b64349c3092015063e07780c8810f063c0438693185a27845958a071826414c4facc5113ea0bec281807700aa08fc60fc6671fc1281e595807703c60ecc5034b2b819a03645954a0798a20bec60f86f5185a140c02a80b30ebe20343a98f6f17e2281c4f48c430e7e141c34d8b1293d31bcc37c86fb0dee145435d86d313d21a544f14f6f983e3144616850305f60154059875f101a1d8c40487cd1ede1d8440787a50fb604e41828b7318863f1c8808661189d3f1e17d86f50826003c26082bd098a454c34685269edf3144616850300aa412c5e049e1831e021c6288693185a140c03b8bd91f9a2f0417f86671f8e278460981e31edd3f1e0438bd90d26035c895830317e13dbe60f8a071859307e37a8c2d08d211bc60f8f3318853d1e3388c178cce277258cc30321e5)) (q (ReplayFast.packedGroup 6 0x4e402a8693135e140c0c98f4113be1f344048763016607640c3890917122dfc7a1c3072109242637a86f31e7240246074187814a027c34989af0a0601dc09c81931e82015404389df0f9a20243b180b3030e06440ec87c9101a1d4c0c286fd0dea1bcc37b849d1e8626dc03e802b0106129448488d11e7207424efc5030dea1bcc09c860b00aa277c20984191e8e41e4624845c9e8f1bd42614f418de61bdc17682ff12720fac5de83f701e62efe7f580c893bf140c37a86f30272182c02a845908be11cc3338bbe8327029404f8693135e140c37a80870de604e4305860d00ee015423789df0972064c3338f41176a0bec80480b303b22dd20c9c055013e021c37a86f30272182c30680a50d2626bc23789df0972140c36c867100ee064c5614f418dea1bdc83c866709862eb401290029587140c82789e788ba3d0429544b98a061bd43af8763101a20243ed87cd0a4a116422e84c5082612e483c49df88de029404f8693135e140c36c86710dea021c37981390c16183403b8055083211643e487cd101a20243ed87630a561494252818b0327064405982ed05fe424a0c5c6b50de61bdc4f386911361027e05280870a22027c605809d02721bcc06386f7014a458404fc0a5010e1444284809f181e027409c86f3018e1bdc05280870a12027c60783eb07ee2ffa04fc0a5010e14440c9809f0ff22aea04fc0870a22142437c86fb03261b4c05289af03160bec237850d09e201dc0c280550db21bcc37b8671013e19d447980b3032226c44f3869113c5027e02a8beb20f2027a479c76310121f341a4c46f00aa26fa0c9c0a5010e14344798193069230320c9c193014a021c28889af0316142437986f90df61bdc33a89e713be277434886cd13c5277e36c8668832723cc043850d018e029409c86f30dee06340c989df181a0fac804838107da2e247d68b4a93bf13c403b80a5010e14444d7818b05f601540c889c381661d8c40487cd08de26fe20c845891e70294043818b0a1a031c09c86f30dee26fc4798c0d07d60fdc5fd48f3810e144436c8671014a26bc06381390de61bdc33a89dd0cce23ca4dfc0a5010e14444d7818b05f613c4063807700aa0644059876310121e6c50190928317021c28880a5031626fc7e687f9179526fe04385110a121be437d818b0da611bc05289af0a1a13c406381850db21bdc33883c9058e0b344278191136226f633389e9175d26c637b904f13bd213e251807700aa213c5f586bb1fa1128e17a82ff175d0f2602a8063178e2eb4333908c831702940c58fcd1fae2f2a0c5c0a5010e14444d7850d0a1213c406380770272015436c8671031626c425183c916322f2c5d6900905fe446c5d487448793029458383c92012076457d44a38dfa1bec03e84c909d6128a4d8c6f30dee2f4483c8c0d058e413c1f5833f13bd128e37986f7137e270c34a89bc8317029427880c700ee04e437986f703220634251818b07922c645e583eb07ee2f221e4c0a5010e14444d7850d09e22c041e48afe894702940438511135e14342788bd117760f2617f83c8831700ac20c84c901061d5c40487cd0945029604386f50de6062c06a80d9014a44aa24ac50918510296043818b01aa033406c8f4701ae2afc4db83b3019604e403186f50db21bcc37b80a50c1644a43498f43158619c439f84bf171a2ef426c86270cce2f9424a89b0a253018418280c8814b021c28680a49e8f1bd43798b111e722bea7a1c6f50db21bcc37b86930ce2307479c8b89172a2dd433a8c16983b30d4623867512112afe37a86f316f23ce45f649b78dea1bcc4da8f3916ee2c6457d49b596222c645ea445b97be2c6458b40a58316036406680d7014a021c02a8509165630d45f68b1108322c645ea82bb101e1f2c4da89b708b526d606c847518890aee3c187a50faa0aea484c6d90dee3d1c5de418b83162af224fc6f30df21bec28a84f918620c8e18990aa8317062c37a80870de604e424f850d0c160c8c1d982f90df21bec28184f5157e1eb41898a85222642aa3d6c6f50a1a130c20d86f30272182c25f83b305560efc37c86fb0dee1a4c7a1873f1e72188c29f853905ce103c3d68be5136a242418e899c97cb11cc2348c1c8f5b1bf40c281d10dee2f945818b7908d21eb27a1c2f900aa2ef460d803108d201a43a4880d0f2e3f7a55fc6f5010e1434261841b0de604e430584bf00ee061437e86f7184a3d0c5618c4708d23ce429c8b9503a21eb20c5c6f5010e1bcc09c849f0a1a182c30684c30836104c25f84c506460be40f1807700aa02cc3af8763101a20243a987db0f9a2afc60c803103162ee45428be72252428c1688084a25311ec2924a858dea130c20d801f097e1bec1828b73019203947a6418b893e1bd4043850d0986106c37981390c1612fc262841306460be403b81e300aa02cc3af880d0fb61d8c40487cd157e30640188761101e1cdc3a9860d047e3fec0088b49031616145428c2b090a149255fc055094611642398469183a188c60d449f810e2afc88a8c27010e0c8c55f91150dea1bcc09c84f10c160ecc37b84f3093e129c4df915321320c4c59983192251454e27891530d2642628a9c3bf0dea1bcc37c86f718522f9c79c8b85081e44c61f789a4a2531bcc37c86fb0d5e448629f86d68d271b643798692a22b1bd4379813909e2) (q (ReplayFast.packedGroup 6 0x131425784bf184d12be0438077156613242588b0b16322f3a1a4c05508de1f4a002c1e3030e01dc02a85110a1a24e4059876310121f340028bb906922eea002c07703c601540598761101e1f543d2875f101a1d4c28680c7010e1bdc5a3846f176e309c58484af095619d4002906a968f01dc0f1805501661d8440787d50f4a1d7c40687490a2214340438b47184e2c2455984aa968f01dc0f1805501661d8c40487cd0ec2203c3c1808721020ecc5a3819aa10301dc0f18055016644cc7b74187830e4204605511b89ee30b2840d081030e021c09c869322131bd436c86f30dee30b461886710e1229dc4ea8a7b10e21a2c1d98a7d179e42ae18190aaa1830154059875f101a1d2403480031fc142ae37b82c706830d04064509d81de08ba840d0811575424e25884ab1796132458c8b06a103061c02a80872102216a846cbc10be62f12842c04b0129216e06380870dea1b6437986f7185a30c4338870913aa29ec53b83b30d162f3c42d8a7ca103078c27880c700ee1bdc2878c2717720bf4059875f0ec2203440787530f061e943ea8b0909560014254906b979e2c641638b0b059a0212584c2fd017601dc26284c7099230645858b1900962f3c89a8096830f01dc02a84f508de061c349893920d6304c0f28b08a0d7061c349893908de13d403b805503c62c26059876310121f343e94afd975a2c6457f4ac38a2a1be437e8641010e1bd437b8c51172a3dbc30891088fa7116422e841308323d1c83c8c3c830f11bc27a807700aa061c6098bb503ca1f4c4d789390cce23123e9c4f5010e01dc02a850f181a10643e9894d0cca30523e9c7cb0f9a203c40487d50ec612ac05984c905ee1d765838b191795061e27a851500ee01540f181871272144c059876310121f343b0880f0f061d7c40687db0e92078c05d846f09ea021c03b813900aa1bd422c845d0826001400684c100ce066c0cb84c502920ecc0d885251ede18341048667045e2dd20c3c50f03c6031c23784f500ee015437b80a501660be417e8b09175a106458c82c708b22bfc16687d309921d748a440a580aa1d843b1880f10121e0c3e68459013f078c0438077001a10640cd83b31611021e09c86f30dee021c052809f0196035406b80d90fba2afc183900907d62e341fb8509177d027e04381390de61be437b906b013e2bf418887f907d60dd48578410813f41ac56181870272027c61480f3225141ae8408afd20d62bf404386f30272027c37b8c03060e03cc1f583f7177d4206043809f014a26bc3498afd209f230460dc9af0de60c5409c86f707d61bd437c8f3921812b0e0c3809f014a2b0c60d904f0ff22bf2827c0a5013e061c5618c1b135e13e47e6807715fa40241c09029179e2d2417d90809837145409c86f30df21bec37b83130d5e302c1f591450dad2b0e28a80870272027c5618afd013a300e37a86f30c161bf436e86f90dee0c1c80483eb0c860fdc2c2838695fb061c0528c0a9587029404f86930a2a061c60588c18de612e637c86fb05eb0c548554187810e1bd43798139013e182c052807700aa061c25c88c1158626bc3fc850317c62bf43ee82f508e607640ac80b30ebe1d8c40688090e921f34033800508b12b0e37a80870de604e430580a500ee1be437d86db06261abc3598f410cbe1b5c85791130c4640a42c6909d17c6447460a87331819230625c8187013e0294043807700aa23044d7850313be128c3e688090ec602cc0ec809d0fbb1bd437987dc918312e437a80870de604e404f860b014a402c56184fb118211cc2348c4915fa130c18a841b0d5e300c60d48c1813e061c25c900b158613ec04386f50de604e430580a5030a1bf437d90b1062a0c3c6078be3181a2f2c39f8f39097e2c1c17381d116fe14e40da82d11181402e36c86f305da402a561c4b9010e1bd43798139013e182c05286d9158611cc57e831520153f5e20984191e8e30d257ecc0f0c463042561c4b9013e01dc02a8ac3095b02cc3af8763101a20243a487cd095a1162561c0a5010e1bd437981d921620c543eecc0f1e722dfa25cc1870dea021c3798139013e182c30680a500ee015427a846f09723f344de89af0ff22f2c5f182fb0d7614ac3ee87df10121eec3e6876908ba02cc0c889e8937b0c4c4f344b988de13d40c386f5010e1bcc09c809f0c161834052807700aa26cc4d784a3137a064405988f3097126f636c8671137a2b0a4d9c46f09ea01544f382ed062a0c3c5e58bb5047e14f422c841308323d1c606453d8de61f243e8880d0fd61f6c3cf852b04f21ad432f86a8830f1bd404386f30272027c30580a500ee015436d8187150a26cc484853d135e42647a082fb205202cc7eb8c0d15fa30d2814c18503b22f0c1c08b7e9faf106402a876310121f3481484589e833f3437a86f30c161b6c5ea8bcb15fb188c1c0858c8a7b0c1437986af0d8e14f24d9c187060a04e437a80870de6027c3058a851f9a1834052807700aa13d423789e7135e26cc6068bd120120bec5c4838103b2452a4d9c0a500aa027c04386f50de604e4305860d030e0c1423789e7135e13d428a80770dfa1be437b841908b21f243e6880d10121f6c3b18525099212947a080b3032226cc894859f15f93d067e682fb1602039489449e789ea1bcc35786b30d6a064e32f89e6830f027c052808700ee) (ReplayFast.packedGroup 6 0x20243e68761101e1f543c180051f9a021c03b813900aa1bd437989ab0c162a1422c8ba1001a234a4d5c08700ee31445ec8a07096230e2215c46f000a0c147e689ab0856304a4d5c46f0272015437a86f30c1618344de442b8a2a021c03186f50dee2f6488683b3085630e21e1c327000a3f34043807700aa1bd41e1818901661d8440787d510222f2c4d784b1141a3032408c327000a0c140308139031e1d943fe87e70bce00147e680870dea1bcc37b8ac30e1227542f783b30c222dda1e1c46f064e00141828fcd00c2021c03b813900aa1bcc35786b510220f0c0c78b7e8787179c1e18a8c9023001418283270de61acc32f86af0d6a3f340308139031e11bc28a808700ee015403186f50dee29a44088b7701660ecc04f842b935612fc261842b092d29a67b89106864f00145348375064e2fe25a1cb4922d22e12556c07700aa2f2417d80b30ec620243bb8b4321a205445be432794d200141c083bf201240a47e6807700aa11bc55680a7208e27d4286832705f602cc3b188090f9a1ddc5a344b1883212c25a3c459001a10640a08b4a864f00141ba832693eb27d45ec4aad8db629a4002838113b129a655d80051f9a29a45568515010e1bd437986f90df61bdc6188bcf0766273c4ea868d0d9a2742556c005155a078c5a34aad800a3f345348189010e01dc02a80b3155a1d8440787d51806304c4d7850d181a10648494c03800a3f34534818900ee01540598761101e1e0c3af880d0e922ab4237808717660ecc5ebc19b000201a25d9cfcd17b214345d0c76310121f347e6915117a12ab65348005155a2d1e1488bf6955b01dc02a80b30ec2203c3c1875f101a1d2428a85e70a2611bc04386f50de61bdc59b83b313aa2ab44d5819903361c2461281b101ea000407c841b00ce2cd42608149009e10dc0974b378eca1ff43f380870be63dba534c51114d629a455e4a6b83c607946094a6980ee015453580b314d22cdc17c8bf6966f00147e68a6917910f0e28a86fd0df2080c3088641078529ae534850f08de02945fb4a6985220012408cb7f05f22dda1e1c6f50de61bdc4e48a6f14d20acc1e18bca813f1d8c40487cd0ec2203c3c1894d2202027c60640058272001440884f114d61a4c18380a70a0630a45b9909894d713c428a84f51806446a4d6c4af17fd20464d68811000a1bdc18381390de60fac1fb8feb17fe27ce07980c8935b204437b8005060e04e437983eb2012021c37e86f50df214546018641135a2dd45e0861114de29a482886af14d61a3405349ada01221c437b830702721bcc1f583bf135a26bc1a286ae9023204400286f7060e04e4379915e935b2c1428a90090dfa1be432089f313592c1609c86f3060e1bdc1f583f720122df24f9c07700aa0bfc04386f50de618445378a690d2a243a408c00502721bcc18386f707d60fdc804881103b22df2408c811000a029c37b830702721bcc1f583f7176601dc02a82ff166d204609c86f3000a0c1c37b83eb07ee142c5ff80052012144443886f7060e04e437983eb07ee20445fc487183ca07645c74811800a1bdc18381390de60fac1fb8bb30a22001437b830702721bcc1f583f71802001428786f7060e04e437983eb07ee01dc40882f713e62fec20c8871129927ce37986f70cbe1994355833f058e2f6a438c6f7060e04e437983eb07ee021c03b87cb101e1f5425584c917922c64582481188de0154059875f0ec6203440487db0f9a1e6c4089101001e09fa408d009060e1bcc32f86650d562e4c35a9106800b001455d44af8de60c244084005800a021c09c84af09e221c434989f311971bd427886f30272182c04381850dfa426461484bf0e7e3ccc79c86230a72074460c88cb185611fc47049f38dea13c437981390c16021c0c286f70a06426462384bf16e63ccc311853906062f9487c89aa90e313c4438910518a2140c884487189e21a4a257c4af000a21c40f1807700aa04e4349893901661d8c40487cd0fa6277c3af880d0f161d2437a86f30c1618346148f390c462e146158159042e44940d881b51742249c58547d38dea1bcc09c860b00aa311c618862317ae1f4a438c0870dea1b6437986f7018e1424288850d165612545de8c350ce2199c53989cd14ee19d41e0868d224627cc53a833f058d12be002808702721bd437986f7095e1a4c5a38bc1177a2f1438480f313aa21c406483b321ed2d1e2578693168d41ae6218bd901e61492474c1b511d12d1e04381390dea1b6437986f70ce24424562866710de29cc4e68a7707661c243468bd9215629d2257c4af1272216c0f1807700aa02cc3b287fd0fce021c36c8671211a078c03b805501661d8c404879b018e021c37a86f30dee2b1433389cd14ee0ecc384907517b112be0f1800500ee0154287850b186a2ef4614841905fa02cc3b188090f9a117c0c3c665188900162578005176a061c04381390dea1bcc5a3860b0d2618344d78c0b0dea1b64379846f0692199c33887c914ee29cc406868d0fb614aa5a3c08700ee14442868c0b135e30343338419129a424c584c7cb1567203c3ea4005800a12be27884f509f21a4c6184005830e00143498939095d149618180c8895f1bd437981390d2601dc0f1805501661d8c40487cd06921d8440787d50ebe20343ed87490c1618346188ffb1692161461584850a4a)))) (q (q (ReplayFast.packedGroup 6 0xbd6384866714ed027e0528515000a1bcc37c86fb05ea001428a80a5031e04e437a86f3013e078c535860b0c1a26ca0c7c6f30df21bec191409f88de001403b8055013e4474256409f800a063c04f904b05e22ed204fc0a508de01dc02a86f3016609ec7df830f225a027a13dc07700aa02cc3b188090f361d7c4068749175a01a40018276831f00145f18bc71f7e063a052c515000a021c37a86f90df609ec7e680a50ff21b4c3d9832b03c629ac4d78bcb0a1a1aec606867514f10cae043800504f63f3405287f90a2a1be437d86d30f660624237807700aa1bd437980b30ebe1d843b1880d101e20243a487830f9a0cac3da83b3135e1aec53e8a790d2a11723dac08700ee01545eb47b38dea1bcc37b90eb17ea273c4ea85138d1a2742195c5150df21bec36986f50de62f2c5e38bdf0d7629f453c87090d2a2f644a6850d17a1029613d8511014a29ac1c0903c814b144413d86db11ea02920ebcbd1167e1064822877d21ea1162052c50f000a01dc02a81d7223a02cc3b188090f9a11bc02a80a5137e30320ebc50f04f63f3423781d684f711bc28a8005010e1b6437c86fb04f61b4c33883c90656078c4d787af0d76144c5f147af8dea1bcc53e8a790d2a29d2289c055175e2424333903a8657001413d809d000a09ec1e4832b055601dc02a80b30db219c428a86f90df61b4c23787af0a262f045da8bc50a1a0ecc479907913611ebe15580050792021c2898bb5135a2f12289c07700aa02cc3b0880f0f061d7c4068749010e061486080690cce00044d790f90335128e5f189ad17e90f2649c84a301150cae37d8005018e1bdc0c2851508de09ec1e482c70596090c17582cd004a01dc02a80b30ebe1d8c40688090e921f6c3e6832b0f5e144c42790f318791ebe23786f50982131426c85270d761f121e4c6d90ce21be437d86d307922f7a195cbaf20262fd411d8ba284f7031c23780050272015437986f70a2209ec05681e514d62f045f883eb07da0cac6118bd88657031c37b82cb058e08e4166901684f7001413d82ab06561d3685682f7175d0cae13d850f00ee0154059876310121e6c3d9807700aa270a13dc6f7018e04e4379827b07d60fb4287846f000a01dc02a87b505960b1c12182cd13ea29a41788bbb172e00bc03487490e9a203440487c90f5e2534195865f21bd29a6063800500aa2fac8098419005e28360348a078e9220343e4845893eb031c37b846f02721bcc1f583ed0f6a0b1c166805501661d8c404879b1fa624268318bae8f6b01543798bc7175a0bc405990c116a21d7a13dc50f018e11bc002807700aa1bdc3da89090596090c0c78bb517c62e7c178827a831f11bc002807700aa412c0c747b58a1e02ec063846f000a01dc02a86f3223a02cc3af809f101a197c3ed86ab0d6a149c05284c5181a2f8c26484c71fa22c1c3da8c089213143c0ebc00500ee01545e38bcb05e6063e05280b2800b04e418c8005060a063c27881d712122ccc88289f3919630b2484c1d709e20c1427d850110222dcc257909890231bd43798c43186a2a1430541d789e21bd437984f509e6446c3058a85184d063e002818f03ae078c8149009121229aa0ebc18f000a0c147e68061063201dc09c805503ae20448048381140e2ccc0538a0d05f602cc3b188090eee27cc4fa4a0d82722762503c07700aa2f3c46982fb01661d8c4048777168527d602a8b8d22d22d32408c1d7031e00141828fcd00c20c640438139092a2ccc4fa8a07102227624fac9f3181d20464d6881093b327cc5ea4495892a2f3c4698c0b185a26b637a86f30dee0ecc38489d491a730c43a0c50b1851075e0c780051f9a01dc09c81d7077e0dd41c08741135a029c46980fb208e27d47a082fb05691d060eb80050702063c7e6808700ee015421580a7208e27d4284850d17aa30d417d874091a7075c0028139060a0e040c78fcd010e01dc02a8b4d167e2dcc17d8b4b0e8302cc2588ab30ec110ae36d89d883af063c00283051f9a021c03b813900aa1bd437981d70e82062405987610ec6203c40487d50f9a10ac50688d31356182c5428ba1189210642588bcc941b01dc02a80051f9a0c140c781d70e8206240598061010e04e437a86f30dee2cdc1d989d50e12204606480f3188d1d0618c80550de61abc35984af0e82197c6078fd7188a0be423a908a83af063c0028fcd00ee01540eb8327031202cc4088c0f0a12304a408c761101e1f540c78327000a3f340438077176626ac284850d165612c461a43278a22142c62141d7831e00141828fcd010e01dc09c805503ae06240598761101e1f54193842b9796303c4d78b7309623032193c07700aa02cc04386f50de61bdc59b83b313aa1c2456241d78a162b020c7c005060a018409c832703ae078c0c7902883af075c00281390de60c1437b838107d60dd480483bf064e3f3455689af0787414435741d7864e001403b80550786075c059875f101a1eac3ed842b1022302c503cfcd010e04e437a86f30dee30b43058c31150a2f3c1d989cf137b19d46134811a22230b2215c07700aa00141e181d701661d7c40687db0856204455d442b864e00141828061027230bc308818f17090f0e19380051f9a021c03b813900aa1bd4379846f078610ac0c480b30ec2203c3ea88d3179626bc60984b10c162a1460648d38ec6) (q (ReplayFast.packedGroup 6 0x13ec04f8005010e0ecc34e87ad22291a7615586f50df61bdc61c873f05ce2c4c34dc2d11219144e13d809f181e30a4002800d09e2063c04f84fb0a0230d43d68c4289630034278809f000a04e45f684b106262ccc88984fb17d512c60028be304f62f9c006809f000a13ec2808beb0f5a2fc213dc00d09e2027c002808704f644141bc84ad0962140c4f944b182721bd436e86f30df226bc5ef8c511f9a182c79c8623081e2e5462683ef02b2227c1cc8382895b0034882809f188e310c22ec50311950de682c8bf484f70034002813903ae2f2c5e7850120a623545ec41d789e23f1a0c9cbed178e0c3c59d400d800a00340c9809c814b2f5418680a48327003422e809f0de60c540c982ef03ae09ec28586b3050a1bcc0068315000a027c09c86f708ba064c17781d704f6142c35786b507d60fb434483bf00ee015460d8bc103ca3f3a13dc077177a0e045a680fb03c20ad20ebc45d03260bbc09c86f3001a1bdc18a83eb07da027c03b80551fbe1e7c3cb87eb101a1d9c3d580b30652079435a83270d5d064e09c800d062a0efc22e809f000a0154052850b222612b45ed819307023d045e7847503ad064e22e809f001a0c54052850b2161029609c86f30dee0fac1f6805517aa3f347ee82cb177a0b3411c82f1202d003622e809f000a021c03b80550f6a02947e6915b01661d8440787830f4a064c13d800d06f2302a04cc0e701310de624a915b0f6a01dc37a86f70766273c0cd819906f2002c07c81b1056e0b3416882cf214626f4289400d84f6064c04f87b500ee015422e8005014a3f348ad80b30ec2203c3ea875f101a1d4c04386f5001a303c4d784b1181a1cfc283869b160d003613d8193013e1ed403b805508ba00140528fcd22b602cc3b188090f9a1d8440787a50f06021c37a86f30dee0ecc4e789d503360664006800b01f206c415b82cd05a20b3c1bc85130d2a117a289cb35162e2eac02685f286f31bcc37b86f513aa273c37c86fb0da6144c623427b814a3f3413d8bc886931ae453e427b814a3f3404f87b508ba00148ad8fcd00ee0de45054193813e1ed403b805508ba00140528fcd22b602cc3b0880f0f4a1e0c3798313032609ec607850b0d66197c6059037182909ee1898061013e0014043807702721bcc1d9819b0332002c07c81b1056e0b3416882cf04f6142c88986b301922d1432f80e7162a1ccc585427b96622c445d2818f009a02ec049419386263f343798bd50a161acc32f8bcf206e2f6a052c1931816064c5dc8193013e1ed403b8055014a24e4059875f101a1eac22e8005010e1bd437986f90df6243c618827b14f61a2c3678a7c84f71bd437b86950d220d244e74193813e1ed403b8055014a24e4059876310121e6c3b0880f0f4a1e0c3af880d0e921174002808704f6064c34e83b3176a280c4d7469d8db219c404380770dea1bcc37b89cf13aa066c0cc89cd001603e40d88695056e2cd43e282cd05a2013c58b85f381ce024a0c9c0a50db219c449c809f0f6a1174043807700aa1bd437986f703262ed45e589af0cce29cc7f08a7704721a3416482cd1fa1064e043809f014a1ed403b8055127202cc3b287fd0fce1d8c40487cd03262f145d6869d13be17cc5e0469d818e3f220c9c09f014a1ed403b8055127202cc3b188090f36117437b87b3109e064c35a869c83271b6433880870dea1bcc3e9866703261eba3e9c09f00ee0154059876310121f3422e87d318a22514629484f92822f7a3d9c087000a027c052827b0db219c43da807700aa24e40598761101e1f5437b80c70a12141c42787b30595213e5ef89ab0cce453a13dc6d90ce21bd437986f90df62ef43698c470cce064c53a40a5813e1ed4002827b014a44744278c0b00ee01540598761101e1e943c1845d010e0ecc0cd8199001606c415b82cd05a20b3c47980552045213e04f87b500ee015400280a5223a02cc3b188090f363f7c5de40a5813e1ed413d8741000a02945e747b583c607643ee8a6a84f709ec3da8005223a1174043807700aa02cc3b0880f0f061e944278bb50766066c0cc800b03620adc16682d1059e23ce57f8937172d213e3b188090f360ac23dac005223a027c03b8055177a303c11f81e3030e3f8213dc7b50a162e648058bcb03c609ec23a8bda8f6b027c37b8bbd17aa303c17e830f0596078c3d9c239227512b61868b3a893f19ac53b445d800a2ae204fc0050df21bec28a809f09e213d424f86d709ea13e461886f309e241b4354434987820ca2195c6f50de61aec3848a7c813f027c55e40a582723f1a04fc515000a021c37a86d90de61be437d809f0da602943fc808b0ce20c8c3d78baf0cce064e4968a72814b145400286f90df6027c36980a508de021c09c80550dea1bcc1958fcd0f660d240f18a6b135e182c35d83230c1a064a1a4c09f06563f340c48087000a145437c86fb0da61ecc052846f00ee015437a80b30ebe1d84406880f0fb61f541a489af17961aec258852715e630321a4c09f06563f340c4807700aa02cc3b0880f0f061d7c40687db0e92021c00285150df21bec36987b3014a11bc09c834907661ed21a4c6f50de62f7c35d8a7d0a561c24306860b17b10cae28a80050df21bec04f86d3014a021c03b80550db224e4338832b0166078c4d7832317c50cae3b188090f9a0d22191c6bb0f5d) (ReplayFast.packedGroup 6 0x2da45b88b7321690c06002819308ba031c01e81390dea1bdc18088d316ca06bc01082cb179e19d46138b73185111760638005007a04e437a86f70a122cac2868b69186a06bc33a802105962f52180c193018e001409c86db06022dcc22e4301800a029403389390dba0c043d6cfd507150c0627880c7000a00f437b8b7116b22d9c85a807b16320b2c57b8239019a2e8a0c9c3010326150c34e4193800a0c040c980a500ce24e43d64193818e001401e8bb70a1a26f40c947ad81b213c4063813900aa1bd437b869d1faa06bc01080f501fe0b2c5e78b49165a1d7603c814d1ff91d1602a8b530e8322dc59a469d800a2d92180c06721c20c022d8cfd510f512860f38b531696116e33a8b3e860303642788005007a01545b8830108b63f3481a90b50a1a0294059875f0ec6203440487db0f9a16c222dc00516e20c0423780d909e200f45ac866708b642d4286808688b7001402a8b19126a2bda043c00516e22d6433386d90ce20c0406c84f100aa1bcc0528b6d0e122204059876310121f348074067800a04e437e86f50dee0c240f584af010e2d846079001035e006c07f845b000a1f5c5b086f50dee04e40d780ff16520534864805509e2143c6068c0b0832019a043c0870de60c24357869302720d1c894408783d6001436d85110942021c22ec45d16d112860028511014a13c40f584af061201540c9807905f202cc3af880d0e921282043c0050a22143c36d808716ce11767ea8590810f117404385439faa027e36e82910709021e22e8fcd000a144405284f1017607ac25783090de62d6c17c809f010e131426384c90cbe2d8c57b86ab00960cec04b445d800a1444052850f09e207ac257830902721bd437b85431776061c5b382fd00f211722a1c0050a220294278830902721bd437b8543035e0084165869d05f21cfe17e8bac8d3b106403d846f03d612bc02a900c8a87001428880a509e207ac2578b5905fa021c289c66516dd12e680081af003603fc22dc45b019112be002813901aa033406c8b8d16223fdc5b444a3916e2cc2250c0050272015437a86f716ca3f540d78b4901fe2cb424ac02d029a019222ecfd5035e2d2c07a82b488b7039407781d480cf11bc503806684f740443a441eb8a1612ba058c00502721bd437b8b6101622f2a0c9c00502721bd437b8b6501622f3a0c3c00502721bd437b8b6717a202c683381ae814b079c0f58b4f1faa2db204fc07b08de015437980870166197c3af86ab101a1ad4877408780aa01ec3a2894c800b04e400280cb01aa035c06c8087013e2de45f6809d01470c542858457177d027e043800501aa2c12043c00501b2035c06a8087013e02940518abf09462fc2051c0a50272021c00280d7019a036404f80a30dea1b64058830516e6061c4d78c0d181619d460a86690cc229ca0c3c0a50766021c05886f70dea1b6437d828b0cae272a058c0a50272021c00280d7019a036404f80a301622c1c4d7873f181a19d40b3cbb5135e1bd436c86711816199c53940b18dee1bd404380a50766027c37989d5139e1b6433889cd0d2a2f1447f8c30814b021c00280d701b2027c06a86f50de6029455f8be317ea2f1c5f88fcd0e122ebc058905714ed02c600280d7014a027c5e38fcd1f5d029609c8087000a035c06680d9013e028c06a86d908b626dc3ae80a500c23f341828bd916e6276424a8bdb0cd219848a740a5800a033457e80d501b226dc04f845b0272021c05291090dea1b6437986670ce221bc53b870920d5029609c8087000a035c06680d9013e028c37a86d90de619c442d866714ee02943848475189d029637a86f314e629dc50c868d0a6a1eba051c6f50db21bcc37b8bed181e311c4da83b3135a273c4ea8c430cea1a5461a89cd0a1a2044338409f8272027c28584af000a036406b819317c60ecc37b80870dea032c42380c906262ebc06a8b790142028c03b80550dba0e2c1c18fdf072a059c3d6879e813f001406c80cd01ae032c04381390dea1bdc5f68c0f136a0c241d98847019200341488bfe801b1d0437a86d90dee2ef40c3866d13990016002827b013a09ec00684f1013e001409c86f30dee1a2418a83eb0d661abc1f686b5014a11748898285077e02c460d84a1095a41745e044ad80aa3de2250cbeb09fa2fc222ec005001a09ec37984f10971029618a8689077e13c409c819303ae02948898bd109fa306c5ec427b801a001404386f50de61be437b827b094244141bc84ad08ba0ecc4e789d50d2e314479c840f172a12c61f789a088bb00342509105013e26bc22e8c12894309ec00681390a2612c403083132226128460584fb1819128637984f10d5e04e488980870dea1bdc1d98b45139e12840648543137112c634e8c0b0d3a144c258827b000a021c37a86f30df21bdc1d987b31e72103c4d083ef17091ece3d9827b0a2612c400683b30dee021c37a8bc1015e02c403b813900aa1b741c18fdf072a0e643cf89a10fd60fbc3c48b8f033203c40d8822c8f67021c002809f001a13c413d84b10a261a741d987b305561bd437d86f721461cfc16882e712191ece00684fd184d1eb63f5822d0f1206c40cc469d8a2612c413d800d09e2027c043818502721bf437a86f309f6140434e8c13181a182c3ee8f390e7e3ccc25f86230a7207445838be5036a238234ec00d0a02))) (q (ReplayFast.packedGroup 6 0x2d64178892f16b9021e0358067013a057427886f50dee021c09c81af00364004033905b00d60c5406482b1118105760338087218e02c637a86f7027206bc07a8021200206c47ea806700aa1bcc1f5907b05960fb47bd87b300f202cc3af8763101a20243c58777042a04ec59c408780d6019c1df800516ba2d9c5ac808709fa13fc2798b6d18362da2043c00516ce01ec033805501662a543b1902116b501ae033800502721b7437986f7060e0fac1fb815d070d019e002813900aa1bd437b806700d62d845f187d71faa06bc22e8021004603d407f8087181a130c2608c0b018e13c428785070a1a131405882cb031226bc609807903d2128c0594087800a01ac3eb8b610dea1bdc09c81af01fe2ca40a6806708ba432401e86f300f6021c5da8fcd1796150c33a89af015e447c0f481db18262dfc09ec5111e72063a057c4fb1815021e03d800500d61f5c5b086f50dee04e40d780ff1652053480081b100ce1174864848d0e96203c3aa808703d2076c6098b7f0fba3fdc58384c90105021e033806b000a1f5c5b086f50dee04e40d780ff1652053422e848d0e9220343b980f500aa04f2035c067000a04e402a86f50de601ac0438fcd0a86144c19580a1015e0774052850d0c163d1c25f87330826106c2628fd50b0a2d745b28b7116aa2f94315845916d21f2479f852686571bd400281390dee1b6c19584a116c90cae37a81390dee1b6c28184950655128e02a875f0ec6203440487db0eee149c2518b4c8a4f11bc35d85268657001402a832a8a07001402a8fd506572d7481a8b7101ae140c059875f0ec61d9c40688090fd61f6c3e687ff065624f47a3432b800a2dc42818b5d01ae1be437d85070a1a2da43698b6d0a520caa289c0610de6143c1899097031d021e035800500aa021c05080af014a14347a387330826106c7ea858516c62d945f280311419021e033904b0dea001409c86f7010e2f9c5b28bb901ae3f540d780ff0e89021e033806b0dea04e437b86db010e12867ea8495835e008c22dc4c30a1a1642043d04b0326001402a8b7116ba2d64812850301ae021c7a3841b16c611a4860903b000e09e2043c0050a0e14340438b688327001409c80550a1e3efc7a3802308363edc5b18b5d16ca2d645ad803108d2035c0348749101a1e5c2898bee80d7001401e806b0d3a3f341808fd50942064c613806b0d3a3f3418086f50dee04e40d780ff00ce11747ea909f00aa01ec22d90990165116e002803d1f9a116c02a875f101a1d243a08675092a2c8a3a0c75f101a1d2402a849516691a7634e819380d6019c002803d03263f341808fd508ba128484f83010dea1bdc09c81af01fe03d47ea9099000a00f402a875d00f602cc3b188090eee116c3bc86750e811de602a88b71645116e22d8b528ebb01545e88b4b0eba2cba2d8cbeb178e19d45fa419380ce01ac49c85b10db219c484c80050dea1bcc37c86fb16e22d745b38b590cce064c0ee80a516aa3ce43698b6913621aec1e28a9c8327199c03d800516ba035c81b8b6e80d7019c00281390dea1bdc0c9806b0ef201840c7831316ca40040d780c901fe0ac23bcc06b0d3b16c434e474596921d1459642b18dfa1de2035c19300ce04e437e86f50dee01ac80081af003603fc158818f062603243bcc0f101ce0752158c19300d63f54399806708ba1bd437b8139035e03fc82590b1061e0ac45dd8b4b165e1d160a68fe28e67001409c86f50de61b6c0f381dd014a2ce430586270b19117609c80d501ae417c88542b189f601ec82586f50dee04e40d780ff01ea3f5402a80b30ebe1d8c40688090e921ddc3cd845d05622cf445b8b2088bb1bd437b8139035e03fc7ea8b23167e11745d6406b8326019c00286f50de62d745b382f300f601ac0c783130d66197c5b7873303ba029479c8b5480d7106427d8067000a2d7417980d70dba2d64858830f16b608fc3a2806b16d605662c2838a80d71bd437981390c161834002805508e611643e4853d101a2da43a48f3900d605645aa4745800a2d6403d82f3014a2db44a28b6e8a8744748ad8bc688bb0534246419380ce144488c80050a22029428584af09e201545ae8b6716d22d94179807b1385019e002803d0272015437a86f700ce064c5b087d7135e06bc864802301fe2ca40a6845d00f20bec33a8c0d0986302c27885070a1a12bc6078c1308de07a4494445d832602c41818bca8327019c09c86fd0dea1bec0c985431f9a0c1425c845d0602145425f84c31f6a44a22a1c193000a04e437a86f70a861d142618b65004606ba3a2c54300ce24e40c98005007a04e402a86f50dee1a747ea81af097203d407f83030e8a1eb433a8bbb16962cbc11f814d027e1de43fe879d20d209fa3d6cfd517a22cfc0f387ac8e8b01545a98bdf178a079c7f487448f5b1bd437b8139035e03fc07a8fd5000a00f402a807b09fe19d45918b3f029a04ec3bc87fd0eca02cc06a80cd16ee3fdc580454380ce24e40c980050272015437a86f70a86130c012802308263edc5b88b59204a140c22f87d10fd61e7c801800500aa2fbc5ad454380ce24e436e87ad2132001402a8b7116b22d9c18086670832439c22f8b570fa208ec3f5879f04f112e637e86f50dee12e2180c0052179064e0c98301018e019c7e6854308b91ece59f8fad16ed1176002803d0272) (q (ReplayFast.packedGroup 6 0x4e637b8b13171e310c0da84c9119902b637c86fd0c82001437a86f71e762ba45728ad10c222722006c147001a0014056400d801a0014155400d83c601dc09c909920ee1bdc00683030596007416382cd1632439c36e818705f6064c17642fb81e60bd628480c8830f04e40c386d90ce2001437a86f315aa2bbc5708f3b05ea2ba209cc0050272061c5664139800a04e4155c18715b904e603b813903d6003418186f7058e0b3458c90e7055641dc82a818705db0014571800515aa2b945698ac705fa00d426480d302cf423c042400d8db21bdc0068139217a078c6068bb5179626bc33a86711816059c333819113b904e609c8b6113c2029209cc9e114d5019e89c827e801b21ec09c800d00ce42f2035cc510dfa1be403542ad86660322035c64100d6311a105c18b13c5019e03381878dba064a035c6f50dee0ecc4d689c90c222e52033c0050db21bdc56a8add15c62bbc1d986750ce2305c570400d80be0c2403380ef0192019c0778309000a1b6437986db0a2200345668589041601aa006c51100ce03bc00286db030e0034574858900d61004600418781de001436d8ae30b12449c035c165046a3d7c2cf9048801b41dc278806701de0c2409c806b206a1b6437985b9001a203c3b087cb0fca02cc0c381650bda183411a820b868a066e33686aa83270a741c141878b7241dc27881eb000a2b945708419032617b2006c5b90a2213c407781eb0dfa1be43ea815d02ca00346078c0b083212ac26284c9098e2c1c604803f012e3d5419b863d04690036278851102ba1f543d287830b7203bc0f583b309520034055819909560b340d884c920fe2aaa0aec0051551019e0f5830900be01ac002815d159a2da45aa80eb01ba019c064415d8d2607ac09c806b206a13c42888067030e05b40ae8b8f01ba0c9a0b6cc3501ba2e220aec3b3027a41dc37c86fd0c821bd437b86db0b7205744e4880f0b121f2c0b6889504222e145c684190327148c22c4187981e03745bf415d8f0616e437a86f7076627240cc820b156104f60028ad101ba2b9209cc00515ae0a745e4406b80d60be417b8bb480d71cfc5e54067a0ee144427881eb206a02cc0358066815b2b3414e8b5e80d713c483b80b30ec620243cd830900d622645ac406b8dba01ac1c140ab81560ada035c4f120ee02cc3b188090f361d8440787830a22001403583b301560a7413b8ad48157002c11f819b177616e45e040a9a0da1aaa035c005053a2b72033c7650ffa1f9c2788bd116b62f545ec8b770b72018e30885ec800b1bcc37b813900ce018c035831107d60fb41c08005015240245e180ab0a1a12e2054c00500d6019c09c8186800b019c0548fab00d6019c00287f9027202a4188806120021bdc37983eb0df20dd42088223019214441c08063168207a45f840058152019c03581390de61bdc188838107d60fb47e69009097200140558511014d02a6033806b0de60e047e680630dea2f0c81f8301201204f2043c511031d01ae03381390dea1bcc37b806b010e3f540d780230986031c28683eb20f60fb40554087810e01ae054806b00ce02b404e40b18ffa1dc2002c063000a00f45d486751fcd02b603381391faa01ac1df86f30dee1a2418a83eb20f60fb40558511209d02ae37a86f7027206bc07a900103623f5403180ab1f5a07a45c740ab9672077c5a740a980d6018c05080ad00ce001409c80550de61bdc5ac8b5d01523f7418682cb059a0fac11c8ff2815300145b38063014202b403381390de61bdc1808b5b062a0fac1f684ad01561ad43cf86af0d561fac285865f0fa22da44a68b6480c7019c09c8063016202a40ae81878a261fe20aec06700c602c405481390de61bdc188838107d60fb47e686f52012057480081af082612e40d880f50a1e1ecc17d80a682bb018c03380b105da02a2058c0670272035406c815d1e861172054c06302721bd437b806b015206bc01184c3018e13c428783c9016102a6031808780d6019c0028b5916ba0bc40c9809c80c7019c002803d02721bd437986f7010e3f3418883eb07da0e0403184af1f8a057480081af08ba06c407a900903d61ecc33a80a680c7019c04381390de61bdc188838106ea0fac7e686f9030e0cac800905b0362018c3fc84111fee088c05183c31f5602a4002803d164a2f1c5818be717da00b40a682ad08de2c9a1e1cb4105de2cfa031c6f50dee0cac09c81af01ea40040d8806720b61bcc1f583ed000a00f403186fd0df2402425c8f7b1f761ecc0ea82fb05660ab40538895111607ac2888091067e1904449889b2166225a195c6f700ce04e437983eb000a0c045ad82ef16ba10ac1e1418780ce021c09c86f30dee0c441ba83eb00c2015437a86f9065640040d7905b01ea104c2088223019213c424a80b300f201ec0c3449580ce0dd402a876310121ddc24a8b1f027512560338375000a1e8a209c6f50dee04e40d780f5200206c4033905b0de60c441c083eb07da3f340308055201212e47bd87b3017613c403c900501662c740168fec8657019c04382ed86ea00145af408780ce1b74043815d1faa1174158d0c307ee0e1a0aec0d701aa019c0028aaf16a9021e03381390dea1b7437986f7010e0bb41f583ed02ba3f5480081af20f60e1c0d8802101ea0fdc165874d0f65057637b806702721bcc17683eb000a) (ReplayFast.packedGroup 6 0x36c89b44278156109c0f7887a895b428436b44278de602ac06280c30d5e1b7421384a983fa0e2a253cb7521aa2bfa251c6fb05ce001456b852715b1109e37c800d081e1bec176841302720ecc36b8327884e2f042dc84b082731be4006840f175a109c19340ab801a412c0f180770dea1bcc09c8bbb17a2016411f83b3094612a405585111e7212b2055c00515c600fc1d98bbb00b22fac82581e300ee30e4055880f0ec211742538c348a2705e45fd44a18a1603a402e8073094208d2253c00515c63d8c253445d81be13dc05940ab800a2b8c07480770f061e9405582cd20fe40b40d8845d165d12a65e88beb0dea1bcc37d86f705ce2c3416880d1121a0adc48987a5101e1d8405985eb18723ce461a84f5184d128e5e883b3177601640028ae300ba2fac344904b03c61bf437a86f30df21bdc2078b8907de036c4d482ab01c200fc21585e70a22182c30683c90c861454250899d00e6052410d878d0f1e20243fe879b0f622fbc88786730aad128636c86f30a8a12a21e4c05d079110ae37a86f713421bcc4d4800515c6017437e86f9187217a44d183c90c7d0aae5e88beb0df61bdc86d4139801a1bd436c86f30df604e428582ab1e7203c421585130942057402e803f092a05e425144a78db61622250c3b3001a412c0f180770dea1bec37b82e70a52128416880d1121a20f448885b9094e2f04059823f21f914a600286f50dee3cec34d8ac68a270ecc07886f50de63ce400286fb0dee1b6c56c8bf100ba16e424a817905360b945cd890d05a62c0c01f809700e63d8c7d389c4885703c437a86f31e72142c82581e3000a1b6437d8ad7178e2eb45ec805d00b213f42dc849502f210ac01f84a380e60a6c172866d012e14ec354442b800a2b5c0bc86f50de63ce45ec80f100ee2c0406880b30ebe1d843b2880d101e1ff43a987830fce10ac117860d0bd910ae06880770362065c14d800110fa0202155c1390a16003482581e300ee001437a86f30df21bdc20782ab15aa2eb45d78b7500ba03b41d983ef01b621144d289a1094a129c2dc899f01662f043af860b101a183429c878b0432086c0d981b502922c8457f804700e50aae37c800d081e04e4285904b0dea1bcc213860b0c1a057c21583b309460aac31180050dea1bdc5688ae707de26944d084a5133e137c29c8adf133a119457044a3801a04e4213904b0df2103c28586f50de6182c306815f000a0aac56c442b800a2b5c155c03f00ba1b7436c86db092a0e2c0a281431e6a108c14d82aa82bf01640f180770dfa1bec37b82e703a2144c1d9823f094610ac0af8afb05a2034448882b7094e2ad20afc527076610ac37e81d10df61bdc1f780db120e269446482d110fa12942538b1b0086267c7fd84ed15ea057c79a4527800a1bdc56890d5158d128e1d980050dee2b645bc8b03036a22fc16984a31735144e0f180770dea2f1c5808b77036a03441f785038432236c46b878f094e429225cc7650165109e02c86f9001a103c82581e300ee1bdc1768413084e0ecc25c84b10b722e3c1f780db134a129c0598761101e1e0c3d280ab059e2e9c14d8c00896300fc37a86dd0db21bec37b84b0897300fc37a86dd0db21bec37b8bf10b7212c624a838b02d63cd414d865b1395109e82581e300ee2f1c5bb8bd901b613f4059876310121e6c85344138dfa1bec37b82e703a2104c1d98427085616e45c790d5162510ae37a86f7134224341f782d115f5109e37a86f716f22c0c5f881b50b72233a209c6f5178e2c045bb8bd9036a0fbc2dc88d685db001437a86f715ae2b645688f3b076612c209cc00d05da10ac2138bad076600345d782ed00ba1bf437a86f30df21bdc207813916ea038401f83ef134216e42098bc0884f00341768427085710ac28884ac895f13cc39a44ad8db21bcc37c86fb0dae12a633686a889470a6c5f0442b885600fc07486fd0df61b6c24a829b05ca025c2748f550b11117607c819488571bf437a86fb0dee0b9c275842b0766128422e8bed18860b442dc890c89431bec17386f50dee2c0c58985b9121a21f414d84958dba0e0a22ec6f50dee132448589b905a216e45f8442b8df60b9c37a86dd178e2c045ec8bd50b72132448d887d05360e0a213c00d05da017482586fd0dea1bcc37c840f0272038401f81990827144430586430793168c2cf80728333038402c81e300ee0c9c1d9823f078e1d8440787830f4a0adc166907f065606c40cc819501f6109a1e3c3c317da2e3462180db22050f0e27980b301be03745bc432b807e038437e86fb0db641fc04b904909d2123c2c443278df21bf432086f5178e2ddc5ec8bd506030fbc2dc861113e104e637c800d081e1bf437a86dd0de61bec27581d1027214440acc60b02b2190a09cc6fb05ce1bf437a86f90dee190418083b3027216e446789b913922684486807f041a2bea180c6f90dfa19045e38b0116ee2f645ea84c907de18444f542eda096078c03b800515aa2b9456b8ad900b2037c27983b3047e02cc3b08765101e1ff43c187a50f6e0adc16682d1059e2b1c569804905da40b40718ac9012603e40d8819485db078c0028ad107de0f1a155c253004d064e6238b17099228ea0c3c0050dfa2bbc79d8ae915a226b456b8b1903a223a4563406b8b7226b4035406781f60bf402c823f00cd003636e800d0715)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c0f781f3042a2ae413b86d90cd6413454c821a84ef1b64335904d1409085682581e300ee2fd45e28c4700b213cc06f80b30ebe20343ed8c0701be001457780e900ba05e4116823518a61d0c30686bd041f01cc230852a83df1be44594199800a1bdc56b8ae5076619d4499415f80ce00340af8c3d18721c2461e8beb17761b6437986f90df608520afc20f00d6019c00681ef02be06645e086d90de61be437d86cf0cd6313c35c8663140a086e4d883c11539066636c86f90df6066210cc00515ae3cec4d68ae883df412c0f180050dba2bbc5e28c5101d2016488285b9092a05e414d838b175607bc11d823504ee18343cf87eb0fd217b210ac6cf0cd630ec35c86631539083e37c800d11650666367866b0331075e16a80d11fa5066637a86f30b721c243d78a7b02d71a2c53b415f97ea2fc42dc870917ea2ebc37a86d90de6415c24f40ab859e2432035c067001a412c36e86f9081e01ac0558bbb17d62e2402c83ef01b605ac2548c38815701ac36e84a90df200342078067000a066456c8baf16f20de45fa8bf100b202aa0acc67518a101ae37c800d081e019c82581e300ee001437e86f50de601ac5718bbb17d630f45c4805907de036c0af816b1872056401f80e103ae182c1e4864304361e3c3fe87650f6202cc347910e83af13c415b415997d62e2406d80770dfa1bd43798b0d03a205640da80c711be236c30586970c1a245a0b5c00515c601745c48c3d03c601dc37e86f50de61bdc8828709016627e44d4875f031a203446f878b0e86074410c821501c218443078149186a3d8461b415f97d62e241f7800515c6017461e86f9081e1bcc37d86f7062e2f4415583b3007e03844d289a90856032434685090da6269a035c6f9001a103c033806b02d606640eb8ab12096078c03b80050dfa1bd437986f907de036c1078bc515aa0c6c01f80e102be182c1e4864304361e3c3fe876520ee02ca0afcbc50db21be437d85090da62ef4338815e841f036c1f781e300ee1bf437a86f30df2016410784ff01661d7c406878b04f200fc07082b70c16086c1e48642856f016437b80c7058e0b347e9427983c601dc06d805909fe02cc3b188090f9a00148378ae0841f016406d83ef03c601dc00286fd0dea1bcc37c8aef007e0384107860b0792190c10d878f0ffa1d9405984fb1861086e30680e1007e017410c821b0362052404a853900e5083e02c86f7018e2cac16382cd1f95075e82581e300ee1bf437a86f303a20564063860b0c1a075c5ba8b95227e2bec02c80d101661d8c40487cd20de2e120ebc1e300ee0fbc06d820f15fe06d441b81d6841f078c03b805903ae06d458b84ff01661d8c4eb8b0a83af1bd428141998df2003420780670dea066410783ef03ae2f1418d8bc10b72214c055420f8df21bd437986fb172a2e3c2dc87090d9e0d245c941d783ae078c03b80db00b2412c27f80b30ec620243e686f9081e02ac27f805920de30b20ebc0db00b2412c0f1807718a2441405984950ec620243cd829b04ee08ec5d54199800a1bd43798aef15a23cec57483ef0e1227e20b5c6f9081e412c0f18077000a1bf437a86f315b22ebc5bc837917ea01640558bf102d600fc07081990c160f2432181d717ce199c839907d0335075e37b823904760b2416d8b9a8337016413c419980b22de437b80c70a120b2c5f68be70472037460f416b80b2078c03b8b03019e02cc3b188090f9a41c20acc6fb0dee405416340aba096078c03b86f50dba1bcc2dc8709092a27e41c5816b115a084c10785ef0166212c3f3406b8df2003420780672096078c03b86d90df60c5c055806b027201740ac80e1019213c428486d320ee19c40cc83b3033612bc3b0880f0f4a075c11f82bb1789075e37b82bd0cea2e541f790c5134d06665ef8b7717aa0fbc0afc6bb1409056600680670df2103c05586fb0dee0b9c55b84a700d61be4006840f20961bd437981590a12182c306815e82b3003403386f901561bf455b806b0dea1b743798159047e01641d9904b03c601dc2788199101e1d841e1819b983a30a20ccc3b300ee1e9415d82b705a22c5a09cc0050dee2bbc56b8ad10cea0ecc898406b801a019c37c840f02720bb420983b3064e104c176904b033201ac5e040aba0961bdc2d88baf178e43ac1bc8bf510920aec407879914062f9a033c00d0df61bdc033830f058e0b2c00e824305d602ac071819b0df60034033830f0dee0b2c0558239002e412c37986f90db603140f781f30d661abc32f84ad03de001456a8acb00b209e407d91408337032428586d90de61be437d86d7033502ae03386f7061e0b2c11c82c7059a003482581e300ee02ac5dd8beb171201641f780db1fa644dc0eb40ab801a019c18786f3015603148a340ab8df60c3c37b82c70596090c1758239003a0b3482581e300ee00140eb80ab0a220324070842715b102ae37c840f2096078c03b86fd0dea02ac21380e10192142c3209077078e2ef45ba830117810f1e03b81e320960f1c3b188090f361bcc37c86fb04f2197c258c6d70d55109e0028ad515a228f402c83ef1fa502ae00286fd0dea1bcc37c86f715b22de45f880e10b720324285864117da18444f889c9078229ba033c1e3001a1bcc05580c3018a1acc32f842717762f4425881ef00ce2d2a258cbd1047e01645f58b8907de) (ReplayFast.packedGroup 6 0x19c03580af03120ecc05280ed1f9a150c37e86dd0df61b6c84c809f052a0a3c1b282e5012e41fc26f81cf01a612440388579030d034e37e800d00c63f342a186f9081e019c03580af03120ecc0529099013e03b437d828f05ca41fc0e7806101a5027e1d981e31f9a40d436c8295051e19a40b6809f0df60b9c37b8bf5172a21f4483418983c61be42078fcd0a8640d437d8bc717be2ddc27f80db07de0a3c3678bdb0d72215c8ac40af80d6003403186f9081e019c0f18fcd0a86018455b83b3052a0a3c36e83650df60b9437c86eb014a40d436c90990cd205b4057817981c21bf437d86db012e41fc27481cf02f201c42478437030f04cc07e858c82f31bf40e780d38db6034c03940af8db21bec32b86fd09d6064c04fc0af0cea062a035c00d013e01aa057c0af02f22de40688afa82f3036c0678b02827303b404b853b027201ca0b6c05b17f104e607686fd0db641fc0e780d3a09205d42c640af81661d7c4068753015e2de45cd8b03036a00d41698080815f21f47e840a58dfa1bd437d86f7008200fc3a18045163613b446788d1094a233204fc6f30626142c8ae406b801a0c4c03186f90de61bec14284b080cf3f3400286f50de61bdc56b8ad915a20bb425183b302720fbc1898511134a26840c786af15c212944cf8aed0a76137c4ce846715bd018e006800500d600340028067014a018c0068fcd206a0a4c0f18fcd03120c1403080050dee2bbc56b84ff0cea0ecc42482bb101e1d84059813d05f607f404f40a5801a0014035800d060a1bcc03185110d66197c0f58fcd206a078c0528bd1186a05b46138c3b05f2016c27a846d118902960f1800d060a1bcc03185110d66197c0f58fcd206a0a4c05240ad815a2e340698afa815b03740678b10814b001456b813d15ca2b8457682f909e6016c20c846d2115018e006800500c601ae1498adc80c70034002806300cf0a4c5714063801a018c149818680c700347e681eb0526001456b83b30159003637a86f30df21bec006806316c22d9c5ae904b00f602bc0338f3916d213cc06f806b16e21b4c35d8b5f16e22d6402c8005159a1b64379829b16ae19ac5b7823b0cc62a747f083c5136101ae5ae86f50de63ce45b480df09e607cc5ac805916c2412c288860b0c1a189c5b58b65083211ac4f38459061e14f411f8b5a80cf02bc0318b6700f600345b08b6d00ce2dc43848b5f16e22d740028acd0db21bcc37c86fb05361b3c5b786570d722a42033cb6100ce075c5af8b5916ba142c5b6914d014a0014566904b0db21bec0bc829b16ae195c035819101a22bdc01f91570941064611d80590de63f847e8865f059e0644359406b96ba142c37986fb0d6a01ac3578321063e0c3c172891483af2d645ae8b6d229a2d840528005159a016482586f90db60fb4205829b16ae075c57b803f1fe9019e5b6914d16c202945ac805920962d740028acd0de61be437d8b6901be11743af880d0fb6019c5af817905362d5c36b8b6f04761af47f0820f0cbe030c3554191861e2d6a033cb61014a2d7402c8b6d08ba1d7c40687ab01be0fb40338328815f018c5ac805916ce01ec0068b6120962d7401e86f716aa07741f780db015e42f45b884ff01661d7c40687ab1fa6443c166868b079a0b22057cb6116b202bc27d8b64815f036c0ee807b015e1ad4033806b16d102be06d81dd00b2450a035c0590de6142c35786a9061e197c8aa40678d7a2dba031c00d0dea1bcc37c86fb00ee019c6068bb517c6018c10180af135e434c0358f390fba1b4c06f8191042a2fda0c8c9af176a1b643388c0b0646199c0c889b0842b001456e829b173e08ec1788059227a3f82035c06b015f080c5da8be3000a2b7437a86f3015e07cc28887dd0c16189c6088215173e0a6c5fb42158dea1bcc288860b0c1a037c27982f100b208ec605841908d614f422c40af976a01dc5358c1309fa16e45fb800515ba1b6437d8179053602bc0f7865b17322e7c5f186f50df62f2c17282cf124907be0228f34815f2f8c0028add05362e7c11d82f100b21bcc37c86fb181e037c7f0865f015e0c3c25840af97c6037c5cf8bcb059e07bc7e8406380ce00346068b7f00c6434c4d78be301b607645da82f100b201dc60a8663121d01ae60985b9135e2f8c36c86f90df61b3c3358c150d721eba031cbf717c62dfc5da8063015e001456e829b173e08ec28880db03b20bc402c80770de63f847f7806a82bf0c3c359406b9796036c0ec82f100b201dc059806b01b60bc402c800502be2b72035c76310121e6c288806a83df1af460a406396fe076403b8c1309fa018c5cc800515ba142c5f180db00b20bc4059876310121e6c5e5806b02bf0a6c8ac406b85e2016437986b50d52197c5f7406396fe076403b8be301b601641788c1309fa02cc3b287fd0fce16e40318c0e80cf01dc00680050dea1bcc0f1904b00ce01ac0af81f31e7207bc5718bbb17d630f461a805909f2037c35d80b30ebe20343d587db042a144c107c0e900ba08b411a87430c1a083a10aca8717d507be36e8383001a019c035815f03e61bd43798f3903de085455c84ff0df21bec369904b03c601dc00286f704ee086c56a8f57177a017407481790d7608b411a87430c1a01cc230852b0fbe1eec3b484af109a0f04442421b801a019c03586f50de6057c79c86f90df6)) (q (ReplayFast.packedGroup 6 0x42247f29091000e066a34ec07b09fe0b6a34dc0e301911a5e25f84c308363d32289c0f10a2509ee13d805485eb07cc07882f48d2717740ea468f8ba2176c0d48015012919c6300860f8ac2075a0fac1f5020a069a2f7c58303ad0f263728f67079117ae0f3813a8b9f15842e885f503ad173607f81ed0376069a2e5c6350e0917262f087048b6311442254557880e1c122a2c5590af1150e352820e8a7b0d341b2453b8e9213dc16d452d8c5608d20b0c161025914ae26280828a531b2c36487048a4f031c2a745138c5608ca281c5df0e0913e61f5835507790f4e1e980c885f70c1c0ff82fa895307fc25444f1825e04dc0808364896316642ac8fa6895f105402d44ad88a2113a255c37d0dc912a618a8f5a894f1cf410b44a38e9202aa250c3150d61127e09d90ff032d104e209876a892b14ec36b42b985de42a415c448f88721a0440a865483b303ec0ec845f88be1d5a246c73900c9120e03287491ffe0c9a22fd02b027511767d9806488b3176c1194451883e1074372443780920b8c273809684ff01947d9827e88571c7437644278e92104e7ff813a87870bc4068803505aa0f0a1e6c0f10a9d0f2613a83c78c8e009a1e2cf6d0281029602c80a4878701d4820416780ea059a1dcc0591fc10ede0ed902686f301e486540a383e2028a1a4c2fd1ff50cae27e903086531bdc7c2432783b642ea191c1db225d0c8603a914886370bdc4614069890a120a02ac05500d1019602a8064832b01dc0ca408580ea021215cc0790571065e03b8196810301d4040405b80b6116218bc05b08bd09f602c827c8283015c0a0413f80ae04fa09dc05702750c1603d84aa810701d4041430190161dfa176c8090edd0b6e4069164857b1f0c3e042bb900a1fda15bc7bb10010ac63dd87ec85571fac3ca429d8ffa1f9a148c7fd0f1d00464078010851b203c3c940118e6e004213fc0fb00ae407213cc5e11f3509de3798716847301347c0421b81e23d2a10cc6f30e35085637b83b8841f1bcc38a420b8de61c620f5c6f50b95077637a85cc83af1bd42e4407380ba01ca0ccc6f7076d064e37a85ce807b127401e4191808a3d520c7c00515d1062e0028ae6831300145724187800a2b8a0bcc00515c105b60028ad882d7001456b415d800a2b520acc00515a104f60028aca8273001456440d3800a2b1a059c005159902be0028aec815b1a0438240ab81ae1232054c5a50dd1029e31c8704813f07cc313822e8117182c2b085cc80cf1fac3dc40638e02102a01ec00d0dba00f47ea82b0807b003418386dd0de61bdc031838703f60fac01e83371fb900f605486f7001a0c1c37986dd00c60e1c0fd83eb20121bf436c809f03a2022c01e806713c219c405383450dea1bcc05680ab0de6063447d88f111ed02ae37b820a80cf00f437b83070de607ec1f583070dea1b6437983450532019c33580a7015616e4056ca7b0f5e1a4453940ab97822f645898ba7189e0bdc16986631185027e075800d0dba0e1c0fd8feb20120c1c01f80c90156027c17d829906ca05e2055c00d03f6406a04fc03f012e41fc195852d2091022e00686dd00c60e1c0fd8feb20120c1c37e86f50db21bec0e8808b13c219c405390bd0cea2eb45bb8b01179e06d433388e705f6129427588e281171bf400690090dee0c1c37986dd00c60e1c0fd83eb0df21bec0458b5516da2d6c85e8af703d613ac5b486410c2213244dd82af066e2472045c00d201221c405480eb0dba018c1c381fb1fd60c1c03d80c909e2027c5ba8b8f16ee2bec02c82f70b7219d404581eb015a2e345c280b3099210643b484ab0f761f6204fc00d0dee0c1c37986dd00c60e1c0fd83eb0dea1b6404f834500ce19ac05387af0d1a05aa04fc307201221c437b86f307d616e45e0809f162601640f580cf0e7502a60358063853a018c00686f7060e1bcc1fb83eb03fe001437a8f3b071e25da031c0a9001a1bdc18386f307ee0fac0ff900906ee2f0c03d806321ce2c647ee82cd053a00145668ad11e762b4c56380fb006a06d40678081032e1d4c406878080c70034804837717860a740028ad515ae0bdc33a806315dd02a60068377000a0a7456540a59fbe0abc7f8400d801a435c0068fd50dba057414a838a813f05645ec408780461142035c00515b5019e37980a880c701ec02c80050dee0c240f58ae5027a13cc059876310121e6c031827f047208fc1658ad680c70014576866515c10036002800d00c62b3414a8b5e80c70034002806700c6080c0068fcd0dea1bcc37c86fb00d6027c1d98087052a0a3c1728bfb014a3ce436b80ab015e1be437d86f50de63ce436b86d90cd2301c5ff89e9136102be37b8bf30b622fd455f86b713c502ae18990ae814b0ecc37a86f717c230042dc890d059e2e72043c09f076601ac031800d1f9a0014052808701560a3456d40ab800a2b6437a86fb0dee2b4c17280aa810f001479d8f53010d02960028ad915c61bd437986f90df62bbc10c8f390da6066204fc00d1f9a001456b8295179101ae0068293000a0a4456d406380c60034002806795ba0a545fb40638df2018c207800d1f9a001437986fb0dee019c5718beb17122f4415583ef076600fc07089a9134a10ac0358c3d0d1a1b3c4d3406b807e3f3403086f30df60c4c288818f0d5e04e414782e480cf003403186f9081e) (q (ReplayFast.packedGroup 6 0x20962438dac903f19f4441431b80ee20ac291831b0ec6121c242805f1bea3c4c6d6817d005a03dc2418e428ec7203c41a46138ab2177c3b1431b80ee121c242882b101e20d40bb8f1280ef20ac28d880f00ba01dc2c985950c26218c4358835194a177c0b8874280ef22b4290851b1056017468180770a2e148c680887d029205dc0be8c75194a017402f8c8b03b603dc0308cbf018202fc05e805705fe0bdc17e82f11a0e332c6758cd30e260fdc30583eb0b6e0ed418d8c9680ef017406080bd00f601dc40f882519fa325c33e85c71197182c38f88b690fb20ac02e8061197e017c64585170a4602f405a887d194a08bc11a83f919d6079c17e8349192e06f40dd8c6518ea01d407b82b490fb1184407882b00ba340402f8c8b1a0a11e467888c918ea052c41a48338d0a0244277482b8a4220ac40788829057118c237846d08d6145c28d85230a2a1184456880f018202f4030805d003e004c43e8ce71a32222c6628cf9117e20cc22585b5029220ac305871f0d9a22dc3898c99069233ba419c46d08de0174407846108d634642318cf9119231fc43e888b018202f405a859d11961cb438f82350c1620cc0a5882a91970174236846b08de34642318cf90ae2118445f88ad0e0922fe00f80130cfa19ec226482b88da11bc02e880f08c211ac68c846319f2232463f888b10fa22b405e80b5117e20cc0be822f0b6a08d441585e1080a1c12464c1770aea16d245fc1db0b6e03dc18d813b19321dd42e38ab3117e3432462c17d0469230e333886691832c2418248998182007c44c48bf88320c1245bc0bd00363cc40d448b38dc61642456c0c1017a017437986f50c16063a44fc89f18b606dc649489f837206cc62c489b817a02d40a482351095226633e84bc912f220466e489580ba33742368ce69127017463f846d18e9206e7c4881a9117017c02e8c9108da322a419c05d195611b4652482f8cf61952415c82f1066146c33e882a910b2214237847b1b41221602e8c7508c631ca425c05f00ba212a440c46f08f63ada43ec05d10fa3c542438d0290fb11bc2368d1c90f71a0c382487180be11bc6f881511c7d20ce4178521106521be1c986d090b7017468d86671a01215e38e86e8909f030405e805f109d214e02f85590b19213e30585610b19212e424884b18e2017c02e884d8296321a425c05f109201746504849909205440aa8d6e909335fc0a68dbe908f32340a58c78908b05346ee483d818202d42aa867d0a9d20de1d28132901f203c1cd881b817e02f4030805f07120e1c3eb835507d52046408870487e30fc415e881a9023004c00e86810d0a09d2407c39b1f112036030805f02a205546b68d710cca35d2405c15102aa35ca3d4c0610d3e19ba3d0c4751bf11e2626d87048f0f1c142f085e308951d6e030805f07c21d661aa838a8dab017c02e8ddb19ba054471346d180c2017c1a683868d330184322866c87730bc41dc419b84760bfc0cd45c5826604b42f085788a8700fc070807286f31c7c2a142ef89b2106c25d41958b8a06ba001c3b305a2000c0ca800100160bba001c7890f0e1ea43ac837900060202177c2ef0eb512d62b184210dc9127e36886ff0da90c7e2ea84b50ce10c6e0f080fb0366052c24f42b780f619d411f83b903360c6c3d0831f056e1a62404c59f0c7a1e8c299480583a22a8c34945fb8bf6165c400c5590b111f8e15d87e28fff1bdc38247fd8d3e083a3fcc5590dc91fde39787048fdb177432047eb87223e7a3e1c3d90f851fa62b085908f071e0c21f47e787561f5a3f2c70303a2073c02380968b77191432a443f8bd216ea217c42f087e009a043c015010d1f7e025809a8fbb3afc67484691d951f6e16a8d488fb31b7c2c847d78e521baa376c5a10dd908a611484108a7314e432147d58cf61c123e9c5e309d51f466bf8d77036a34823e6c5ab0af11f2638182e68f8b17642cb87428f871c8c10547c18c8a1b923ddc29908211ee62b081dc8f6f06e40d98d388de316a437847b58dca09441de47b381e6154a3d8c4ff0832199c18b47af80f613f416d47ad81a2036c62d47ab83ee0ed40d347a781de07cc06442c386060b5c12182c28f4b010c03947a380be163a3cfc5591f311d6e168875a8f1f0134099475b81021d6c85c452b8b421e3a289c0cd0056144c315854f036214aa3cec03b021d1e6e06b80648f3307c4064405780ae3ff23cbc7a721711e56168823f21711e4e02880268f1f1c9c374417b81d205ec039478b8c961b923c1c7e305761a3433b47818b2e167c225477f81ca025a3bcc3cf06aa06623b9c77308211dde795870a8ee70bec321477184c60d923b7c5d90af104de07f81a6826304dc00a81308ed31c9438244538cf61b5a224c4490032114a3b3c0e7012d1d962e9855b0af509be137836a8ec711042bf4761828616423afc72d068a1b3a3aec43b0eab15642be475384d60db23a6c72f0c791d163958704883b1b7c32b865500a2107422547438ab215ea3a0c4410cb51cfe0a183848e7b1cbc113840c8e77191c32a46158fde185239cc1430b3a162a127c24f04a21b9239bc649004d1cd6396834508211cce3968704878f19241e3471b8ab6075a38cc1a50e2f15840f54341865e0d0238ac6a7019108962cb863e843f089410f80c88e1309ac1b24059866e102a003c0590fa2) (ReplayFast.packedGroup 6 0x121c78946199e121224786430180ba0c0463a8619104a369a30cc301026a1862399c5df0ab215fa30cc05d18ea36ac6d684891b52188c191c80f10ed0c0602e8139026a118406080b500c20c04237846908ea11cc6da8db31b46363c6db86230aaa153c41e84c5099e136c6d888c110e6199c4628db88603203c02e8c7d026a0c8c43b805f00ba0c042d1818086470174191847118fd0c8e02e8c7b0c32188c191461980ba31ec3998323912631e2180c6270c5631ec2358c78826b017430680770646203c30c813518f231f463d873300ba31ec0308c6f18ea203c230801f0026167463f84670cca0c04639473388c2030405a854f098a155402e85b50bbe15642bf84cf18ee01740308c6f18ea31fc460815b8cca21fa09ac6190c1a22b4407832300ee118406080b500c2017409a815b19fe33746808555107a05dc2da85730e661e3c462866f10621ea610988548f1f0174060860d016a118467f8555107a34040bb85b50ae6018402e8cbf1a0a23143318d068c33203c46d4135901e236c09a832300ee118440780c1016a056c3f886190f1e213c2aa883d11a61ea447048d38d120184330866f1062084c3af8854909f01dc19181350fe218643c7806100ba33043d4c66711a51e3e230880f018202d402e878f0aaa213c687478f88c222b4407805d0f1e23242da857311ce23a43d448f188ce33ca474c8ad107a2312473cd1f08ce33ea3c7c461018202d402e801b1a1e32dc68d854f107a0d8c3c786c50a052386030805d1989234e344880f00c219bc43f46198646017430c47f1864601743f886198c32339a3f8c32300ee118440780c1016a018402e81771a1e345c66187f10aaa153c2338665098a33d42678d0b118221fa3f8c32300ba346230cc46100ba0c8c67180611976203c00f801308ce199466d85750603113c34c887e82b7017430c87f10602056c41a88d319c605cc65048d382ee05c46544135864604d2465c6450cad04d623088cb107a030405a854f0aaa0954030805d11a61b2c15288ad0269237e2b98704826b1c1400d80130bbe178c09a88ce91ab1b7c2c648d380c2095402e82a2919f006c0098f31025d232e03b805d11963df468948cb80ba01dc6708461101e213e46487a999e6119c68946d585e2014c7ed43c382ee02f405a80611c6a39bc415822f0802071c75283ed03620f0c6ae44ff8d3a1d22191c4ff0daa01dc40788cf0646235a3c4c461018202d423484731dfa3c7c79285550a9e131426788c11e350c8e3c480610cde1184456880f018202d402f8593119205dc2da85730f5211a44658e711df2155441e86c711a23a9c1918e388f53018433788ad018202d402f8f0d1cf237d42aa883d0d8e234475683231c851e26030866f08c2203c02f8489090211d43c488d3018202d47888f090aaa1ea44274789915a030405a88e11dd63c242aa854f107a1b143c448cf89fe1b5403b8461115a030405e80b5119e2354244848111be23847758f091c7e15542a7883d02e2238e11a84db0e652386456880f018202d446481771dd238cc2da8555107a15cc46848df89021184407805f11be234e464817711a6379a46fc0d509021224230880f018202d402f8df11dd63c240a8854f098a137c6b2802b00ca1d2c8328083036220d400d801311be04d61d1813491bf048c42148d588c2203c46a88db8b26235e429886a91ab3c3441e80c1016a155402f8df5115a203c78981770b6a15cc4688e4311a7054441a48cf88d211d44678c2091a31ccc41548cf88e6203c23086d509fe232423a80c1016a01dc78f854f09b620f42aa80611d0622b443f8667118a3c9a465cdfb119237b227fc07708c2203c06080b500c213fc23484751b66363c6db8da30aaa153c41e84cf09b613146d888c1119636e4333887e919722b4462480d80a620340ed901e9183106427d80c1017a197c3d4860b0b6e230418b44ff8daa01dc23088ad018202d46d38dad0aaa153c41e8489090213146d48da1099e137c26d8da51a4600ac06684ff1b5e2316362870489ff01ec6d6805f1ae201846c680530d120bfc33184ff0cde1d7c41588551b0608340ed909a9187177c3a1482b817a02d446246d58daa366423a8d9e8dab1b5444181731055220e461848908e63b22415c461101e220a36ac461101e017c41581490b2a1b5423488cb0b6a15d4466cdd902a23892465cddf02a238aa415c80f00be017441581831069230e76284751db120ae230880f1056220e2da857510e321c443ec48108d23b22438ceb708ea3af2431cec310c311a475d482b80ee11842ce882b08ea3b5423080c1016a155423a846900c2017400f80131d7a113c34c8e69054e1b1c4618eda905722b406080b500be3b0c6ed8ec71c4e153c06a882b1c1603ec1938f6d0e9e019401580311aa6137c75b482b907a030405a854f0aaa02f446580c1016a153c2aa806100ba1754291c529054d01de02e882b00ee337418dc4871d9106ee0dd8e03036e34fa0ddc1b9036634da03bc07708f6121441585170a36148c2908461101e017c18d814910c606ec43888c91bce207e0a88e32837722b440780bd016a018402f801f002608bc11a81bb039210141fc88610e0a207c2268de71cda3b741a48e1290c31c14340867b10c1218e18d8077090e20ac02f8863029a37d2431c82b00ee)))) (q (q (ReplayFast.packedGroup 6 0x224c63c829d8f02153a09cc461063623a409c81770aea006c009813306c6007c22788c1026a179c4364139826a135423088e900ba04e445b83050bb60c8414e84750b9636ca14ec1e90c1a140406080bf00c201740298c7918de209463f84cf09be14fc31b866518ee3154636832b019e1f3c844829d212217c417f87070d5e3202190c05d00be31a423a8d74860b22dc09a84d506361184474830508ea0c82005c00b0569100e201870486430c1402e8139098a140406080b500c2017c6d98d8f1aea21a426d84cf09be15540f48db11a4a01ec20c802b019a0c8418b87b11b721b1c6cb82f1101a23446c34321819a01ec0308d8f017e014c00e87cb21124194848832105ee0b341628d92860b017409c84c50a02030405e80b500c2014c00d8c7918de21a426d84cf09be155463b841918fe199419587cb15660c142db85b918d606a446881d4916f135402e846f08da31fa412c07500f6315426c8c7689ab017426a88b71b4e209463a48b7863623a409a85e708c2007c00d80130aea23040bb844f02660d8c436c6570c3b017c3ec44d591d2118426a862f00ba05e42e5c8690b951356230805d02f20c6c4748135018202d402f854f099e13546b88da503d213f430e856b00be179c2c8461d80ba05e406080b50a9e135426f8d2300ea136c434870500be35c40308d8d00ba31d406080b50aaa014c37386cb0b6a36540a4800089ab05dc46486e70c390c6e23088e9018202d4030805d00d6135418d886910da148e291855490db017403585ca8637017418d886d11b63382436c31b08de225218dc05d19ba0c6c76144d580ba01ac23088e9026a007c00987030e0215c422585db09b6175426a88b711f623d46cc8ec31d82382c47985b902e621b43088e2691f701740358703003e004c2b8844b0e02175445b84d509b6176c6708c7119be325447985b902e621b43088ca091eb118400f801311d215c422584db08de236a0e4c0bd016a07240b8822e91d304d416dc5e70f45000606b82f105b6015c3a4800100c911f6238847d19e1215606080bf003e3d1c22bc45700191e3e2378ed2890b1214761462980ba23fc47a4425884a3bac2448eee884b11fc3c7430188d211d42398efc826b11841808855026a109447d846f08d211cc31488e91df6187c77a4629884a23ec42a81350c5223fc239847508d20014230870510d23bf247fc47308ea11bc78f48fb826a109430c8855026a109447f8629000a118430f89071e26120447d8eea920f1094244847f10aa04d447f861f0c5200142308eef11f71c14434c0c1016a137445f855090a3214418e88688c5323ec30c862911ff3c442448f1491f711bc23a84731e4a18a478f48f783ce3f8a212c13500ba10947be8d0500ba23d67be8d1900ba3df42358d1291e7007c00988f291d3007c009857711c3176c225481f8cce20c2212c855026a1e8c2128461018202d402e881f0aa22384474847108fa23d467848e991c223a42128461016a03042a888f5917e3cf2474c05d08cb34142328cf891c302d423080c10aa2109430f862900ba340423087051a3222fc2338cf4915b004c3b388638cfe1c1240fc13500ba207c43188778fe23402431c81f00ba218c678847d1a09218e02e846508e233e240fc855026a1e8c21284dd1e79109602f8fb0831f017443b816c826b2154180846100ba007c0098135084a188c31a818f19ca340c0bb8d1d08ce23d467b461d8aea2382212c13510aa0c0402e8425103e34741808855026a109440f84610c3a189443184631159238646088ce915b01744568cf9118315d446248ad80ba02bc38248778182018402e801f1e8e00f40c34863884a04d402e830110aa344c40fc46100ba007c009846d08ce33cc0c48d1119c215d422588c50c4a05dc4674425826a2154180846100ba007c009817919fe337468181770c4a109423c88f519e1109609a805d1a0904d642a8301026a207c2cb8469090211ec21288630c463c52431c05f0036004c4318f0b1bde05dc3138133025e38f41b181b101aa05440ed88ad1cc5207e42a8301026a21dc311881f02ee230476188db88ea3b52460c46f0635207e42a8135060221dc3128623000a118400f8013103e23d44408eba903f0c0442a813510ee188c31386251182187440f859701aa0014230805f0036004c099812f06c606c438288c511c211bc6f388db1cbd238606a805f1bd2398446dc1db1159231600f8013089e1a0422548c1800a118400f80131182236c2ba844f089605dc46248db9c5211bc71348c19c6611bc71a4877800a118400f80131182236c237887711c223a447ac57511e7113c462844a91d305dc0b98e2c91c33bdc31b8e3690ef18e431a887691b7007c0098eed1d8e39042ba844f089605dc31c88c58d02233a460c81f00be006c00980d511823bb47638df30aea05dc0ed8133025e0d8c0d888ad1cc92306230846f08ea3c8431786350b2e3bfc00280ad803e004c22780ad089522b62539124903f0014230805f003e006c0098149103e15d4227844b025e1a0479886390c6a189443b81511be611bc6fb48779c9211bc720481f80be21dc2378eed1bce189c40f487790ee3bdc6f4862702a238d243bc6230c6e37ac0a88e3690ab04d4191484f99ce119c66d47f199ea119c68c478f89023c4a30cc619090a) (q (ReplayFast.packedGroup 6 0x69a01cc62d0f45003e02e805f1916053c2c9810d017a006c09c800f18ca00e464b81a9038a06f40c08743105900e602e805f1916053c0868139001e31942c9817908c202d40098039012a024c04080a10d0a017c2c78705080a18b411b40a180ba13842728cff08ee33c2040c05d00be322c0a78593021a32940c081b3105100e602e805f1916053c07b81e102761dd43b69019001e31942c9810d018206c40878197007600e46788cb505de33f42dc8d030102060441685e10e85020605a843700ba05e406080bd003e004c0e58705080a18b414b860b19a61d0c38f88510896024441f400f80ba017c64580f70102325c0f08413001d0206019805d00be322c07b80bd003606a40d781b1021e1dac1768fff0eae17ac09d8ceb01420ed404083f7199504e62c98765026b203c435400f806606dc087400b803e004c2ec88e080131954003c6df0afd000623080c1016a017409a88e90272000400584d10a9e155441e84e3000e31d402e817906423294682817700c232fc00482110d8a341c331800e842301740bc81770609003e030866f0d9e21cc418872d0f51002602e817702f21b2c182400788c220f406080b50aaa018402f805d0a0216b41088c73197a322467c8177064207a43328ca3000e3344363866f11ce234c43940078cca0bc406d8007062e002400783b8842311842d68501018202d42a7883d0aaa018402f805d082a119c63f8c9102ee0c840f48cab198a084436283048423018402e866f11ce014c17f866710e620c441183172112084484844e3800204e401bc05d006d134609c800105210ade02e8ca3194e118c652429180ba0a4415b8cf08523209467c84631a25002e000813911d20174005829119e2329431b82b799fe11e4682429180ba0a446518637104a33e2148c05d08ce0a4431b8caa8523119c231805d1a25002e000813900ba002c01bc84f19b9002e1488001027223a409a805d0b66002c67880371a09059e31a8166806f01740bc846108f233fc31a803718ca059e1008704806f017423c8cff0c6a05e40ef8461019e00dc38280bf00ba00740b386c90cfe1b0c44c8cd3058a341c67e82f11996141433182b682cf030405f80b500ba014c00e8551098a1a1426882c519fa332c27e82f702ce0fde16882d319a60a5c65a400b91d2165c00542018dfe030405a84e3115a1542005c1350bce080c4748139000216cc40686ff0c8201741008c7308ce2194271800b18a9080614888e9026a179c00d801302ee04cc1008665074a187443f835f80c219b2100c1390002017467c88e902ee04e400081350522168400d801302660d7c09785e7040616cc40686ff0c8214040ef80bf017a02d400e841510ca14fc34284e309a2209c16281d10b9e06bc0cc85f104020fdc1a542018406017402986b104021eb40678c608d630bc440f45f18a02077c30680c1017e017487a82b1062e17c432f86670e0e1ac468f486588c2030405a85510cf621922d9c01b002618bc2ec85dd0b6605dc097483780be017464484631919209623688f0901b04d42f3861d0272000447485ad0e0a18d42d9801b02ee004c2cb813306c6196c43246d588c633e22d9c05d110a31e22d6c5e700be445a005c00111d2017400d8013001616cc2d683a5026631fa005c1390002017467c80cf00ea04d4474813900020a440ef832b0a020174406829719ae0bc400586d4901b00dc23180cf0a02077c23080c1017e02d4030805d00a6007463f8d13015e0a8c65c8177101a18d429487050aa2131434282c5199e0bdc1698166903f0bdc663432b80be017414ecc8908ce3242148c0010272018402e8cbf197a119c662400191d20a4440f80010c6a18bc00287048003207c2308291053a1204000813911d204d44388dad018202d42a780050bce05dc195817700be16d42b68590903f0a74240847b00023c32408c151094f129c032480d8036004c2b9812f0bba16d23c0c74511a10a4614e848100021e041488dac8f0304e44384291853a00c4240847b000223a409a846100be006c00981771bea3c340f4883d09aa183472180d502a201943a78291042e06c42cb812e8b970b5404244d58c6e20f214ec00102720a741e1cee9090e3bba14ec13900023adc4748da100be379c0028461018202d414e854f0aaa20f41e18151064238ca1e1c177106a0cae373830591be233a14ec13900023adc4748da102ee017c6f3801b002618dc7198151106a16b441b41c98cf616ea000c47508de11a409c8ef908ea11a409c830511d211a409c8475039218dc00081511c7107260008149053a11d42378469000a04e4474846100be21c46d181c902a237b20e4c0bd016a0cac1e18e351cc2072411a840506c62042195c0c1016a155441e8e39064307244684001827221c4474813908d211d400081771b45000609a813908d211bc23a830503d214041908ef9103a01840298e7100023a9c363866f103e3c02190c13908d211bc23a80c1016a1184474831b0aaa3be218dc5a110690c1602f8dec853b11d42378469026a1404002813911d2118406080b500c2017c02988711b463be46f68e7102ee153c2a881e90c6e18bc71c8151103a00042948ea6827323a423080c1016a007c00984d50272112c2ba830508de11d414e8db2860b0174230801f0026112c2ba80c1016a) (ReplayFast.packedGroup 6 0x8dc705872d0ffe069a03bc00f1106019e01d800f000201ec03380771d561224756407780ce04e401d8001001e027c02e817908c2030405a80770c32020431d854e813f059c07b814d01ae043423080c1017a02d403080530c3205f40cb809f091239e478282f101561d243a58fff20ca17ac77183f90a2605dc78a409f829a035c06080bd016a01840298e77013e3c0c17880ab07f21d243a590650a2605dc7884197803e004c2678f330eca112a0becd67091235920bbc1e90f5d059e02f8df1091237d2033c4610002003c01d805d02f2029c033414183d204ea033c17d00f60184033814d01ee20740a083f91056189c0b384871cea3aa478580ab03d2109a0b3c14d00c2014c73c8f0d1d5a3c5417880d9015607a429d414180ce01840a08e791e1a3ab477182f101b223da0a0c061090e39d47548edf05e2035c47b406780be019a09cc03b001e01740bc8461084a029c05040dd863a0fd206dc62b0f4502b61ce8840814f030405e80b502fa135431b822f0a9e15542f188d0813f035c030805f1be239dc77082f111ed01ee03d840108c2020426a809f01430f0c23d84811e19027e05f80b5003e004c45f834b0d0a1a0c226408188c21864434842480f7043423080c1016a007c009808100f61864212854f08961134319857b0dbe0a5c32b407b880220ac318807a8103100403c805d02f2118403d8619018202d431d85290aa901ee200805d02f2029c4154079817a02d42f1845880ef186426f8424807700ec5c140679bde121c6fa403b807601dc007848700f2000406a802d00ce01ea03bc60d00ed01ee02f8df4807700ec007800100be37bc07b815501aa00b424140798076003c000815501aa02f405a806100be006c00981b1037206cc03c8e751bde358c70a81db0126069c16683b100f6249c16c8e631d26449411d82f70f2d01ee02f8def00c2027c73a4079801e017c2438df5001e121c0308e79000206c40078487010206e46b380bd003606a40078001016a004c04a80930142249c16c848708f602b406d84d91e0a399c74a807b00f1036e243847b1ddd02b627b84f31e0a13642e38eec8143076c0aa80d5013f3f8c00d82f105fa0bdc75187ab1d1102060d98e1880f30bdc1db406783b6204202bc077107100ee02b81db00be077c6f9800f0002055402e8179021a11840338f3d0c46187c01d818104020754414406780be055406a802d08c2030405a854f098a37d42408de700ca137c3a58d3120ca01d202bc00f000205540168461018202f405a801b00ae153c41e8555098a01e403380810bc6175426d81a9013e1204050875700ea359a050c15501aa00b4246409f80be356c6f38e1303b201d2040c4c502aa0354016805d02f2014c38285290d8a020424080650e921d2c83280751a9e35a46ad82f1099e1a746b0408182aa00b46b38ead00ea43740554067818202d42308555107a153c26f84d309c2055406a802d00ba05e402987050a521b1403382ff0102120477384ff00c9020617f815501aa014c7828ead0d3a128a03cc0c1016a11842a7800f0002018403c8d4709be39b42408e7880f3017c0308dd101ee030405a854f098a00b403a875720560c9a033cef109023c5a02bc00f0002055406a802d00ae12343c640578c1a003c000815501aa085c01dc0bd0362006c000800f007606ec0d485d10372118402b88691ab612046b3405780ba05e479e87050c6a1e8a01dc1b3036202f405a801b002602542ed84df09a600ec2e781a8807701740bc84611c26059c23f8e16801f01740bc800108c2017c66e8c8b01ee003c6808067194a052c0ed813b20561e3401d805719fe18bc04080cf00f10206317860d00ba017c64581db029605e410b81b900f3059c63240578c1a017402f8c8b03b603dc0a5813b20561e343be82b102f202f405a801b0026037410b81b1037206cc6328c97012a024c0d4868f0d0a16dc38286251a0613dc2f6403b80ba017c645800119ba019c65281db01ee052c09d902b0f1a1dec81c877508c200ec67f80dd00ee085c0d881b900ae319203bc61100ed015e06e805d00be322c0ed80f7029604ec3bd90391eda018465f80b500a6004c04982cd00ae332c04f82d90a421464669882105e212e202bc0dd00ba017c64581db01ee052c09d902b0f1a1dd414f8061197e02f400d807905ee08fc02b90b90a2e0ec410b81a70366325a01dc05d194a030405a854f0aaa1ad404080a1006600ec63284df19e10286262906500ba017c64580f700c232fc029807518ca137c67884d3013e33f466584170021027e05a801301260b34030805d197e0b6466982f101b60c9203ac1b900e90206262876d20ca017402f8c8b194a052c07b81b10102319426f879d19e1004603c823f002102060198075819e020a033c05d001e340402f8c8b01ee05e423080c1016a020404f882b080a019c67f854f107a3cc2033c82b07da017402f8c8b07f233ac0f38061197e100466982f102821dec03383cb0e0e020406f80a1056a0d2403a8c97037a3192050c05d02f2030405e84f70a2e13cc28c8d0319fa21d430585c111321e0204fc05d001e340431b8639010217742308597052201740bc80ac810305f4030805d197e017c64580bd016a006c04f822d045e340c20083f90c6e334c6758cff01be13dc1a48c970eb2))) (q (ReplayFast.packedGroup 6 0x36e7678edb0cea3a3a056c5d90af502ae3398a88814f11bc050409f810228a43458a2e81031a443468a2280f71914334407580ea3df203bc3bd05ae0ca2034c0751a2601a468c407591fe186202bc1090329014e2ad81ea807307e409b40338c9a009a008c2490d7d003e2ee872b10c5002e016879a800b1aa406386aa8003017c00780050002002c23984751bf5002e02f805d191e11c4648400180be0174002813d0022003c23080010016320c05380748017118423a805f00ba04f401980a71b8d000601c805f000a003c000810d08c2080c005846908de11d402b805300f201dc6fc805f00ba04f406080b500c220f42aa87050d8a34cc6e98dff0cde06e4333883a80ef017c03b84db1bd9014e230846908ea017c02e813d0066014c6f6407780be37e202bc46108ea11bc02f80c1016a153c6fc400b840600e4002800f0002043423080c1016a017c02e801f002601dc62b81b900f6153c0058c8d0896015c2b881d480f70004002805f00ba01dc62b81b9040600e4007810d08c2030405a807900ae323441e855500f6136c14e407b80ba017c0308c85027a1c143628c910cde199441d40798bc6075203bc05d000a017c007807500ba017c09e846100a60a7201cc005001e000401c807708ea188c31b805f00f201ec0ef8dfc80f7017c6e3407988ea18dc02f8dc708ea11a4230805f00f237b402f805d027a014c699407982aa0354016860d0372129a03bc03900be0174002813d001e00ec2308869065500e602f800500ba00e403ac88b191900e600780050067017c23787a08017017c41b846908de37a2002c00f00ee11a4237847500ea3be403b80050016004423080a70072000403a800b021a118406080b50066153c399807a806f177c2bf4033800201dc0a6800f08ea11a40168075001603dc230860d0c4638e406a8037006501de03a803900160004008800f08c2017403b814b015601e404f85150c6e020204fc075052102160de8094810302142338ca280f3043423080c1017a02d440785b50ab215fc2f085df045e153c15b407780ea00e4005800108c201dc03c807b901e16d203cc10d017a02d402e801b002615642bf85e10bbe174c11788290352025444f407780720c6c005407580f211840058011001e0004030805d010201ec0a680ab010a027c2cd807500ee056c64e407788c2018402e80a702b6330203ac14d08c2027c07b810d00c2017432f866f00ee036c4348075194e342427d84190f8a017441583f9062e33b43e781e7078901de06080b500ba02b403b8ca70d8a155206dc14d08c2027c2b880ab0e09027e055801f0026113c34c809e815b18d431c8ca68157017442a8158813f018402e808510ce199466080a71939021602e8d13014e32aa040c001029601ee01c876280f3003c02e846f08da2baa03bc405105501d6060801f09ae12f201cc011075e0e8c421403383b603dc019902b0f1a085c0dc8d5e806f0354002805308ba00ce0a08efe8017003c31480330002002c0a6810d00be017401b81810f8a20b201bc0db00670b6c007800b00020534008810d00be01744078835030218a4407846108e611d42378005018202d4030854f107a155401987051d061e24362887f0cce3c9a019c39700f1002e00786290002002c086803301b6118406080b50a9e230c09a4033829e043402f805d03021d8a005c00b00ba0004086805f00660604008839b106900ce007862900ba062c0088461018202d406d855500661cb41cb80368067118406080b50002003c00580db0a9e13142aa806100ba330c07b8011017a08cc0d8803918ce00cc09f87750ef641947f2808301a233543638d1b10b60a5c0cd8cb680cf1c7c382403980ba062c23080530fe1002e02e818b0022003c0008461017a02d40a4814b1952002c67a84631a1e00e406d82348073043420280370c6616040564037818202f405a854f107a3cc4117400b80ba00040a58ca90292062c008810d08c202f405a801f0026002c1178235080a0fe43c3846100c2017c38188c50af61b8c1c5400b88c2002c02e8001021a052c65480370e86231201bc05d031600e4382401180020174008803700ce05340a78ce280cf00dc007805f00ba321c2398dde806f000408680111096052402e806b001e118402f8037190e11a42378dd900ce211201bc0010022053401b805d002200040a6846100d60524086884b00ea019e06080bd016a135431b854f11c61552008c05d0022019c03ac89519c1019e02e8011001e213c02e806100d6118406080b500ce136c2918067098a000402e801108c201ac0298c630066017c64380f700ee32840ed845f00e901de31b80da80cf00040868461018202d400f80130a9e1f14225405390d2030405a84df0a9e1544395800b0e0900460078461018202d423784750022033406a887111063b546ac8e2f09be18dc2a74011800200b4032800f08ea11bc000802d08c2030405f80b500c2017c029801d0e96419443888831cd2378c76a80670c6e03dc2a784c5099e137c7678d590832021400882cd058a3a3a033c05d0002043402f817f0ec500ee31a862f0e09003e007806710e201dc007800100be019c6ed814d007600b423080c1017a02d400d8ec9090e3b0c43486370a9e155426284db09be354c06680650e96419404181b1036e) (q (ReplayFast.packedGroup 6 0x67411b8219869e1a042aa81a1048a146432a8657086609820cec01f02ce292c0b3801f0cb60d3c12286390342299c5238a5f069e1bdc51b85e9094a12e452c864506be1b942b183ae8183256c4b1896b094a0c2a00fc1670dee06742f1808d0b82007c21980c112ca1f9c0ce808d0bc61bdc2e0801f086603040b3890312d625444b6897112c62524290868d063a17a42df86c081831a04060834f077a068410c83931ed508664378260833b059c10c819d12b508660b384c5043206761a7824502ce18e40d0819d04e621bc1d7c44b04c21962139c5630dee06743724245824a09cc1b5421992ca258c4b5895112e2129428d830b08ba0eba0bec4bd003204cc31a4171834a196c2eb816702ba203c12284d506aa0c1426b85550ad2005c37f817d043218d40b886ea863716942a2401f811a178c340801e838b1c741aa83e10bda16cc18d81c51f16161c1fc4489901e09163408489088a0912143c2870cd516fe3bb880287771bfc208417d8b7e1bdc0e887e5017202ec1dd84f902fa022a2e5c4d70ac2172a354c5610dc91a7628684bc885f19ec1adc55509120d6c1ae842e8d1f0e647d046798cf6232a32fc67b0cb90ebe2f483af087d196e0b3896e8c73135419484d7002e009422586588c6b073c0e980e3012d187633d8554869312941a4455589aa0ca432b453b84da197227ec4fd0ca9146632486470c4913f60ce84d4848b135434086550cae10cc1228624877310cc32d401f803e13f439d8624811b178c3408019011a11141dc419d834206740d286490c8e3da430e862489ab1b8432484d6843304cc31440c184a218d4312401f816a030400f855509d1059e10c8167088e10d426a85590b961d6c31241678bc2156c0b381a503ba14342f544d58432111c21a83550ab213542e584d70c4a0674060861c8a1f12fc286850f0a310f0e135836a843308641e1855b034a172c29d43c389aa17842ac857f024e045c324864707863da405e861d8c161872317c05d016a03043174635817e0b12317c553092d18a630a821503e2073a313c6190429189630c80270c47068426b461986b60d740134615839e074c071823487730ee427642198bc20d541f0819904320b1432484d484330f841aa81990bda0c3c10c85590b0a15e22f8c423004d17b61aa83e109c60e2a033c67b00cd17ae220841b0979172e37b835b0c921b922e3c4a50f05170633d876887e30fc438643c38bc21b7c3248647078615fa244c65509121972291c5590a4516fe06181ff0775134634084d08b670d541f081988b5b0ddc37745a18b2615161cd86ee8a770d5426b45238b3615e228cc71d041d145e22085138d021952282c67d0ed1140633f87fe884b141c21244ff8d66127a27ec6490ca913de2cd87be89e7011c072809289c700440cc44db888613ba26bc3bd1f060852004c11d0011135637b83550ff1134e324825d0cad11c6324825f0cad0c9e33d8326856b1a5415a847085770aec16244b988e2205c25c42bb8c920aea233c32709861304298850f08cd134637b8f3089731a5438544778bb611da1fac6e10cd10c6639284670dae1a2418c83f50f7a1fd433b44a78cba195c222873689470d14205418f8e5a063a24ad0ed0dad123687d86d689131b8419444838b521ba2240c0c30459063e1a2818e88ff1c947e1447b8a7e190223bc53f0c790ab61a382ac88e31a5433b44678e4a1b3222fc50f0191085e10b82c488bb164c3df44598092025221bc2850cd9104e19d8412884f10843274425864e12f220bc6f706aa1e2a20ac50f0d65104e13382e487bf0f7c0cc43f98de61b921fbc5070aa90f2e1068207115d0f1679485790af6106c1e1c117004d0ee6261850709dd065e013812d032d092612488d8876f0e541c440018002217a1d8c1f707d50ebe3f08614872f008c00c8132803f007c1cb43ad8ac6009a1d1c33b05d50e5e06084c2869319e43f185be864f108419342178606085a128c2510486195a195c0f10aa90c9e20d8654864b143c357421987c20862190c4b509850c6e1f0820a861725ac1858970862f10e414e430b92c625b43c1896486030c0452e430586aa1bdc37243018d22295217ec68d0d2a289217bc68d0d2a295a03ac5650dc901a603a806885e715940a2859085df1cac32042ed818608d216dc68b14b50b5e1e089da8577090c32d4081810228aa15bc0bf004d0ad615d88190e190ac6138865a853b099c32e429184ce0baa124c209114108de000885c842f0c3c36742118bba2012001c2f30005029e28a80a6840700d42e5420188ea20920f3c3010849063e33e8494814703c405141678ba6059a0bcc5e3106505762eb8718827b0e743a940fb8dea1bdc0d680230356031426181f7001902ce37b801d017e0b2c00d80bd1f6e40d402f805d027a02cc07d8179003e1bd406084c3030e13ec0c7806102ba0bc40f0800d20f628f415a41418e4605020efc34f0331015e0fc805683b71c9c376411b82361faa0ecc71f0ff9072e1d686f0838b1c747c8419586163cba0bec17d032a025a0ddc04904e9066e25f84bd0ab6065e20d857e832b005c00c82c5018e12f20c0c5990a8905f605c80bb058a009425e4177844e1fb20b3c1a500a5056e1aa838282830f647c841398dc219b209ac6e3070d043628881ff0e26182a084c6030e2d) (ReplayFast.packedGroup 6 0x25bc2ba867b03f6178429c86c7093e0c2c3b381d51f2e1fea15bc96f0d8e17840fd867b09a60f2439586cf0dae14dc20786550dbe191c2bf86b3022e0ada207c3c903f619ec39586d70a6e1b3c4b786c709a610d420786b3017e13da207c3c90b2e25ba1e4c67b09a619ec4b785e103f6210c31286f90d8e3ca4207865d0caa15fc37081170791103e4b788430d8e10d427b81fb12de19ec2f0840f0d8e15d47cb86c103aa153c05c86c28d8f19ec362c4470a75103e396875f0a721b5c11385370c02103a0fdc6190c7207ec324825d05020d5c12941fb868e19ec30c8345066607ec843896f0bc21b1422384350d8e045c7b4832709c617a4369d00900191b1e33d8619068a0ccc0fd86c50f8a25ba0fdc65d0caa0a2c14b81fa8d8b186431c896f086a111c3638117108614bc36280268d970e2414586570d931b841c246c7888e0d1c1a285e11f2e1b0a362c64904ba0a0412946c3812e18d40ea81ed04691b0604b87670cd51afe39684e30c491a4e11386928d5707fc1f545398e5a14e436b80b70446039c314446788ce077433881f90191186633d86ab003d05a630c85e11e5205a401341fb8dc207ea176c0b905d91ad60f681ae8a9f12cc1e684fe861f013c09942c385860b2c05c80c7061e153a358c4bf0019153e2a7849e8c4f009c0d086268847158c21145af835e02f401342218aa61b4a08ec2e905d60cbc1654057823a08842d7863f039a015c2bd416d909232844268c7082d7129415a40d382da05ac06946ab8dee138a34fc44109dd1a5e21a855d0afd19de74387db1ca519ae2a9849e842b07fc10a465b8dea14bc354463986060b1a314c705205e0742193c32709790c2e05b830a8c4b14e42a986ce82d73f7481982d102d5188e1a783668c3b07dc0d745e9816607440ea85e901fe416c027800d0c2f106c01345bd8b7a24122f4c02500421bd40d78ff9018a0be67a3800c848b17a403a824481f30be407c43b38a7e1d9a07cc3b301f1180618a86b28bdb07fc30580c707d517a61a686e48b973da4013854f017e13fa2e3c5d70ad2068c2e3869d03b9171e2eb846703d612f40d18f68833f067c0f5416989ee045c0d0810b039e05a431445398dae14e436745c18a5e1b922dfc0b9016e0faa2dec947055e26522d6c46d090e33722cac6570dc20d922c3c115004d0d4e1a88353004d14be1ab852e8aab0bcc7ce87f88aa702e405d86b28a83158423342ef8bfa0bba29cc50b0a9d135626a85888a5f0d6401345198a12153a287c5e10ab607740e087648913122430a425184a2143c24f40c191520304525450f8a4e0b2a0fdc383070e07ec1f545058cf60c3c12882ca89fb15941ac86e489ef17847948027022e15ea271c5dd0e89137604887d289ab1d842da44d18202040c37244b38176031411a44a383e20faa244c1f3039d119e2eb81d687a7051c2c843d187a20f4a22ec5dd0fed112e7ac869709663d9221fc4dd0c8510e615387a5054110be1ce873486b70c641b241c58b3e14e20dfc5410a5e032206ec5e10af5007e00f80dd1316037400f834f038a04a41b581bf0bc221e41ad40f981f243c21e1c6770fc616f2019c6e50c9600ca1d7c4310afd0d6e37b835a874f0e541aec72d09450d6e134825b06323ca4228857e8633096c1348026857b0c54188866e83b319f427741c581ba007c52841c38e3e1a7c0ec86cf05f61b3206ec0dd003e0d54524897d0726070a0adc35509c6056a0dfc0210c4505c6394817081bb1f9c06e417d8b361d0a06ec1c5003e05f40df831901ba26344ae89870b8e259c27b898881bb0af418c83a704f228d452980dd149a293c45384a5075e084c21f8a150fc2146c3f78616863325cc13c8a44857b252c13c89ee8433166c37441c382520d9a0dfc01f0dee178c28281bf131209e452741bf837e007c37b85e3101e259c2ac859b0a461d0c09384310c32070c31241bf803e07141d3827913de03764908a53114e293418e82130d1a03743608521037e28520e5c4b50ac6114432584228387093c2c685ad0331037606e8806837f16941d286ee834b169437740dd857a03720bec1a50ac20d5437b87b509ad05c61d58fa282cf144410540a98e3a02a20aec3a51f11007e00f81a5037e196c24481bf003e175c0d2810902e2059c0ae865b034a13542eb86f70396158430086e503ba0d740be41bf803e0d3c0d285ca8183165450b401f803e0304268871d0cb61d6c10c40c18386196c3f381c302ce25940e1816712d6070c32d801f0182215c33d84670dee019c0b38963108225244ad84a50b52223c1098b87063203c40df87fb06b60c2e062854e83871bdc00f80c100ce0d3c30e81c3078503060b3801f0182196c4b287e712d6143c4b189491206256c4b6831d094a147c6198be90f6603cc063834a848b158c13040c184d60e3c7b5408d81e208d40628552803f007c046816714bd0236185816712d5007e00f8167148e059c1858962803f007c0468167149502360b3830b12c9007e00f80c10872023434084fc8183059c0608a6702ce0c2c4b840c1803e059c060865b146e21ac2528783048a298a060c01f02ce0c2c06083af8e4a02a2185c34f075d09161a782450a3219ec217882f0616195a1fcc50d097d0ebe1d2870886170684874427384d619620cec5630dc9007e00f865b02ce))))) (q (q (q (ReplayFast.packedGroup 6 0x67a3c0c50b06ba1cd4078823a8eb71d6c36b43978aea0e5a2f8c04f0f0101f603e87ab1a5514f62ad85970bea1622077c0ef0469113602785751f0e04ca1c9c3930a79107e14586ce883706b410543778ab21d0c2bc804f089a107c20d858d06ee0dcc00687f8848b0d3412242ef824e15d42f841f984a21e8c1d141ad8e46103420582ef1f21069e0d381ad03f2075a1cbc04f072e113a03ec07d0f56372c16a8dd48fa7005c010812e890302e424043ad809e12b213dc2d505a2395202dc46900b50666026804903a5016e13d805a8207040c1d6415f82be18040cc47b9874a1dc201cc0390f7106a607f81a88fa3038c3e7c047012910861c98f9e815728840558a8e87231084260433f8e5a19fc19f86d686d71964370836a806f110c01b436989f6013429c411f869a0e4408f83688e7f0d341c8873e8f7f192c33447bd869a0e447d047b584c61bc23d9c68505d51ec61a684fb071a438c205445f80460064096431380c20c4c22f47af8dfe102a1d8cddd1b3605346704157876216420a7c1f9035d015e02b814f1ade055c643414f82a6053c63847998b3a1d0a3a8c6f70de6431c1f544dd8e021bfc27485f309d90aae34284dc84770c543cc4055847600bc02a825705561d42257c463095d1eb612782ca8f2711443c9405581b2015206fc6bb01bd0b5e1b28f9f009a04ba0dcc1b90fa10ae616b8a0081bf037c15c47ab8f560b4c1678d2c8f5734a41688dcc8f5314bc1c2419f8bae067a3d1c71f0e4d1e8631b85b48b8707e42e181aa89c3039c27085188f3b041c0d3427781da09da3cdc02f04fd1b5623786d48f2f0a1415345ab871e3e7a056c5ab01591e3621d81808f170b4c1688d8a8e130e3c1a68708814311d405047898b3615123bbc7770f1231741678c608f130b441698cb08f0f0a6c32b47838ab2165c2c647818aea113a3bec66d0ef71b841c1477798be32bc16a8cc6832715840c944a78d02129a033c5e100cd001e2ef8441000e080a158c683088e0ac23b6c2e901ca02523b5c0e90f491da61fd83828ecb089c31f44df89be42123b1c60706f11d860a3858a8ebf17e4404433386660a0c153475b85de1b323acc5490dad0f0e25283c28ea70e741ae474581120baa3a0c4d1004d00e601c81d68e77011c04d47398d060baa39bc2670d06195a399c0e9045d0ece1d9802685df144417747278c12082a10ac1f904291c662ac859582861632193c5e10b2900fe01f832685f30be420d800c8e2b156439c46c38f8a17642cb86c1809e15e21edc68307b506e60dc86c10d851c36340865c8e1717842bf46f1871e14f20dcc1b90d85059e00281670d591bb63768e7b1e0a199c78e46ed8dda39cc3308e7c8ddb19943318f068d8734ec0d98d348d8306dc700436386c6104235fc4d10259058620f844c81fb03f40b0469d80fe2232041c0150046113201ac1b5006a020a317c6830ca907f60fe8f368c4b0104099452581d208d21e8c67b0ebd077e1e881df0a4a102a0c1c1430305186632284368bff014413a45f7874a09ac1b286e10dd61bfc32b45ed8c9619b22e5c1291f3d171e36f81eb03ba108434e45c1868a0e5414282a08b5f3b8c7568d6710260b4474a45959e5215e22a7c3d7081114ee13584fa8a730e347cf44fb871a14f220cc6670cc63b2202dc4fb0832016a282c3ff0e09014e2e98052891f123c31744e388d23be2267c3fb054d12562b086030b2112361c786d088e305340a58caa88b71b841c344158e3e3e42207c67f0e5a0cfc36740678de6019a0bbc72f02ed0fc6341829c84071a043a040d181a2080a159c68308e1029615980a484fb199c3d8907d04f9087e39085d1043d0f760278f87025d0f6e13388ca84ef010403941c38cf6070c13b43c18bfe19021d1c6a50e290bbe18487a684a30f741ed80c8843f17dc32040bf891a1b3202bcd9d19c605346ef40098cf60024135838f0b29002633d80570012024413383a28013015c2f18009043e000405f423787820fc210fc67b0e5614fc24a86cd0392105427440bf8cf6015c2f180090a7e1cac36b8347092a0d7c2698433004e02fc2fc82f2817f087c17780c88013015c1af85e30cf6134c00f82510012110415b865d0caa1b7c370857f022e009c02f80bd017e0fac1e44009846e002402b835f0cf6134c20786550c8e116a233c1e710ed103e004805706be19ec2698433081e116e36f80270b6a115e0a2858c881f103c02b835f0866196a207c01f0cf6134c02b835f04a2002421980270b6a05142b2845b0b1617b400685c0879343641c243b38a5e01d2004c0570bc619ec4b7844100110ec6371838486bf19ec222853a84a3178c33d872d068a1d7c40a87050dae195426f84cf0bd2028c00640578cf6134c02b82670676104c465865d0cae0bac36c86e10c8e012c04486bf09c616c42e5801b02d21414128432781c2025a15bc647086a1952001c0d1000507ee2eb846680af19ec30c896f03f6178436382b703920d7c39586cf0dae1a84351854b07660c9c02b807309c617a422b806a86bf19ec15b896f039210d432286c709a60ec41af84f6876325bc15b81c9086a1914363867b09a60ec42e3835f004d0ec630c82b707921a8419386a3039225bc2ba856b0cf607ec2f08539086a1b1c26986450bc218d41d8800d1f1e16ba1e4c2b70392) (ReplayFast.packedGroup 6 0x39422546c18d8215ea368c7030e021b3a35ec6df0cd91a6e253857e83ff07fc06446998f8614440a0469385ae1f4c0a283b28cb70464013415b87c2056a08fc269023d189e38185788067158c019461d84560d0a30dc0ff025d185e33e91208c1b165c35e44e18bc21e7a114c72f0451123e113848f09c117a612782c88bc708342e3c07f15f1059e0b38f908ad315a442b8a208b0f02d42bd4569942a166c51040b38c0602ca2b3c0b91e9108b605d80c50459132630380c8898f159c2b484c9098e35422b4ceb9099a35522b3cd571d9a132c75d45558c3a1c9c0d745338ece190a297c2a509ce0a8227bc2a505420114273c0eb00e50b8609485aa83f3150c17082a2836b1d8c0da4001800207e21d9c001076509460008250847f000411f419d80020672254c0010acd129e000874684b3000412c41138002044a132c00104c908ee000823a891f00043b9441b8002106a246c0010eb50cfe000833e855b000415642ef80020bba081c001020500ce0008032836b00040da440780021e4a201c0010f510f1e00083c6838700040e1432780020c9a0efc00103bd0e8e00083a28803000431341fb800207ea0b4c00102d10fce0008616878b000432d4245800209121d5c00109ed0ea6000855486a700041a941bf800206fa1adc0010a5d0c66000831886830004253433580020f120cbc001032d0c3600087a685f700041a042f580021a6a130c00105e906b600084a88267000419a410980023d72067c00104c1032600080c8817b000429940278002009a05ac0011e5102ce2f48108812f0b2c5c0830d1f210246342809105d101e636680011f220bec1074061800206b202fc5d30b8d0176000835a803b0fcc30d401b88623e92009c001024a161a000c0cf00020eac40d800180261e2c06783a90002006c36881328003033c3d9860d066e02f405a801b0026007400080970d2615a40ea400180ba007400080cf0f66183405985e300f2139c201405d803a0ea44258834803b033c306806100be100434c4001819e0e54246801307521e2c00d813300021ecc30680cf066e0d14030805d003a0a9413a87a31096101c113848e8f171e2c00047b3819e1ecc368c39d0da11ece009801b075204b4067883500020e5405e80b500be017402b884b0b3e08ba3d1c8350753033c1d4806100ba0a9443c826b10851a661fd83888c1b018402e860d054d18f639684528c2319f4281460d872a033a102c72f04090c8e6508ce50c223382067c7b30fb616643d187db0d321ecc31e87d1106a033c05e80b500c2017430683230fc608d43f0814d194a327433284708fc71f6c2cf87b28c7b169443f460d8f661f6c2d2860d0f661f6c3d180cf106a0c8e10983228c1b1ecc3ed860d0647167c191460d817a1e8c05a860d046a18f4030801b00261fa43f18d7c8fd31e8c05e80b50c1a08d431e801b00261fa43f18d828fd302f43d180b50c1a08d431e801b002619946c387e3871e04ca3f0c06100be36f46e186651b8d1a663d987db0b4a166434c8a508fb7235c3e8c39b0c791ece40780008f470e6431e47998d1611823cac0910f6518f63cc863d0f2a20b231ec63d00c2017c2d381350b191e6636881490c7a017c02e801b00261e5409980570b3e226a3cac63d0f171664429463d90360002271c5d90c79033e4078858814f029c68984e31e19029e05380cf1a09048e1cf81231f3d0946298904283f313442b78746836f0fa43d141b583f2094420a41b3836606dc0da8d8483672bc40d98d408db727fc172457d836a000a2b4c5d7039b073400f81ae8767163446a86db0dc606760ce83b28acf044c2be423f8ad2159c01340df847e037a0a9c1531c9d06560ca8fd907051d0602e80410e811e060558ed88edf1e2c5784765805a03540aa8064871b1f843ed41ad8f860f641c681ac8ec3099c19d865f08a60b0c175475d8bfa1d82085c14502150996297875c84b3096413280268ebb401c3d446bd8ab21dba35ccd8708e2371a35bc6b71c3e1ae472646b78d7a1adc711458b86e61632084c5610c0604240fa858a8dab099c32f45e98fd214b62c281f50e2d048636e86e30f59044e0898121004d08ee078823a85e30bc43ca40cf88da1b5201ac0cf006913d60f9852c83c71bdc2f4400383c6000a270c72f0ec90c5e3428316895f13d425743af8c3e138219ec5df075d034e19e80d28e33167438c471b8b321d72361c5d30e35137e0e387d085ff156436142c381ce137a121c243058507ee2b081fa823b19fc08e427d85fe09f21e2c5e107891aa637a86a8838b176c0e244138d06104a042c0e301091d1e026874687fb0ff43824725912e3b0a23bc72b08ed16ee091879888c311844ca45a18b360ddc7d14461930e1fbc3f8871d132e1c944c985a108c2263c00286910f02312a230c7f10dfe16ec4b587f10e4a1684220859b0fc626044af89930a3e11842a68c3e8fe31e04374441b8e46106a3c0c59b12d51d66396834508a5103e33d8758867f103c3c0833e8fd717840c0428985121faa3f7c31b12ad1dce39785dd0ee61cf23f6c283050a1ab23f5c5110d5d1f963228202876f0a141db47658bba1d9211dc50b04751f8e295899488f71cac2ed847a8fc31f8454d869515411f863468691152d1f6e54f8aa70d162a923d5ce311bca0544674419f8c0a)) (q (ReplayFast.packedGroup 6 0xeb42b284570c6e132450b41238e5e102c208822b04520e0421c40db809e1cbc06d83fb0f61036e027872f073a036c09185a30305048e1a684fb0f460a2c1c340db8b2e176430680db087e1c1206dc5970bb2079a027c39d00d6013a006c6fd0dea1bec00682f909dd017e36e836706ca013437c826306860d140698752807b00340c380d3051600f2027c39d0fae1ed41a683690a7213ec02f839d009e1cb421786111ea23d3c120404f82c60d341b4853909f6017c1ce870904b6013c3d3805b0f7a050c14584ad033a040c21384dd0b1a3d44208404f82c61c2405584fb04b601841a6836900be0e7409187f9084e193c218835109ba164c0ef804f000a036a04cc72d01310f3678b861d1a3d017e3f3805e80d300141ee405f869a0da402f854d00d2048c2d880a1142d01a6384805f073a058c05583690a7201a41e64465899e0e0a034c53902320d34384805f0f6a153403484fb1882096c1ce8a11080e13320b1c31909f505560b1859080d302840aa806887bb020476d416382c6162202fc7e7068a017a1e6c34d0b6a1a4a02fc72d073a104402f84fb0a720da41a6814302e6090202fc72d073a10441178f75079a017c2da834d00c21fe42eb84fe80bf1cb41ce840b082207c47ba84fb0a720da41a68061079e17341208f4f0ab21fe402f908284830e1c12083b283171384060818a82671774294813302ed079e321863f01e614a4284855082ab15d41ee41338bfa17e409941518d7205540a88d7480eb119c0f3847d08c900ce03a8033004d113e011844e873f1dac1cf44b79462284c28f8a1c88e311c4648447388e61a1a164c4b70191077e16282c90172030c06381de8b77249c866409f9e4e020604f808086a70d4c2dd47258bbe13b2266ced51d7a13346ac470d90fa2332343cec50f1e338a1d0c3a10e5210421cfcf7306d905be1cf872d02de3e7a066c0cd01aa34ea277c4ef097d0bf60118019025d08be05c80c3045d00ee01d81bf0d0d029e05c87ac813f027c17e40a18142029a33ac0d30815192e68a8d090cea3332232c1e708c918762378f228c133c5c78286751d2916b6397861c8a2716b43044343a05a0d0c04944c98e4a144c4308ce0890b15d421884c886a3177c2af8fa50af610c408c835100b911ce2398ce108d63372239c4730909185e220854c8c13339c76a846f1d91175e370864b0c9a16ee2c083668b5f22f4541820912010bf617e8a328adb0abc49145218a362902289c88108c6336a184c3090d5908067658e6b0cca3b6a0b7c16f0f75013e02785131db1013e5168aa1151619cc100804f152d144e289859714bd144e53f8a2d154223e445c820916f63dd4195852117f902060408a2e8a031bd42eb887a86070f1c1ad87f881231e5404883030f5913d62ef85ba89e30bec3a280c8853b0f6c14e42c1804a0cec12c867f0581042630b810889930d441b342ab824e045c1e3417982f20fcc155449b893604ba240c71f0a010f2e30484c885eb120417a42498a921b5a101c4410e19001e10187e1000d04f609e83cb049227ea1a8c6e306a10a1e3268286897b03c427a41e38dfa078a19ec6470a250bbe2ae833c85af15b41774273859a16ba02dc34d05ad00c6018805a8073158401c413d91b2221c10988ea809f0e74322826b04e604f402784f0865b0bac174832d059504de2a084bd018a04dc3b946398c720a8218cc34d071e0a141c3814503960c623b0c58106320db21a8c3510b0200dc1a9475b828a01721f1c3e507c603222afc39d0dc6157c2ae805c815b10f42168581016a02b2393c5e1039d1b6e16e877e8da3174c3c6469b88760fc2302c5990ea9145e2168180882b068401342a38db60a8a1d1c7d9105d08ee38f872707461052024c0490f65004e11d826904b6004a11dc36506da04941a9401380260d4c1b340998da2018c11d86d6807f026401f450388821a6a14ec67f06760a74133850305d61c7c3e845038cfe1d8222cc45905c9038e07182e688f31a14281436b8c8a145a100c36b027a3ee421a83510b010286050820119e211e467f45ad8b5a338423a8ec28887167422141d78ab2174c0eb81dd0eb618143ce47f7851e0a6c1c3456b8ca615aa130c26108111fd605d834a8a2710cc28947f185520dd415143f98c060fe2207c71f036e1d8c3f480c9068f0d1c207438b87160a0c0b347ef8aca115a1a0c68106811fa61f386a70829183e301860e86d709ac1b547e3816a15e234dc5e10d02184c38681170d3509b611f81d684bb09b412e80268cb3003436980d28c4f196432e86df0c4d0dae32c836b0fc3191c32485808d370adc32a86df0db21a6a3efc5590b2e1d723edc5990b191f46161908501ca19aa3d9c093124e19aa2b5c56b0dc9116622c82e6848b0b0c24f40cf819e191c12243418cba10cc1a044d181760314119449b9f1a134201fc7df007e126a3d4c34d05ae1e9e7c684fc8d9b142436647a3828a0b5a3cfc42d0755185e39586168f27174438243a7879e0e9a11dc23b08211e2e2ac85908ee7014c2868540833f15840cf45418ab6174c01c41938a8207d40c94767816e02ec305475b8dea156c37247478d82009a2a4c5350a920322160c2c105c9196e371837f0b211606095865a8887177c221857b0af210c408944438bbe157405a81130886160230bc67d0c2e) (q (ReplayFast.packedGroup 6 0x1be41c29095083d0126003805b0b561bc409580af05160a0c12d80390cfa0d341c787b50092048c2c0848504a214c42f98725028e1acc25a809d070902be378825b0072177c33e834d071e1ed401d8383070e16fc0a380930092048c24287510a62033c392400780b61ed41a6838f000a0e340ca80af00b61ed41c7834d032a0e3400280390962001c05580c11d31001e135800680b700e402d867d0e3e0e3c1a68163036e02cc384817f0f7a1bc414580d384a21b5a059c1870071016e01c805b09ea063202dc18d0e1200ec01c84b10bf602ac09e4039871e00e4059834f0ee2016c0ed801e8167016c2a2803b071e02cc1a6803902361bc42d5812500b61c2417085a50196076c23f854d0892028450a40cb851e06a403940b3871e3e2402d405f85c2294202dc03905c2063201cc38f00720d3c7b586230ee2096c135826900b608fc194805f0c3616542d48a5080bf00e437b838f01660d3c7b5826904b6067413587710f4e101c213805b02de188c620803b1f2a174c06586c30302161411885230ce20e1c0df811102be0a3c02f81330f5604543868ace81670e3c01c8f6b04d2096c02d823f04d6188c37b80b30c06055424d40b380b60e3c01c8f6b04d2096c1a786f70ba60d4c25a860e80b70e3c01c8623069e1dc47b5825b01bd00e602d838f01660d340698f9f0e1200e47d0811f85020a0c08f4039869a1f4c0c1803881a7016c37a834d026e16aa02dc38f016605dc094838f0f6a16ac39d870902c20d340fe839300b61e8c147828b0f4e034c1c241fd869a1e8c1c340af815e2f720b0c38f016615640b08599040e18342c6858903fa124a103cf9f02320d34216805c840b10ec31341618ab20e3c1a681290bee3e8c2cd86f90e021b043fc81610a4504a6059803b0e1204a40fdc2b91525013e153804f217e0e0a059c7b5016507a611d83e9019102ce1c78f89016606363848a50816702cc379838f069a1fe40c6826b0c8e19242c0836c83cf166c215418d94762a2c4ed88ef14e203040c68348818303045454137826e12d42a041bf846206fa0efc80b108d06fe0df88a283b32bc462d814d1a4d06fe44688a51112178c45841118462044209ec231027a2e42088c91911ba27b408885c683171dbc6c440499f3e04640c385df0b96062c21881d900921bc20d4c5bf0705062e1a6805c830f1bcc38f861083071bf43d4417f8de61ea20bbc16b0de105be35484270b9d05ae12d803b0e7e1ef40a18283051e128c0bf811f8076047c39f81430d56040c2c840398d52109c01c40cb823204ac01384510195058e1f38283070505462f984e88167174c05941338426081c476407580ea044410988ec82532a2c51d8a89152605ac53841238ab2006c2c088c2822b28b434a8a2681bf135c06f81a88223228c03a88dc81bf030c16283de803b084c00e40db945a284c2528a1a80fb01f40a6877680e301c444440d782a211c463f40cf8a5a0c82022c04500e5032e09587e28183276c1578930817b0fdc27640af94be15b44e340ad815a0bdc18040ad94ca0b6c530409f99de3b942378ee2810f1db41724081947212da03ac209040e27f2038c8b1041a228a031c6f50f25018606387f4809f030c05b834a80770184027803b073a3e7c08886f1069a1ed403885a703061cfc81683ff013e19d4031404f8a720e74027803b00ea167c247407580761bc41b0839d009e16b439780750f4602b41eb83d5019202f404385db010217e43a64087873a01d402d803b009e1cbc37883610f4602b41ea83d7017a09ac0438081092501d602786f104b601d2056c40b05160e22052c1e91c1d0206027859f007501d601d85d9015a157c3e6404f8a721f9c27d826b009e04a4528406384b601d401d404f89f609ac1ce804f0fae2942027c4fb04b600ec2cc855901023dd403183d7009e16242e9860a80c70e7427d8361013e096c031804e813f0a2c3b440818232096c1ce808108221c040274081807609a412d8299004e1664216849880eb101c24c405f928624042d785c71485013e1ce803b0232145c3b0403d833e0b240fd403b807a1b7437c803b073a3dfc1b382991ee60d8a01ec39d00760fb401e84fb0a720da41a68299051e3dcc208840907421ef41c38723077e0f3c2a1807304ee051438487b504b602ec065805d080e204c18c84a1096a02ac027805f0c123a5473c8f171d5a09cc06f405f80be12bc23187cb0102287c14f8e991d0a3abc6b580a505e1017e7388ef304fa3c02027cf231cfe3c6413e8f0c807b10bc01d8f73073e05bc1b6403b873a00f427d8369009e089c2ee872f040a1cf41eb83d500761bec31480e50db603240df85f902ed00ee39e83d507ae08142478539022a13ec22e80cf02660b7c2d680c90bf200ec0bb404f807a0e742e5811b00be1f9c027405f8fce017c39687b1007a0e742e5811b0b6a0d341b484fb073a10bc23283810481017e29d8369069a00f41ce85cb095a018427d811b06321f9c02f403181023a847658ce91d7e3b4406b803080bf001406085b5015601d404f404f8b6a062a01ec39d01b61b741b28263073a036c36e836504d60e74027872f01b61b741b283670b7619d401e80db073a013c0ed805f0db21bcc1988325015e19a405540db8a760e741a6804f01b6048c3978539082208a40ed878300b6) (ReplayFast.packedGroup 6 0x1914323823b0526060438d8701094e05141c54293815208fa122c22d048a108c32a86ff0d020fe410542458de6091211dc71f068e08ea136c71f08a508b600380a9087625ba0d6c2930e5a08b4136849f052a102c0748381035a163a136c22d0e5a0a542058311070203a40b5858e845b1cb4872841083f7001c4cc409f83f6027a0a9ccad02a637220f6cdc1194605346c041bd83da06f4116411f8ec6047a0fec17d0e023e8a0f6c1ed03f9055e0f8815681331c0c04c426382fa0976380821884b7105426b424589fa0972112c67b09a6099c36a841306760cb45c08244843f001c4aa42139f1209b20d2c97d0c322614109898308c225fc3458fc307361c740d2800512a619cc76d421388fe26120d9c67b036600220afc55902bd07fe49d868b127d07f60de82f4838b1e644cc4133800e0422092c8b9058a00ec1098d4c821322443c4888e81cb1b7c0ce40cf8a020a72051c1ef0f4a1972049c65d0caa191c12e405d8cf6017429580070126028c39580cf12dd00ee01d88b8819f176411240bf800e2562049c67b01261cac2fc80bf08a61b3c2a5861f035a098a05fc5f90bfa0ab2049c0a30a7e024c10f85db026611ec33d872b0211024e29580a30e56024c0e280088127033c33c853f0cf61cac05f80e503fa0d7c04940bf819e028c395853f08f619ec33c85db09d6143405f40cf814611ec29f867b0e56033c092844a819f14fc33d872b124e1b5a051c72b0cf6028c31b86d7019e18c414b829900d61f52051c67b0e56028c315848c814719ec23b825b084a19ec395863b0592028c36986ce80b7016c4f241fd8e5607f2067c1ff000e033a0ffc67b0c6e18ac32b86df0b11033e33d872b03fe033a165c65f08a607bc15442c98cf60174395853f0a6e18cc13142c5914a1a7444441258ba204920ffc6310c4207fa110ceb51c2238bc7478e9f0afa3562104c5850bdd039607282208037006c3a341618886058204fc09f04123b7c23a8cec8383011c07f81c102590096012801904e90b060f887328573152417d845285170a2c5d842ab9cfe3c8c3338f0c853f3a043328f0e85171064100427d8a221c4c3004279876a418213bc5b70985086e25e872d043509ce315880084db001476d426b867a09741a041fd844e099c101831703fa0d041368fc304d501566bd8d851afa31b46c3848700a909b6241800704ce080c4b7426b8b6a1fba134c35b07050996133832c84c71ac43824261800e264212dc00703ff1cac27186e912dd062e003846082d714240ff407d80fa05ac0c540d981aa03646e24253800e259a120c0811da908fe003896e845717842d04187872a061a028c6e1216e1b22009c051002508a6003898a844f1b6439b4213911a0abc44e4209890e11b46754207802a113a102c0b90a4d07f63408f2c83f33614653814d1b8907a6867863881f33ad47478d9f01f238420f2c96d12e21a444b441e185160b9a0e5c6b71c96394435d8e20837f158c21185910a1a182a0d9c43b022a19520d4c1b31c0a06cc3db8d7882df05bc20640fb86b6009c0ce80fb021506661fd80e381c6116209ec2670d0604f4196808f078e0ee401341958ebe0322085c359021506360628312830f1fa41a283d90f86098431e418385a63a2209ec015004605142b2813d080505fe32a865700a206720bbc433088a0d6a0b7d09d081504de371835706b21b042bd8137025902f605e854c82d72bc43b782d51b21058e1eb81470711055e0a381f302ad058622f82ee82bf166409b8127087a1c2a040c08115021484518415d8582009a0a8c5df02a21c920adc04d04e90556288849e82171594085413d84ca0fac35583d2818b030c06286b2826f1e7c19340a5826e02946dd413783c207946f0405f80be0cb2041c57b0d8215e4041812c82671c841e0401b8aba006a097c5590fb504ae08b82d682530b8c0fc41258bea1902091c3f304d9047e3f481e880bf011c02f411b8ab2167425440cb8e32032a08cc0d90f35045636f82ab0e15044639181668207166410240eb8ab2115c06fc447086a0c0a019c8b30065033e32b86d90e0902ce2ac87430d8202ca065c7c505fe15642cb80b388ae04b2057c21d0a9d02b61ec841a813b03ac175406382be0bec24f405f810e1f3c05c82ca80bb1cac031405b938212944e9404f8dca094c05a403b91561294452403993da282425289f68063066431a401f8cfe13c2003c007069a00ec1c7828507060e1c0a3875103961d6a009c04b0659001e00383a503b600e4009834f0f72007a009c0070a8a001c1d287f300721ed402d803b0bee0e4c2d5801302360d3400c82790b4a032c02e8fc3009e1be414584b5000a00c400280ad0fb901761d686f90dd500e600383a500ba3dac311825b04d2040c01c85a90b29017602d805f0072047c3de40398de20d3402f8039000e17dc134812f1f861be43d34039800e0e9401c859b0ab2046400d805c80bf1084003405b82ba001e384805f000e1bc4134825b069e1bdc0ce838f1f3e040c38487b5007200ec02d87a701be193c21384070baa0c7c0b784dd02be1c1433e838d140202742ca85a701563b6a04ec2fd046222d425881330156394202dc38f0f6a056a024c68b1171001e0c682e100b60e3c00380490e121bc40b5834d071e0d9c13480390cfa00ec24d87a303fa)))) (q (q (ReplayFast.packedGroup 6 0x9c21684310e32150c36e80df00660d342ac81cf072e16341bb837f054e0b7427b400f80260d5c1ac801b004e10b438c854308621b7406f834d0ab2165c2fd85d90b12020c1bb85f9001e02240ed855108e6019401c401b80660d541a685590036165c3ae853d0422032a00dc0370ab2004c1ab8359004e16341b9837d06fe01a41aa801b085a153438c807100b20a9c03980b902420b9c37f85450bda02ac3c0816700723b242358ed480b300dc2ac801306ae0d64013858d06e601a400d842d0a9a1c64038833900e60162038c35706aa1a0c132406986ae0d5408e867f06b200dc00d8259067610b4034401b8ab2177c00d406984860b9a01bc35706aa166c1a6803704ce017e1a6898a806f0cb4341898a80270d5c1aa834d0dc20ac401b809d002500ce1aa83570066017c01bc5590d0a023c01b804d0659019609c83f50512196a02fc03306aa0d5c009859b069a1b84158898a802700642ac86c10e061784009811b0eaa08e402f403386b20d3436e809108f200cc2cb87c50c1a176438c81371ee6037c139837700b311cc10f4039815601a2019c35700b201c438187190462057c34186dd012211e4176803306ee05ec115836f06e219fc04684b306b2009c2f680ab0d5a059c10f838d079900ce0488fa300b201c433f83570e3208c40af86dd08f2023425986830ab200e401986af00ca0d5c1ac87bf004d00ce1ab86e10dba083c10586ad095600ca01cc0710d060d5c02c871903e61494048823102be19fc36e8479011a00e2038c0590dba024423c83550b9208c42b384d10e2a048418680e280b31b74048847906aa0e5403885c90e3208bc090819900b101c61ca80ad06ae0d640488355069a1b742ac87030e32025c0cb81a71eea01c40ab808b1165025e19b83570e061c64111815f0dba024410e8395015a0d6401383550dc2156420584ab06f60f5401e86b50b1a06fc2ba812903a502462ac80910b2e18b42c4409186b61c0437f835706aa0d3436e87190122155c04b8161045e048407140978dba1c0437f80910a0a155c396817107da0d5c38c809f06aa06c40af8223012e0bbc34b80a1071227fc1738085076e02ac07c40a186fe10e204bc09f0e021bfc36e80910aae02bc1ab815f0a0a1cb47bb835906aa1b842ac81c70b9a0b9c3d689ff018e0e241958179012e161419a808a812f156438b84bf02561622048c719013e1bfc1aa82310122025c0e380a10186051c0f8812103c20e2204bc7010e3208c404f86ff06aa1564177809702ae0214050c23501de02e409240918e020d5c38c82310dfe0d5436e85590121027e38086ff06b20d5c1aa86dd0ab210140138719013e08c4048c32d0122137c0de8096813f10141b987010dfe0d5436e85590e3208c404f80a105de164404b829703e6021417380a7046902861ab84050e021c64118815f06b21b74050843101be15d41bb40a18dc2108a04fc357080a1c0438c823102be0a6c1b98359069a15641f985230b22086c0508958813b166c4c5409789120f4c30a409386b20d540a783d3035d01f62ac859b0b1607f203ac543013a01ca038c14706fa0dcc0b740658156090202dc09f12b100e6289821e806b0ff4028402f84ba148a015c07500e1005600a8007026215d42bb8007016604c200ac0210046044c01a8f87040e0054017814901fe051407a83990fde373c703817302ea04fc70d8cb31eda035413f8e5d0e9e00ac3c28d43090e0b0c72d401586b20054010803907321a3c147806a806b169c3f7402f87321fbc1ac8145070a095401080230226052407f856501ea168c2d385f10b5205cc0ba8f8700d6131434087f1005e321c6508c95027e1dd4832803518c60b0c27284d909e60b640ee83fd10f60ef40498711027900be26280ff028a03d4017805b019a01943a4874b1ffe419409f8dbf1b7600d4697405b84aa01ac1ac8145070a00843f8868101fe03d416184e509e60b641fe82cd10f60ef402d813d0e2208f4052807c8127337c6728323192a16e4536407d805e095c3c8828d1ffe1d2c09d80d900c9016e7468e09199204646eb403982ee194c0ce40038e3e1d8c0db867b03860ab43678003105e197c04986e1028a054c1e44003823e1c7c3b181b7055a114c073867b09a6025c10b85b30ec606dc156871f0cf6134c08f845301ce025c10b80a9084a03b43678689007e3f0c00386f30326071400180df0e3203ac3c58359089a15ac2f3810b030a258401c807d11720f0c455403992760f0c4954003838a00fc3b181b7055a19ec054871f08a610940c984d3023e039c04b821701e203b436781871f8610747c384d5030216342aa87130362073446482210006016c06d803919b211d474d8eb107de389a001ce8b1d663a746aa80031c1907163b181b7055a19ec054871f08a610940c9811f01ce025c07880070de6050c0a280df03020c3c0e641938c06064c24a40978de61ce443d825f0f92194c0bf8355012d060638f86f30bca1f520a9c27d0745049609082e681531fa40db82510ec60ab4136403f845a00fc05480070cba1c0c0c0896e807f103c149823b07b202a41f383e1045a001c37984b10da21c6c3f585590b3201347b386190b121c6430387130796117c11885c5097605141f89061007e01bc130812500ea07140a9423b845a1bcc12286df0dc2) (q (ReplayFast.packedGroup 6 0x1d43838229040a001c4a78fa907a1007e3c4801e80131e24004801f887608a2004c789000e08a4220805d00ea00f418583ed0e0e081400482c3003e231c01a820d15f101d621d861680bb017421d848b0a8a08a202ec52b04c208a402e806903f500fe48286f70de600fa01cc07900ea00e202dc45500b50236236805a811711a402d408988de016a043c48700b5021623a805a810716dc260407f8b6e06aa01cc1eb007101f60ee803880f7174c01c40798ac200e202bc6f500710036379800c80a3177c02b404b81c20142012c007004900fe4a3803f0c3208a201fc03f133626640028c0500960e544a74067806a2c3a01bc067006e352c1678d4e806f00dc0c1406b81da028a001c47f000608a2033ce571a8a0b4472c40658a36016a004c05d01e21524004823280b3068c01c401f80ce007a01fc99b00d62662008c39500221dec02c861904c20d1401f8065000a0802008c33700221de40038395068a18641988111000a0e342de8e9080b318641ca8345066204441c6800500b21a04365814504d50166040805880eb180c01c40718ab600e2006c0bb0dee0032033c067036501be2ef84da80a7014c01c40658d123ef41c64039807211fc003818b12e625e401c8fc30736186438e8975000a1a2c76d806500d101b621a844706b501ae346846080d319cc02d4065863600e2031c51d00b5017e08a86470c92111c12d405b80b61e2405f405b800e254202cc54d1dad012e18e8236807b000c004403b80760aaa00fc01f044900ee14f86630cc239d200fc04b007600f4341821507b61b54209833b04ce0afc175801f02aa018a00fc509003e0b0a025c6e10e6d00f6159868306aa1bdc0bf86470daa0cec13382eb00960bcc0ae403b8d061c7c02d87370dc2191c02c805f0076082c1f283e305f609b4073829080771204341803b0e3e0acc02e8215021a0ae417d826d007a003c1d785e505d609c4200405f8e3e01e4367405b8902175438f80ce80b31c7c35286cd06f100362df800c80af1a0434f4055947e247c15789c080a302ec7e0800c80931bac37f88ca807b19f4069403b8e3e1a9c19786ce8073001c4bd403785a20b5472b403592c2231c03f8904800701740014033800e0692018c4df0a6500961d38149006200cc01b833f0b82010c01a86a10d46009201bc75903de0722012c043050a009413a835b0c9a058c13480c91f821af4372403580f60a1c13a403380620d143cb4031868a00c4153833306ba0e040a4803305020aa419f87f30e5a00d41e886cf093e056c1dd80f102d6015c3c587a0806b00c40358345054e0ccc056835d06f60e04019828105520cfc3968553031a1acc13e850b05e61e2c28986d70eb2101c33e81bb098e283a019c35d0e6a1cb4199833f068a07c412482a703e20a0419982a90cf617fc2a4849680630d14396803300da00c415081ad09221b5c24f86fb0f5e09f41c0828106f603942c840318fe600cc130806f029206d4147806d067e0d143968735006a1b5c3ac849f0df61ebc0128275018a09f40108247062a01bc036818f067e0d143968099078a06541d481af0582189401840358a6a0a2c300835c80670524019876b0e6900ce0a48543067e00cc3f983450e5a0b2c49880c10ced00ce00881e8805f3dcc03980e103a1006e0c8807301c20752009c1df03f1003e003801313161a0c1138267001e051406f865c801f1a0c00782270ff21a6c01782670036192400982cd11aa165c019826f0c260fc422380df00ea042c1ca803506ea09e40fb87f1010e104c07781a30a9a02041c8803703be042201bc0551b8a329c723814d007500d600d800f0d06089c3fc86490d3600bc13388d500660fc41ca80df0216111c03a86130b2e191c00980510e720a8c042816905860a740158081171500ce00782270ff21a6c46a85970d06099c00d801311921972017c1430b3a235200dc69b0d061b143418267001e089c3fc86470c920c0c0a287ef070a006c2ef85e10ae6021c13c810a8037003c2ac82270f821fe4323868304ce0c0c3f78597028a0e1438c8075002621ec00d80350676197410187310aea0984040854d0e1e0ec476b80491175006e13382a880271c642cd80130df21ba2009c25d0736003c01784510ff205f42cd85590d82001c00981171f26079c7d180270dfe091c127824d04d20b94174845b060e07040a384f880270054096400f8dc2003c317805f005e003e019835906ae004c00d8027085a1c642a1800f066e0e54204837b054d003e009835706b2006c013842d0e3210c436e80df069a156401b833b001e15dc1cb845f0b1a0ddc04480a0801f0d341ac86dd0036037c01b800f00260d5c013842d0e32150c21883f300660d5437080390ba6075c307850f024602241048519007a0dbc23f805a807b05b40844039806615640498727006e0cec33f800f00260d5c1ac801b004e10b438c854308621b7406f86e10ab20b0c04a80b9017610dc01c85710e0a1c7c27f40398b1216343b3837308e615a201bc01306b21c6436e80df069a00dc096807d131500de007801306ae0d6438c83550ab2178401b8147033e0f4c1d9814f0aea122201bc01b01121784009835706b2009c36e800f0e3210b41f98355069a00dc0e081af00fa183c01e8731050604a438240378bc2004c1ab83590036) (ReplayFast.packedGroup 5 0x692004c003001e011400a861301361c643e2802b0462013c03980ed078e003418180df0d2e20bc38180810f0e38a2001c045002a1c643e2802b0462013c00380210046051407d8645003a194400484e700d601cc05c80bb00061ab40e589988007000c33540098266035c004801f0025007638c8045000e008400a802301f619141308613001e062c0858107028a026c3e2802b046215642bf87030096197409987f7079207b40ec83bf07c225844cd84cb05690056007802f022e00c404d8719002a18340228101009e001c3f78593005608c40a280530266197c3fb83c9003e0efc4a7801d034900c60178117002a011407f800f0d0205441b5849d0316008c003826105e6179c28684b904ee00e44cd402f8e320114003812d0a061c640228007025a003c2ac802f00660c12017c00f008a013c38c8007025a00f401d803f0c1a165c3ef843506061bec37c80571f6e00c4314802f0106196201fc00f009e001c2ac854d010216f401f85e917a5014e2a6808100cd013e38c8559008a166438d843b000e17140a2812e809717842ac85c303ea1642022c789045100e603d80388077178411f4035831602042a68e971e32129402a40338dc2017a002c7e7072a0e340028c04804f0e541308007005a00140138eda805b0e5434c814107b21ab418487ed071202e420482a702ca10e2012c3950049009e0348998803f007c044808d1955007e65280871c85000621d804501760a6c14a80b9088e07bc220843509a6232c00080270d5a045c1d5859b003d000622384d3016a001c000857501fa1632000c43b008a111c26980b7000201fc03d85870b3610ec02280bb053602e422088cb0d5a0a540f7801f84c200ec3e2808080030a5421d84470a86000402280b90ca202ec2f586450d5a192436c86df01d207bc2208007003e1c042ec85710dd200b200fc0070b0e01f438286e704c2062c37684a512c1000621d804503de000437d8787009500060008033003d000621d804501d2150c2f081e30066075421d8435088e15bc0008741049614ba019c7370876011405c8447052a0a6c163806d009d00b604081a9118d007e2238007003e111c35f843b008a02ec2f580e9016e150c0f78441031600b403f81b911ca23f425280631d9900b6099843b008a03a405b854303de1104038807b0dca15ec3ce81b900a6239447e858500c6366c6ee814b1c51002e6d38cff1bde00b407b814d021e02c43a78765001638f475482ed1e89007e13182190df21afa004c789045218643c4805d000e002403a898a8013001c00487890006266a004c00900ba00ca004c78900ba002400f82290882))) (q (ReplayFast.packedGroup 4 0xa004cf89000500163f38003800e25bc000c7890e320114001843b026600040128619005a0e340134003800204cc012860d008a000c30c800480070e541ec87230022102a000c045000e003c00080170032111c17f811b000601040268047024e0034005851500a20022006c0450002000c0268102801700ac11886c7088e00a400584c50bbe1a0403787e509da02f41308507017203cc15d86ad001a016c009842901161f1c64f8c5b19361d5c06840139c3a38ec69e827b03fd0036722803703fd002e2a680668007000402284470ab215fc381800300861972004c6c70101000e0228001088e156400b801902360bfc385802b0462184c30280070012003400140098d8e1532001ce35194e022c71e4001808a003c2ac804f0e3200543e28613000606c401e803b01ba1c2c2a6808100da000417684b302f6062406f87c1028a042c0d0818b0bd21ab40cd8059006a002c042864a8003011400a86130f8a013c001803d0102153438c85590e1600ec0998001001206240ef814501bd00262ac870b00360372000c0450e3200543e280030ab21c2c0368613009e00f4040854d026638a45c680df0dca051408581a10ca200040094003808a003c003804f0e3200543e28613046200ac04d800900a619ec0ac8003056e0c0a006c96100ca) (q (ReplayFast.packedGroup 2 0x1dc0828259001e0032003c0150b0604d2001c001003a1914001828f0cd90006009801500220004003801b003201a40f28016803b0004129401b800e25a200cc007000225b2001c0490005005e1098002802b1bbc00140138fe6000a002c005217d00462d28002801f0014030400d8cde0af4357400b8736) (ReplayFast.packedGroup 1 0x2c0048001050a000c09c854680070004142800700060a943cb8013028e1df4002837d082e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40068 : (runProg 6 (evenMask 217) (s40068,get4 s40068 0) p40068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h94 h99 h107 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u122 := (R u58 Z2965 58)
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s40068 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z754,(R (R Z5641 u50 50) u60 60),Z754,Z754⟩,⟨Z1649,(R Z6560 u28 28),Z1649,Z1649⟩,⟨(R u107 Z2438 107),(R Z7297 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z268,Z4707,Z268,Z268⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5850 u60 60),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1834,Z6747,Z1834,Z1834⟩,⟨(R u126 Z2815 126),Z7626,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5056 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),Z6056,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),(R Z6865 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3202 126),(R Z7817 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z594,(R (R Z5399 u26 26) u117 117),Z594,Z594⟩,⟨(R u91 Z1384 91),Z6320,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2188 u122 122),Z7074,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3947,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z797,(R (R Z5696 u50 50) u60 60),Z797,Z797⟩,⟨(R u65 Z1704 65),(R (R u58 Z6621 58) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2484,(R Z7442 u116 116),Z2484,Z2484⟩⟩,⟨⟨(R u7 Z304 7),(R Z4832 u50 50),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5869 u60 60) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1874,(R Z6783 u28 28),Z1874,Z1874⟩,⟨Z2857,(R Z7696 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z481,(R (R Z5271 u42 42) u50 50),Z481,Z481⟩,⟨Z1202,Z6120,Z1202,Z1202⟩,⟨Z2047,(R Z6891 u28 28),Z2047,Z2047⟩,⟨(R u126 Z3293 126),(R Z7846 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z631,Z5513,Z631,Z631⟩,⟨Z1433,(R Z6376 u99 99),Z1433,Z1433⟩,⟨(R u107 Z2274 107),(R Z7145 u99 99),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4274 u26 26) u42 42),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z840 65),(R Z5750 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,Z6676,Z1755,Z1755⟩,⟨Z2504,(R Z7471 u99 99),Z2504,Z2504⟩⟩,⟨⟨(R u71 Z329 71),Z4925,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1054,(R u58 Z5934 58),Z1054,Z1054⟩,⟨(R (R Z1922 u69 69) u117 117),Z6813,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7748 u28 28) u99 99),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5311,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1224,Z6192,Z1224,Z1224⟩,⟨Z2071,Z6941,Z2071,Z2071⟩,Z3325⟩,⟨⟨Z683,(R Z5540 u60 60),Z683,Z683⟩,⟨Z1557,Z6440,Z1557,Z1557⟩,⟨Z2323,Z7194,Z2323,Z2323⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4542,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,(R (R Z5785 u42 42) u117 117),Z899,Z899⟩,⟨Z1818,Z6720,Z1818,Z1818⟩,⟨Z2619,Z7541,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z361 71),Z4994,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1118,(R Z6004 u99 99),Z1118,Z1118⟩,⟨Z1965,(R Z6843 u28 28),Z1965,Z1965⟩,⟨(R u121 Z2962 121),(R Z7778 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z575,(R (R Z5371 u26 26) u60 60),Z575,Z575⟩,⟨Z1322,Z6260,Z1322,Z1322⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7016 u99 99),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3384⟩,⟨⟨(R u7 Z716 7),Z5580,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u91 Z1592 91),(R Z6496 u28 28),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u126 Z2393 126),(R Z7254 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z771,(R (R Z5648 u60 60) u117 117),Z771,Z771⟩,⟨(R Z1653 u94 94),Z6572,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u107 Z2446 107),(R Z7333 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨Z287,(R Z4749 u60 60),Z287,Z287⟩,⟨(R u91 Z961 91),(R (R Z5855 u50 50) u60 60),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1838,Z6756,Z1838,Z1838⟩,⟨Z2825,(R Z7636 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),Z5223,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),Z6072,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),Z6869,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3231,(R Z7823 u99 99),Z3231,Z3231⟩⟩,⟨⟨Z605,(R (R Z5405 u26 26) u50 50),Z605,Z605⟩,⟨(R (R u91 Z1392 91) u123 123),Z6328,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u123 123),Z7083,(R (R u107 (R Z2236 u99 99) 107) u123 123),(R (R u107 (R Z2236 u99 99) 107) u123 123)⟩,Z3447⟩⟩,⟨⟨⟨Z35,Z3974,Z35,Z35⟩,⟨Z803,Z5701,Z803,Z803⟩,⟨(R (R Z1737 u42 42) u50 50),(R Z6636 u99 99),(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩,⟨Z2488,(R Z7448 u28 28),Z2488,Z2488⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4866 u42 42) u60 60),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R u58 Z5874 58),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1888,Z6789,Z1888,Z1888⟩,⟨(R Z2872 u117 117),(R Z7713 u99 99),(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨Z485,(R Z5288 u117 117),Z485,Z485⟩,⟨(R Z1207 u20 20),Z6136,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2054,Z6903,Z2054,Z2054⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z647 u69 69),Z5520,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u84 Z1437 84),(R Z6396 u116 116),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u107 Z2278 107),(R Z7154 u99 99),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4405 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z849 65),(R (R Z5768 u42 42) u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1759,(R Z6696 u116 116),Z1759,Z1759⟩,⟨(R u121 Z2542 121),Z7480,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4966,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5960,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1928,(R Z6819 u28 28),Z1928,Z1928⟩,⟨Z2920,(R (R (R Z7752 u28 28) u99 99) u116 116),Z2920,Z2920⟩⟩,⟨⟨Z546,(R (R Z5342 u26 26) u42 42),Z546,Z546⟩,⟨Z1228,(R Z6208 u99 99),Z1228,Z1228⟩,⟨Z2075,(R Z6972 u28 28),Z2075,Z2075⟩,Z3351⟩,⟨⟨Z691,Z5559,Z691,Z691⟩,⟨Z1577,(R Z6456 u28 28),Z1577,Z1577⟩,⟨Z2342,Z7201,Z2342,Z2342⟩,Z3642⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4578 u42 42),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z904 84),(R Z5819 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1822,Z6731,Z1822,Z1822⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R Z7595 u28 28) u116 116),(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z365 71),Z5035,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1127 u94 94),Z6020,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1971,(R Z6847 u28 28),Z1971,Z1971⟩,⟨(R (R (R Z3118 u116 116) u122 122) u123 123),(R Z7798 u99 99),(R (R (R Z3118 u116 116) u122 122) u123 123),(R (R (R Z3118 u116 116) u122 122) u123 123)⟩⟩,⟨⟨Z579,(R (R Z5377 u26 26) u42 42),Z579,Z579⟩,⟨(R Z1338 u122 122),Z6276,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2128 121),(R Z7021 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390⟩,⟨⟨(R u7 Z723 7),Z5585,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u91 Z1598 91),(R u58 Z6509 58),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2404,Z7267,Z2404,Z2404⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z776,(R Z5657 u50 50),Z776,Z776⟩,⟨(R Z1658 u94 94),Z6588,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2463,(R (R Z7360 u28 28) u116 116),Z2463,Z2463⟩⟩,⟨⟨Z293,(R (R Z4797 u26 26) u60 60),Z293,Z293⟩,⟨(R u84 Z1001 84),(R Z5861 u50 50),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1862,(R Z6762 u116 116),Z1862,Z1862⟩,⟨Z2830,(R Z7651 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z469,(R Z5231 u117 117),Z469,Z469⟩,⟨(R u71 Z1172 71),Z6084,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z6875,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3247,(R Z7827 u99 99),Z3247,Z3247⟩⟩,⟨⟨Z615,(R (R Z5410 u26 26) u60 60),Z615,Z615⟩,⟨(R u91 Z1423 91),(R (R u58 Z6341 58) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R u107 (R Z2241 u99 99) 107) u123 123),Z7107,(R (R u107 (R Z2241 u99 99) 107) u123 123),(R (R u107 (R Z2241 u99 99) 107) u123 123)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4030,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z807,(R Z5705 u60 60),Z807,Z807⟩,⟨Z1743,(R Z6652 u99 99),Z1743,Z1743⟩,⟨Z2493,(R Z7452 u28 28),Z2493,Z2493⟩⟩,⟨⟨(R u7 Z316 7),(R Z4887 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1034,(R u58 Z5894 58),Z1034,Z1034⟩,⟨Z1897,Z6795,Z1897,Z1897⟩,⟨Z2876,(R (R Z7734 u28 28) u99 99),Z2876,Z2876⟩⟩,⟨⟨Z489,(R (R Z5301 u50 50) u60 60),Z489,Z489⟩,⟨(R u84 Z1213 84),Z6152,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2059,(R Z6910 u99 99),Z2059,Z2059⟩,Z3315⟩,⟨⟨Z652,Z5527,Z652,Z652⟩,⟨Z1447,(R u58 (R Z6409 u28 28) 58),Z1447,Z1447⟩,⟨Z2282,(R Z7161 u116 116),Z2282,Z2282⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4430 u42 42),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5777 u42 42) u50 50) u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,Z6708,Z1763,Z1763⟩,⟨Z2592,(R Z7488 u116 116),Z2592,Z2592⟩⟩,⟨⟨(R u7 Z337 7),(R Z4975 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,Z5972,Z1079,Z1079⟩,⟨Z1953,Z6831,Z1953,Z1953⟩,⟨(R Z2927 u116 116),(R Z7758 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z551,(R (R Z5353 u26 26) u42 42),Z551,Z551⟩,⟨(R u121 Z1270 121),(R Z6228 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2079,(R Z6993 u28 28),Z2079,Z2079⟩,Z3357⟩,⟨⟨(R Z702 u94 94),Z5563,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1581,Z6472,Z1581,Z1581⟩,⟨(R u126 Z2377 126),(R Z7220 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3649⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4646,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z909,(R (R Z5826 u50 50) u60 60),Z909,Z909⟩,⟨Z1826,(R Z6738 u28 28),Z1826,Z1826⟩,⟨(R (R Z2665 u99 99) u123 123),(R Z7610 u116 116),(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩⟩,⟨⟨(R u71 Z369 71),(R Z5047 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),(R u58 Z6029 58),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,(R Z6856 u99 99),Z1977,Z1977⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7802 u99 99),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z584,(R (R Z5381 u26 26) u42 42),Z584,Z584⟩,⟨(R u91 Z1369 91),Z6292,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2173,(R Z7046 u99 99),Z2173,Z2173⟩,Z3417⟩,⟨⟨(R u71 Z739 71),Z5625,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6524,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2426 u43 43),(R Z7274 u99 99),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z782,Z5682,Z782,Z782⟩,⟨(R u1 Z1672 1),(R Z6604 u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2479 u64 64),(R (R Z7381 u99 99) u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4822 u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1008 84),(R Z5865 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z6777 u116 116),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2848,(R Z7687 u116 116),Z2848,Z2848⟩⟩,⟨⟨Z476,(R Z5245 u60 60),Z476,Z476⟩,⟨Z1182,Z6104,Z1182,Z1182⟩,⟨Z2036,(R Z6879 u116 116),Z2036,Z2036⟩,⟨(R Z3260 u123 123),(R Z7835 u116 116),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z623,(R (R Z5415 u26 26) u60 60),Z623,Z623⟩,⟨(R u91 (R u84 Z1428 84) 91),Z6356,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u107 Z2270 107),(R (R Z7130 u28 28) u99 99),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4094,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z811,(R Z5736 u60 60),Z811,Z811⟩,⟨Z1750,Z6664,Z1750,Z1750⟩,⟨Z2499,(R Z7466 u116 116),Z2499,Z2499⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4899 u60 60) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1046,(R u58 Z5910 58),Z1046,Z1046⟩,⟨(R Z1918 u117 117),(R Z6804 u116 116),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2885,(R Z7742 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z493,(R Z5307 u117 117),Z493,Z493⟩,⟨(R u84 Z1220 84),Z6176,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2067,Z6927,Z2067,Z2067⟩,Z3320⟩,⟨⟨Z663,Z5534,Z663,Z663⟩,⟨(R Z1496 u94 94),(R Z6424 u99 99),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2310,(R Z7172 u116 116),Z2310,Z2310⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4462 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z891 84),(R (R Z5781 u42 42) u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1787 u43 43),Z6715,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7515 u99 99),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4985 u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1105,Z5988,Z1105,Z1105⟩,⟨Z1957,(R Z6839 u28 28),Z1957,Z1957⟩,⟨(R u121 Z2958 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z564,(R (R Z5361 u26 26) u60 60),Z564,Z564⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6244,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6999 u28 28) u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3376⟩,⟨⟨(R u7 Z707 7),(R (R Z5573 u50 50) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1586 91),Z6484,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u126 Z2386 126),(R Z7249 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4686 u50 50) u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z940 u20 20),(R Z5832 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1830,Z6743,Z1830,Z1830⟩,⟨(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R Z7616 u99 99) u116 116),(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R (R Z2744 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5052 u60 60) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),(R u58 Z6041 58),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),(R Z6861 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3195 126),(R Z7810 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z589,(R Z5394 u26 26),Z589,Z589⟩,⟨(R u91 Z1375 91),Z6308,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2183 u122 122),Z7063,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3427⟩,⟨⟨(R u71 Z746 71),Z5631,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1638,(R (R Z6544 u28 28) u99 99),Z1638,Z1638⟩,⟨(R u107 Z2432 107),(R Z7285 u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,(R Z5643 u117 117),Z758,Z758⟩,⟨Z1650,(R (R Z6564 u28 28) u116 116),Z1650,Z1650⟩,⟨(R u107 Z2439 107),(R Z7300 u99 99),(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨Z269,(R Z4722 u60 60),Z269,Z269⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5852 u60 60),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1835,Z6749,Z1835,Z1835⟩,⟨(R u126 Z2816 126),(R Z7628 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5198 u26 26) u42 42),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),Z6060,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),(R Z6866 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3207 126),(R Z7819 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z597,(R Z5400 u26 26),Z597,Z597⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R u58 Z6321 58) u99 99),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u107 Z2219 107),(R Z7075 u99 99),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3955,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z798,(R Z5698 u117 117),Z798,Z798⟩,⟨(R Z1706 u99 99),(R Z6624 u116 116),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2485,Z7443,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z305 7),(R Z4836 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5870 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1876,Z6785,Z1876,Z1876⟩,⟨Z2858,(R Z7698 u99 99),Z2858,Z2858⟩⟩,⟨⟨Z482,(R (R Z5275 u42 42) u60 60),Z482,Z482⟩,⟨(R Z1203 u20 20),Z6124,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2048,(R Z6894 u99 99),Z2048,Z2048⟩,⟨(R u126 Z3294 126),(R Z7848 u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z632,Z5514,Z632,Z632⟩,⟨(R u84 Z1434 84),Z6380,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u107 Z2275 107),(R Z7150 u116 116),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4306 u26 26) u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z843 65),(R Z5752 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,Z6680,Z1756,Z1756⟩,⟨Z2506,(R (R Z7472 u99 99) u116 116),Z2506,Z2506⟩⟩,⟨⟨(R u71 Z330 71),Z4932,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1070 u69 69),(R u58 Z5942 58),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6814,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2907,(R (R Z7749 u28 28) u99 99),Z2907,Z2907⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z5312 u60 60),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R u84 Z1225 84),(R Z6196 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2072,(R Z6949 u28 28),Z2072,Z2072⟩,Z3326⟩,⟨⟨Z685,Z5541,Z685,Z685⟩,⟨Z1568,(R Z6444 u116 116),Z1568,Z1568⟩,⟨Z2325,(R Z7195 u99 99),Z2325,Z2325⟩,Z3620⟩⟩,⟨⟨⟨Z141,(R Z4546 u60 60),Z141,Z141⟩,⟨(R u84 Z901 84),(R (R Z5786 u42 42) u60 60),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1819,(R Z6721 u28 28),Z1819,Z1819⟩,⟨Z2620,(R Z7547 u99 99),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z362 71),Z5007,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1121,Z6008,Z1121,Z1121⟩,⟨Z1966,(R Z6844 u28 28),Z1966,Z1966⟩,⟨(R u121 Z2963 121),(R (R Z7780 u99 99) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z576,(R (R Z5374 u26 26) u42 42),Z576,Z576⟩,⟨Z1328,Z6264,Z1328,Z1328⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7017 u99 99),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3385⟩,⟨⟨(R u7 Z719 7),(R Z5581 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1594,Z6500,Z1594,Z1594⟩,⟨(R u126 Z2394 126),(R (R Z7255 u28 28) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z773,(R Z5649 u117 117),Z773,Z773⟩,⟨(R Z1654 u94 94),(R Z6576 u99 99),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2451,(R (R Z7355 u28 28) u99 99),Z2451,Z2451⟩⟩,⟨⟨Z289,Z4770,Z289,Z289⟩,⟨(R u84 Z997 84),(R (R (R Z5858 u50 50) u60 60) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1855,(R Z6757 u99 99),Z1855,Z1855⟩,⟨Z2826,(R Z7646 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z436,Z5224,Z436,Z436⟩,⟨(R u71 Z1167 71),(R Z6076 u99 99),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),Z6870,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z7824 u99 99),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z606,(R (R (R Z5406 u26 26) u50 50) u60 60),Z606,Z606⟩,⟨(R (R u91 Z1393 91) u123 123),(R u58 Z6329 58),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R u107 Z2238 107) u123 123),Z7084,(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4006,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z804,(R Z5702 u117 117),Z804,Z804⟩,⟨Z1739,(R Z6640 u99 99),Z1739,Z1739⟩,⟨Z2489,(R Z7449 u28 28),Z2489,Z2489⟩⟩,⟨⟨(R u7 Z311 7),(R Z4881 u60 60),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1023,(R u58 Z5878 58),Z1023,Z1023⟩,⟨Z1893,(R Z6791 u116 116),Z1893,Z1893⟩,⟨(R Z2873 u117 117),(R Z7714 u99 99),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨Z486,(R Z5290 u60 60),Z486,Z486⟩,⟨(R Z1208 u20 20),Z6140,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2055,Z6905,Z2055,Z2055⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z649 u69 69),Z5524,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u84 Z1438 84),Z6400,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2279,(R Z7155 u99 99),Z2279,Z2279⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4407 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z851 65),(R (R Z5772 u42 42) u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1760,(R u58 Z6697 58),Z1760,Z1760⟩,⟨(R u121 Z2547 121),(R Z7481 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z334,Z4967,Z334,Z334⟩,⟨(R (R Z1075 u69 69) u117 117),Z5964,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1931,(R Z6822 u99 99),Z1931,Z1931⟩,⟨Z2924,(R (R Z7753 u28 28) u99 99),Z2924,Z2924⟩⟩,⟨⟨Z547,(R (R Z5346 u26 26) u50 50),Z547,Z547⟩,⟨Z1232,Z6212,Z1232,Z1232⟩,⟨Z2076,(R Z6975 u99 99),Z2076,Z2076⟩,Z3352⟩,⟨⟨Z693,(R Z5560 u50 50),Z693,Z693⟩,⟨(R Z1578 u27 27),Z6460,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2344,Z7203,Z2344,Z2344⟩,Z3644⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4582 u42 42) u60 60),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z905 84),Z5820,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1823,Z6732,Z1823,Z1823⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7596 u28 28),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5036 u50 50),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1128 u94 94),(R (R u58 Z6021 58) u116 116),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1974,(R Z6849 u99 99),Z1974,Z1974⟩,⟨(R (R (R Z3119 u116 116) u122 122) u123 123),(R Z7799 u99 99),(R (R (R Z3119 u116 116) u122 122) u123 123),(R (R (R Z3119 u116 116) u122 122) u123 123)⟩⟩,⟨⟨Z580,(R (R (R Z5378 u26 26) u42 42) u117 117),Z580,Z580⟩,⟨(R (R Z1339 u94 94) u122 122),Z6280,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2164,(R Z7036 u116 116),Z2164,Z2164⟩,Z3412⟩,⟨⟨(R u7 Z725 7),Z5601,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1603,Z6512,Z1603,Z1603⟩,⟨Z2415,Z7269,Z2415,Z2415⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z777,(R Z5661 u60 60),Z777,Z777⟩,⟨Z1659,Z6592,Z1659,Z1659⟩,⟨Z2472,(R Z7370 u99 99),Z2472,Z2472⟩⟩,⟨⟨(R Z294 u69 69),Z4815,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1002 84),(R (R Z5862 u50 50) u60 60),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1865 u99 99) u116 116),Z6764,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2833,(R Z7668 u99 99),Z2833,Z2833⟩⟩,⟨⟨Z470,Z5234,Z470,Z470⟩,⟨(R u71 Z1174 71),Z6092,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2024 u99 99),(R Z6876 u116 116),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3257,(R (R Z7828 u99 99) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z618,(R (R Z5412 u26 26) u117 117),Z618,Z618⟩,⟨(R u91 Z1424 91),(R Z6344 u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2242,(R Z7116 u116 116),Z2242,Z2242⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4038,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z808,Z5706,Z808,Z808⟩,⟨Z1744,(R u58 Z6653 58),Z1744,Z1744⟩,⟨Z2495,(R Z7461 u99 99),Z2495,Z2495⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4890 u50 50) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1038,(R u58 Z5898 58),Z1038,Z1038⟩,⟨Z1898,(R Z6796 u28 28),Z1898,Z1898⟩,⟨(R Z2877 u117 117),(R Z7735 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z490,(R Z5303 u117 117),Z490,Z490⟩,⟨(R u84 Z1215 84),Z6160,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2061,(R Z6915 u116 116),Z2061,Z2061⟩,Z3317⟩,⟨⟨Z653,(R Z5528 u117 117),Z653,Z653⟩,⟨Z1461,(R Z6412 u28 28),Z1461,Z1461⟩,⟨Z2287,(R Z7165 u116 116),Z2287,Z2287⟩,Z3550⟩⟩,⟨⟨⟨Z88,Z4437,Z88,Z88⟩,⟨Z859,(R (R Z5778 u42 42) u50 50),Z859,Z859⟩,⟨Z1764,(R Z6712 u116 116),Z1764,Z1764⟩,⟨Z2596,(R Z7502 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z338 7),Z4978,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,Z5976,Z1082,Z1082⟩,⟨Z1954,(R Z6832 u99 99),Z1954,Z1954⟩,⟨Z2928,(R Z7759 u28 28),Z2928,Z2928⟩⟩,⟨⟨Z555,(R Z5356 u26 26),Z555,Z555⟩,⟨(R u121 Z1271 121),Z6232,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2080,(R (R Z6994 u28 28) u99 99),Z2080,Z2080⟩,Z3372⟩,⟨⟨(R Z703 u94 94),(R Z5564 u60 60),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1582,(R u58 Z6473 58),Z1582,Z1582⟩,⟨(R u126 Z2380 126),(R Z7225 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3651⟩⟩,⟨⟨⟨Z189,Z4654,Z189,Z189⟩,⟨Z910,(R Z5828 u117 117),Z910,Z910⟩,⟨Z1827,Z6740,Z1827,Z1827⟩,⟨Z2672,(R Z7612 u99 99),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z370 71),Z5048,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),Z6032,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),Z6858,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7806 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z585,(R (R Z5391 u26 26) u50 50),Z585,Z585⟩,⟨(R u91 Z1370 91),Z6296,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2175,Z7048,Z2175,Z2175⟩,Z3422⟩,⟨⟨(R u71 Z740 71),Z5627,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6528 u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2427 u43 43),(R Z7275 u99 99),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z783,(R Z5685 u60 60),Z783,Z783⟩,⟨(R u65 Z1692 65),Z6612,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7401 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R Z298 u69 69),Z4823,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1010 84),(R Z5866 u60 60),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1870 u116 116),Z6779,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2849,(R (R Z7690 u28 28) u99 99),Z2849,Z2849⟩⟩,⟨⟨Z478,Z5260,Z478,Z478⟩,⟨Z1196,Z6108,Z1196,Z1196⟩,⟨Z2041,Z6880,Z2041,Z2041⟩,⟨(R Z3263 u123 123),(R Z7838 u116 116),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z625,(R (R Z5417 u26 26) u60 60),Z625,Z625⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6360,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u107 Z2271 107),(R Z7132 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4102,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z814 1),(R (R Z5741 u50 50) u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,(R Z6668 u116 116),Z1752,Z1752⟩,⟨Z2500,Z7467,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z322 71),(R Z4901 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1047,(R u58 Z5918 58),Z1047,Z1047⟩,⟨(R Z1919 u69 69),(R Z6808 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2888,(R Z7743 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z5308 u60 60) u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u84 Z1221 84),Z6180,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2068,(R Z6936 u28 28),Z2068,Z2068⟩,Z3321⟩,⟨⟨Z679,Z5535,Z679,Z679⟩,⟨(R Z1497 u94 94),Z6428,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),(R Z7178 u28 28),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4467,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z892 84),(R Z5782 u42 42),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1788,Z6716,Z1788,Z1788⟩,⟨(R Z2611 u122 122),(R Z7526 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4987 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1108,(R Z5992 u28 28),Z1108,Z1108⟩,⟨Z1961,(R Z6840 u28 28),Z1961,Z1961⟩,⟨(R u121 Z2959 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z5363 u26 26) u42 42),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u121 Z1279 121),Z6248,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),(R Z7009 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3378⟩,⟨⟨(R u7 Z710 7),(R (R Z5575 u50 50) u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1588,(R Z6488 u116 116),Z1588,Z1588⟩,⟨(R u126 Z2388 126),(R (R Z7250 u28 28) u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4695 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5834 u117 117),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1831,Z6744,Z1831,Z1831⟩,⟨(R u126 Z2809 126),(R Z7621 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5053 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),Z6044,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),Z6862,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3197 126),Z7812,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z590,(R (R Z5395 u26 26) u60 60),Z590,Z590⟩,⟨(R u91 Z1378 91),(R u58 (R Z6309 u28 28) 58),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2185 u122 122),Z7068,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3428⟩,⟨⟨(R u71 Z748 71),(R Z5632 u50 50),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,(R Z6548 u28 28),Z1640,Z1640⟩,⟨(R u107 Z2433 107),(R Z7288 u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z762,Z5644,Z762,Z762⟩,⟨Z1651,(R u58 (R Z6565 u28 28) 58),Z1651,Z1651⟩,⟨(R u107 Z2440 107),Z7302,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z270,Z4725,Z270,Z270⟩,⟨(R u91 (R u84 Z952 84) 91),(R (R Z5853 u50 50) u117 117),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1836,Z6751,Z1836,Z1836⟩,⟨(R u126 Z2818 126),(R Z7632 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5206 u26 26) u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),(R Z6064 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),(R (R Z6867 u99 99) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z7821 u99 99) u116 116),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z599,(R (R Z5401 u26 26) u60 60),Z599,Z599⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z6324 u99 99),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u107 Z2222 107),Z7077,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3963,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z799,Z5699,Z799,Z799⟩,⟨Z1712,Z6628,Z1712,Z1712⟩,⟨Z2486,(R Z7445 u28 28),Z2486,Z2486⟩⟩,⟨⟨(R u7 Z306 7),(R Z4857 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5871 u60 60) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1879,(R Z6786 u99 99),Z1879,Z1879⟩,⟨Z2859,Z7707,Z2859,Z2859⟩⟩,⟨⟨Z483,(R Z5286 u50 50),Z483,Z483⟩,⟨(R Z1205 u20 20),Z6128,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2052,(R Z6899 u116 116),Z2052,Z2052⟩,⟨(R u126 Z3301 126),(R Z7849 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z635,(R Z5517 u117 117),Z635,Z635⟩,⟨(R u84 Z1435 84),Z6384,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2276 107),(R Z7152 u99 99),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4369,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z845 65),(R (R Z5762 u42 42) u50 50),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R Z6684 u116 116),Z1757,Z1757⟩,⟨(R u121 Z2535 121),(R Z7473 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4934,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R u58 Z5950 58),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1924,(R Z6816 u116 116),Z1924,Z1924⟩,⟨Z2912,(R (R Z7750 u28 28) u99 99),Z2912,Z2912⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R (R Z5336 u26 26) u117 117),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u84 Z1226 84),Z6200,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2073,(R Z6952 u99 99),Z2073,Z2073⟩,Z3328⟩,⟨⟨Z687,(R Z5543 u42 42),Z687,Z687⟩,⟨Z1569,Z6448,Z1569,Z1569⟩,⟨Z2334,Z7197,Z2334,Z2334⟩,Z3632⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4566 u42 42) u50 50),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z902 84),(R Z5787 u42 42),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1820,(R Z6724 u99 99),Z1820,Z1820⟩,⟨Z2623,(R Z7549 u99 99),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z363 71),(R Z5010 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1124 u94 94),Z6012,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1968,(R Z6845 u28 28),Z1968,Z1968⟩,⟨(R (R (R u121 Z2964 121) u122 122) u123 123),(R Z7789 u116 116),(R (R (R u121 Z2964 121) u122 122) u123 123),(R (R (R u121 Z2964 121) u122 122) u123 123)⟩⟩,⟨⟨Z577,(R (R Z5375 u26 26) u42 42),Z577,Z577⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6268 u99 99),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7018 u99 99),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3386⟩,⟨⟨(R u7 Z720 7),(R (R Z5582 u60 60) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1595,Z6504,Z1595,Z1595⟩,⟨Z2396,(R Z7256 u28 28),Z2396,Z2396⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z774,Z5651,Z774,Z774⟩,⟨(R Z1655 u94 94),Z6580,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2454,(R Z7356 u28 28),Z2454,Z2454⟩⟩,⟨⟨Z291,(R Z4782 u60 60),Z291,Z291⟩,⟨(R u84 Z998 84),(R (R Z5859 u50 50) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1857,Z6759,Z1857,Z1857⟩,⟨Z2827,(R Z7647 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z440,Z5227,Z440,Z440⟩,⟨(R u71 Z1169 71),Z6080,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R Z6872 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z7825 u99 99) u116 116),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z609,(R (R Z5407 u26 26) u50 50),Z609,Z609⟩,⟨(R u91 Z1421 91),Z6332,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u123 123),(R Z7100 u99 99),(R (R u107 (R Z2239 u99 99) 107) u123 123),(R (R u107 (R Z2239 u99 99) 107) u123 123)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4010 u42 42),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z805,(R (R Z5703 u60 60) u117 117),Z805,Z805⟩,⟨Z1740,(R Z6644 u99 99),Z1740,Z1740⟩,⟨Z2490,(R Z7450 u28 28),Z2490,Z2490⟩⟩,⟨⟨(R u7 Z314 7),Z4882,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1027,(R u58 Z5886 58),Z1027,Z1027⟩,⟨Z1894,Z6792,Z1894,Z1894⟩,⟨(R Z2874 u117 117),(R (R Z7716 u99 99) u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z487,Z5293,Z487,Z487⟩,⟨(R u84 Z1209 84),(R Z6144 u99 99),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2057,Z6906,Z2057,Z2057⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z650 u69 69),Z5525,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1439,Z6404,Z1439,Z1439⟩,⟨Z2280,(R (R Z7156 u99 99) u116 116),Z2280,Z2280⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4409,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5775 u42 42) u50 50) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1761,Z6700,Z1761,Z1761⟩,⟨(R u121 Z2548 121),Z7482,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4968,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,Z5968,Z1076,Z1076⟩,⟨Z1937,Z6824,Z1937,Z1937⟩,⟨(R Z2925 u116 116),(R Z7754 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z548,(R (R Z5348 u26 26) u117 117),Z548,Z548⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6216,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2077,Z6976,Z2077,Z2077⟩,Z3353⟩,⟨⟨(R Z699 u94 94),Z5561,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1579 u27 27),Z6464,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2346,Z7204,Z2346,Z2346⟩,Z3645⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4622,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z906 84),(R Z5821 u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1824,Z6733,Z1824,Z1824⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),(R Z7605 u99 99),(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5040 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,(R Z6024 u116 116),Z1129,Z1129⟩,⟨Z1975,Z6851,Z1975,Z1975⟩,⟨(R (R Z3120 u122 122) u123 123),(R Z7800 u99 99),(R (R Z3120 u122 122) u123 123),(R (R Z3120 u122 122) u123 123)⟩⟩,⟨⟨Z581,(R (R Z5379 u26 26) u42 42),Z581,Z581⟩,⟨(R (R Z1340 u94 94) u122 122),Z6284,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2166,Z7040,Z2166,Z2166⟩,Z3413⟩,⟨⟨(R u71 Z733 71),(R Z5606 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1606,Z6516,Z1606,Z1606⟩,⟨(R Z2423 u43 43),(R Z7270 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z779,(R (R Z5666 u42 42) u50 50),Z779,Z779⟩,⟨(R u1 Z1663 1),(R Z6596 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7378 u99 99),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R Z295 u69 69),Z4818,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1004 84),(R Z5863 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1866 u99 99),(R Z6769 u28 28),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2836,(R (R Z7671 u99 99) u116 116),Z2836,Z2836⟩⟩,⟨⟨Z472,(R Z5241 u50 50),Z472,Z472⟩,⟨(R u71 Z1175 71),(R Z6096 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,Z6877,Z2030,Z2030⟩,⟨(R Z3258 u123 123),(R (R Z7830 u99 99) u116 116),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z620,(R (R (R Z5413 u26 26) u60 60) u117 117),Z620,Z620⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6348,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2260,(R Z7121 u99 99),Z2260,Z2260⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4042 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z809,(R (R Z5711 u42 42) u50 50),Z809,Z809⟩,⟨Z1746,Z6656,Z1746,Z1746⟩,⟨Z2497,Z7463,Z2497,Z2497⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4892 u50 50) u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1041,(R u58 Z5902 58),Z1041,Z1041⟩,⟨Z1899,(R Z6799 u99 99),Z1899,Z1899⟩,⟨Z2878,(R (R Z7739 u28 28) u116 116),Z2878,Z2878⟩⟩,⟨⟨Z491,Z5304,Z491,Z491⟩,⟨Z1217,Z6168,Z1217,Z1217⟩,⟨Z2062,(R Z6922 u28 28),Z2062,Z2062⟩,Z3318⟩,⟨⟨Z654,Z5529,Z654,Z654⟩,⟨Z1487,Z6416,Z1487,Z1487⟩,⟨Z2294,(R Z7168 u116 116),Z2294,Z2294⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4450,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z864,(R (R Z5779 u42 42) u117 117),Z864,Z864⟩,⟨Z1768,Z6713,Z1768,Z1768⟩,⟨(R (R Z2607 u116 116) u122 122),Z7504,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),Z4979,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,Z5980,Z1088,Z1088⟩,⟨Z1955,Z6835,Z1955,Z1955⟩,⟨(R Z2929 u116 116),(R (R Z7761 u28 28) u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z557,(R (R Z5357 u26 26) u50 50),Z557,Z557⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6236,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2081,(R Z6995 u28 28),Z2081,Z2081⟩,Z3373⟩,⟨⟨(R Z704 u94 94),Z5565,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u91 Z1584 91),Z6476,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u126 Z2382 126),Z7227,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4662,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z915,Z5829,Z915,Z915⟩,⟨Z1828,(R Z6741 u99 99),Z1828,Z1828⟩,⟨Z2735,(R Z7613 u99 99),Z2735,Z2735⟩⟩,⟨⟨Z387,Z5050,Z387,Z387⟩,⟨(R u7 Z1139 7),Z6036,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),Z6859,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7808,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z587,(R Z5392 u26 26),Z587,Z587⟩,⟨(R u91 Z1372 91),Z6300,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2177,(R Z7051 u116 116),Z2177,Z2177⟩,Z3424⟩,⟨⟨(R u71 Z742 71),Z5629,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6532,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),(R (R Z7276 u99 99) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3895,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z787,(R Z5691 u60 60),Z787,Z787⟩,⟨(R u65 Z1694 65),Z6616,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2481,Z7436,Z2481,Z2481⟩⟩,⟨⟨(R u7 Z302 7),(R Z4824 u60 60),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1013 84),Z5867,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1871,Z6780,Z1871,Z1871⟩,⟨Z2850,(R Z7691 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z479,Z5261,Z479,Z479⟩,⟨Z1197,Z6112,Z1197,Z1197⟩,⟨Z2042,(R Z6881 u116 116),Z2042,Z2042⟩,⟨(R u126 Z3291 126),(R Z7842 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z628,Z5509,Z628,Z628⟩,⟨(R u84 Z1431 84),(R Z6364 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2272 107),(R Z7133 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4197,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z817 1),Z5744,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,Z6672,Z1753,Z1753⟩,⟨Z2501,(R Z7469 u99 99),Z2501,Z2501⟩⟩,⟨⟨(R u71 Z327 71),(R Z4903 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1049,(R (R u58 Z5926 58) u99 99),Z1049,Z1049⟩,⟨(R (R Z1920 u69 69) u117 117),Z6810,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2897,(R (R Z7746 u28 28) u116 116),Z2897,Z2897⟩⟩,⟨⟨(R Z515 u43 43),(R Z5309 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1222,Z6184,Z1222,Z1222⟩,⟨Z2069,Z6938,Z2069,Z2069⟩,Z3322⟩,⟨⟨Z680,Z5537,Z680,Z680⟩,⟨(R Z1498 u94 94),Z6432,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7189,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4474 u42 42),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z894 84),(R (R Z5783 u42 42) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1790 u43 43),Z6717,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z7529 u28 28) u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4989 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,Z5996,Z1114,Z1114⟩,⟨Z1962,(R (R Z6841 u28 28) u99 99),Z1962,Z1962⟩,⟨(R u121 Z2960 121),(R Z7769 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z573,(R (R Z5367 u26 26) u50 50),Z573,Z573⟩,⟨(R u121 Z1280 121),Z6252,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z7011,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3380⟩,⟨⟨(R u7 Z713 7),(R Z5577 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1589,(R u58 Z6489 58),Z1589,Z1589⟩,⟨(R u126 Z2390 126),(R Z7252 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3691⟩⟩,⟨⟨⟨Z247,Z4699,Z247,Z247⟩,⟨(R (R Z942 u20 20) u27 27),Z5836,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1832,Z6745,Z1832,Z1832⟩,⟨(R u126 Z2812 126),Z7622,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5054 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),Z6048,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),(R Z6863 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3198 126),(R Z7813 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z591,(R (R Z5397 u26 26) u50 50),Z591,Z591⟩,⟨(R u91 Z1379 91),(R Z6312 u28 28),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2186 u122 122),Z7069,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3430⟩,⟨⟨(R u71 Z749 71),(R Z5636 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1641,(R u58 (R Z6549 u28 28) 58),Z1641,Z1641⟩,⟨(R u107 Z2434 107),(R Z7290 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3832,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z770,(R Z5647 u117 117),Z770,Z770⟩,⟨Z1652,(R Z6568 u28 28),Z1652,Z1652⟩,⟨(R u107 Z2444 107),(R Z7310 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨Z271,(R Z4745 u50 50),Z271,Z271⟩,⟨(R u91 Z958 91),(R Z5854 u50 50),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1837,(R Z6754 u28 28),Z1837,Z1837⟩,⟨(R Z2821 u117 117),(R Z7633 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u65 Z430 65),Z5222,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),Z6068,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),(R Z6868 u99 99),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3211,(R Z7822 u99 99),Z3211,Z3211⟩⟩,⟨⟨Z603,(R (R (R Z5404 u26 26) u50 50) u117 117),Z603,Z603⟩,⟨(R (R u91 Z1391 91) u123 123),(R u58 Z6325 58),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u107 Z2228 107),(R Z7080 u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3446⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3967 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z800,(R Z5700 u60 60),Z800,Z800⟩,⟨(R Z1734 u42 42),(R Z6632 u99 99),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2487,(R (R Z7446 u28 28) u99 99),Z2487,Z2487⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4862 u42 42) u50 50),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5872 u60 60),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1885,Z6788,Z1885,Z1885⟩,⟨Z2860,(R Z7710 u116 116),Z2860,Z2860⟩⟩,⟨⟨Z484,Z5287,Z484,Z484⟩,⟨Z1206,(R Z6132 u28 28),Z1206,Z1206⟩,⟨Z2053,Z6902,Z2053,Z2053⟩,⟨(R u126 Z3302 126),(R Z7851 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z646 u69 69),Z5518,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1436,Z6392,Z1436,Z1436⟩,⟨(R u107 Z2277 107),(R Z7153 u99 99),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4390,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z847 65),(R (R Z5766 u42 42) u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z6688,Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z7474,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4950 u26 26) u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5956,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1925,Z6818,Z1925,Z1925⟩,⟨Z2914,(R (R Z7751 u28 28) u99 99),Z2914,Z2914⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R Z5338 u26 26) u60 60),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u84 Z1227 84),Z6204,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2074,(R Z6964 u99 99),Z2074,Z2074⟩,Z3337⟩,⟨⟨Z689,(R (R Z5549 u42 42) u60 60),Z689,Z689⟩,⟨(R Z1574 u27 27),Z6452,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2336,(R Z7200 u116 116),Z2336,Z2336⟩,Z3635⟩⟩,⟨⟨⟨Z163,(R Z4570 u42 42),Z163,Z163⟩,⟨(R u84 Z903 84),(R (R Z5788 u42 42) u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1821,Z6727,Z1821,Z1821⟩,⟨Z2632,(R (R Z7550 u99 99) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z364 71),Z5031,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1126 u94 94),Z6016,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1969,(R (R Z6846 u28 28) u116 116),Z1969,Z1969⟩,⟨Z3116,(R Z7797 u99 99),Z3116,Z3116⟩⟩,⟨⟨Z578,(R (R (R Z5376 u26 26) u42 42) u50 50),Z578,Z578⟩,⟨(R (R Z1337 u94 94) u122 122),Z6272,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u121 Z2126 121),(R (R Z7020 u99 99) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388⟩,⟨⟨(R u7 Z722 7),(R Z5583 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u91 Z1597 91),(R Z6508 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2401,(R Z7265 u99 99),Z2401,Z2401⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z775,(R Z5653 u42 42),Z775,Z775⟩,⟨(R Z1656 u94 94),Z6584,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2461,(R Z7359 u28 28),Z2461,Z2461⟩⟩,⟨⟨Z292,(R (R Z4789 u26 26) u42 42),Z292,Z292⟩,⟨(R u84 Z999 84),(R (R Z5860 u50 50) u60 60),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1859,Z6760,Z1859,Z1859⟩,⟨Z2828,(R (R Z7650 u28 28) u116 116),Z2828,Z2828⟩⟩,⟨⟨(R Z462 u42 42),Z5230,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u71 Z1171 71),(R u58 Z6081 58),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z6874,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3246,(R Z7826 u99 99),Z3246,Z3246⟩⟩,⟨⟨Z612,(R (R Z5408 u26 26) u117 117),Z612,Z612⟩,⟨(R u91 (R u84 Z1422 84) 91),Z6340,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u123 123),(R Z7105 u116 116),(R (R u107 (R Z2240 u99 99) 107) u123 123),(R (R u107 (R Z2240 u99 99) 107) u123 123)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4022,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z806,(R Z5704 u117 117),Z806,Z806⟩,⟨Z1741,(R (R Z6648 u99 99) u116 116),Z1741,Z1741⟩,⟨Z2491,(R (R Z7451 u28 28) u116 116),Z2491,Z2491⟩⟩,⟨⟨(R u7 Z315 7),(R Z4883 u50 50),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1032,(R u58 Z5890 58),Z1032,Z1032⟩,⟨Z1895,Z6794,Z1895,Z1895⟩,⟨(R Z2875 u117 117),(R Z7732 u116 116),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨Z488,(R (R Z5299 u50 50) u117 117),Z488,Z488⟩,⟨Z1212,Z6148,Z1212,Z1212⟩,⟨Z2058,(R Z6907 u28 28),Z2058,Z2058⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z651 u69 69),(R Z5526 u50 50),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u84 Z1440 84),Z6408,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2281,(R Z7157 u99 99),Z2281,Z2281⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4418,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z854 65),(R (R Z5776 u42 42) u50 50),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,(R Z6704 u116 116),Z1762,Z1762⟩,⟨(R Z2556 u117 117),Z7485,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z336 7),Z4971,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,(R u58 Z5969 58),Z1077,Z1077⟩,⟨Z1951,(R Z6827 u116 116),Z1951,Z1951⟩,⟨(R Z2926 u116 116),(R (R Z7757 u28 28) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z550,(R (R Z5350 u26 26) u60 60),Z550,Z550⟩,⟨(R u121 Z1268 121),Z6224,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2078,(R Z6985 u99 99),Z2078,Z2078⟩,Z3355⟩,⟨⟨(R Z701 u94 94),(R Z5562 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u91 Z1580 91),(R Z6468 u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2347,(R Z7205 u28 28),Z2347,Z2347⟩,Z3647⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4630,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z908,Z5822,Z908,Z908⟩,⟨Z1825,Z6735,Z1825,Z1825⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),Z7607,(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5045 u50 50) u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),Z6028,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1976,(R Z6854 u116 116),Z1976,Z1976⟩,⟨(R (R (R Z3121 u116 116) u122 122) u123 123),(R (R Z7801 u99 99) u116 116),(R (R (R Z3121 u116 116) u122 122) u123 123),(R (R (R Z3121 u116 116) u122 122) u123 123)⟩⟩,⟨⟨Z583,(R (R (R Z5380 u26 26) u42 42) u60 60),Z583,Z583⟩,⟨(R u91 Z1368 91),(R Z6288 u116 116),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2171,(R Z7043 u28 28),Z2171,Z2171⟩,Z3415⟩,⟨⟨(R u71 Z736 71),(R (R Z5611 u42 42) u50 50),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1614,Z6520,Z1614,Z1614⟩,⟨Z2425,(R Z7273 u99 99),Z2425,Z2425⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,(R (R Z5670 u42 42) u60 60),Z780,Z780⟩,⟨(R u1 Z1666 1),Z6600,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7379 u99 99),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R Z296 u69 69),Z4819,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1007 84),(R (R Z5864 u60 60) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z6772 u99 99),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2839,(R Z7680 u116 116),Z2839,Z2839⟩⟩,⟨⟨Z473,(R Z5243 u117 117),Z473,Z473⟩,⟨Z1177,Z6100,Z1177,Z1177⟩,⟨Z2035,Z6878,Z2035,Z2035⟩,⟨(R Z3259 u123 123),(R (R Z7832 u99 99) u116 116),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z621,(R (R Z5414 u26 26) u117 117),Z621,Z621⟩,⟨(R u91 Z1426 91),Z6352,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u107 Z2269 107),(R Z7126 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4069,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z810,(R (R Z5715 u42 42) u60 60),Z810,Z810⟩,⟨Z1749,Z6660,Z1749,Z1749⟩,⟨Z2498,Z7465,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z320 71),Z4895,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1044,(R u58 Z5906 58),Z1044,Z1044⟩,⟨Z1908,Z6802,Z1908,Z1908⟩,⟨Z2884,(R (R Z7741 u28 28) u99 99),Z2884,Z2884⟩⟩,⟨⟨Z492,Z5306,Z492,Z492⟩,⟨(R u84 Z1219 84),Z6172,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2064,(R Z6925 u99 99),Z2064,Z2064⟩,Z3319⟩,⟨⟨Z657,Z5531,Z657,Z657⟩,⟨(R Z1495 u94 94),Z6420,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2295,(R Z7170 u116 116),Z2295,Z2295⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4457,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z5780 u42 42),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1771,Z6714,Z1771,Z1771⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7505 u99 99),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z4983,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,Z5984,Z1103,Z1103⟩,⟨Z1956,(R Z6837 u116 116),Z1956,Z1956⟩,⟨(R Z2930 u116 116),(R Z7762 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z561,(R (R Z5359 u26 26) u117 117),Z561,Z561⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6240,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2082,(R Z6996 u28 28),Z2082,Z2082⟩,Z3375⟩,⟨⟨Z705,Z5571,Z705,Z705⟩,⟨(R u91 Z1585 91),Z6480,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u126 Z2384 126),(R Z7228 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4666 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z938 u20 20) u27 27),Z5831,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1829,Z6742,Z1829,Z1829⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z7614 u99 99),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5051 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),Z6040,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),Z6860,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7809,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z588,(R (R Z5393 u26 26) u117 117),Z588,Z588⟩,⟨(R u91 Z1373 91),Z6304,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2180,(R Z7058 u28 28),Z2180,Z2180⟩,Z3425⟩,⟨⟨(R u71 Z745 71),(R Z5630 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,(R Z6536 u28 28),Z1637,Z1637⟩,⟨Z2430,Z7284,Z2430,Z2430⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3931,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,(R (R Z5694 u50 50) u117 117),Z788,Z788⟩,⟨(R u65 Z1695 65),Z6620,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2482,Z7439,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z303 7),Z4830,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1017 84),(R Z5868 u60 60),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1873,Z6782,Z1873,Z1873⟩,⟨Z2856,(R (R Z7695 u28 28) u116 116),Z2856,Z2856⟩⟩,⟨⟨Z480,(R Z5266 u60 60),Z480,Z480⟩,⟨Z1198,Z6116,Z1198,Z1198⟩,⟨Z2044,(R Z6883 u116 116),Z2044,Z2044⟩,⟨(R u126 Z3292 126),(R Z7844 u116 116),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z629,Z5510,Z629,Z629⟩,⟨Z1432,Z6368,Z1432,Z1432⟩,⟨(R u107 Z2273 107),(R (R Z7135 u28 28) u116 116),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4214 u42 42),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z823 1),(R (R Z5748 u60 60) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,(R u58 Z6673 58),Z1754,Z1754⟩,⟨Z2503,(R Z7470 u99 99),Z2503,Z2503⟩⟩,⟨⟨(R u71 Z328 71),Z4923,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1051,(R u58 Z5930 58),Z1051,Z1051⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6811 u99 99),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7747 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z5310 u60 60),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1223,Z6188,Z1223,Z1223⟩,⟨Z2070,(R Z6939 u99 99),Z2070,Z2070⟩,Z3324⟩,⟨⟨Z682,(R Z5538 u117 117),Z682,Z682⟩,⟨Z1553,Z6436,Z1553,Z1553⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R Z7192 u28 28),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4506 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,(R (R (R Z5784 u42 42) u60 60) u117 117),Z897,Z897⟩,⟨(R Z1791 u43 43),Z6719,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2613,(R Z7539 u99 99),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z344 7),Z4990,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1115,Z6000,Z1115,Z1115⟩,⟨Z1963,(R Z6842 u28 28),Z1963,Z1963⟩,⟨(R u121 Z2961 121),(R Z7777 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z574,(R (R Z5369 u26 26) u117 117),Z574,Z574⟩,⟨Z1317,(R Z6256 u28 28),Z1317,Z1317⟩,⟨(R u121 Z2119 121),(R Z7014 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382⟩,⟨⟨(R u7 Z714 7),Z5578,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1591 91),Z6492,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 Z2391 126),(R Z7253 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3696⟩⟩,⟨⟨⟨Z267,(R Z4702 u60 60),Z267,Z267⟩,⟨(R Z943 u27 27),(R (R Z5848 u60 60) u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1833,(R Z6746 u116 116),Z1833,Z1833⟩,⟨(R u126 Z2813 126),(R Z7625 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z418 65),Z5055,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),Z6052,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),(R Z6864 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3201 126),(R Z7815 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z593,(R Z5398 u26 26),Z593,Z593⟩,⟨(R u91 Z1381 91),Z6316,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2187 u122 122),(R Z7072 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3434⟩,⟨⟨(R u71 Z751 71),(R (R Z5639 u50 50) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1642,(R Z6552 u28 28),Z1642,Z1642⟩,⟨Z2437,(R Z7292 u116 116),Z2437,Z2437⟩,Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40068 ok40068)
