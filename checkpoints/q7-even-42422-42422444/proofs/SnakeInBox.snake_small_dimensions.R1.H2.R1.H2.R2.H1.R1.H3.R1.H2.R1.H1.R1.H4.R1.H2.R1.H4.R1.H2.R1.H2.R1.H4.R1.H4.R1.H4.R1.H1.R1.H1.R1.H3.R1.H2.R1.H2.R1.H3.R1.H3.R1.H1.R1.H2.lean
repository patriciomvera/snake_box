import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s33635 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522845) (lf 1044936279357980704) (lf 90117)) (node (lf 12953329809) (lf 1117004865827602443) (lf 12953329809) (lf 12953329809)) (node (lf 12819292335) (lf 8486484157588052852788) (lf 12819292335) (lf 12819292335)) (node (lf 1843415) (lf 720652908340805640) (lf 1843415) (lf 1843415))) (node (node (lf 1663115) (lf 3178833) (lf 936856486981271620) (lf 1663115)) (node (lf 15637815461) (lf 8486276978811053899804) (lf 15637815461) (lf 15637815461)) (node (lf 1026932878448541828) (lf 918836586081779770) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214755541699262988326) (lf 936842186350477320) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 46732801122323) (lf 774704900767711243) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 8486529180390187106332) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 1117009263874179144) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 7674584201973245181964) (lf 16040911023) (lf 16040911023))) (node (node (lf 8043492070650799079562) (lf 981883683873701940) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288719541) (lf 1026915280557473836) (lf 106115288719541) (lf 106115288719541)) (node (lf 46734814781461) (lf 8412697199984778100822) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753864720572) (lf 7305649325995941199894) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1204359) (lf 3326247) (lf 891813892295540772) (lf 1204359)) (node (lf 12013854883) (lf 1035945571099918422) (lf 12013854883) (lf 12013854883)) (node (lf 141300197744817) (lf 1116991671688364084) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843409) (lf 936830091722391560) (lf 1843409) (lf 1843409))) (node (node (lf 385035) (lf 3440987) (lf 8781541999571487998020) (lf 385035)) (node (lf 102815948431523) (lf 8486322014807327686684) (lf 102815948431523) (lf 102815948431523)) (node (lf 1035941177349128326) (lf 9150593969139103825978) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394278) (lf 882809985133166600) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14295474325) (lf 1008892084880637963) (lf 14295474325) (lf 14295474325)) (node (lf 3959857203) (lf 7527091331768779194412) (lf 3959857203) (lf 3959857203)) (node (lf 14027448519) (lf 136347495776328) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 1071957875780075532) (lf 679987) (lf 679987))) (node (node (lf 103914386186389) (lf 1035927978913873974) (lf 103914386186389) (lf 103914386186389)) (node (lf 2039993) (lf 7822257255745224917044) (lf 2039993) (lf 2039993)) (node (lf 1540295949585891350) (lf 1008926170412744794) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3187075) (lf 7305793441184017317910) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 936849888703545382) (lf 2483134469)) (node (lf 11611185285) (lf 123152416636939) (lf 11611185285) (lf 11611185285)) (node (lf 5570617411) (lf 954863183674900534) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 747682203089190920) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433759) (lf 3391851) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 864776897878818844) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101532530700077006856) (lf 8412670166292385923136) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13282160193960349040712) (lf 5534689831825006821388) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 84023517546408279781031942) (lf 837764098019508268) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387137825643986964) (lf 918828887084433452) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 62128917192777) (lf 1008918474234003532) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 828752501322055700) (lf 2023543) (lf 2023543))) (node (node (lf 2214846487) (lf 105557948629003) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844155546) (lf 9150449850652492824628) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1761493) (lf 1117015860944126048) (lf 1761493) (lf 1761493)) (node (lf 3260681) (lf 7674593216869081333786) (lf 3260681) (lf 3260681)))) (node (node (node (lf 581639) (lf 3178821) (lf 1071957877793341482) (lf 581639)) (node (lf 10847144912192639614982) (lf 9060614250) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734412161093) (lf 9150611981338590085174) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474425509) (lf 1044923081459761160) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1812127763) (lf 3408249) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 8486457122796149047324) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 1026926275271098432) (lf 1679437) (lf 1679437)) (node (lf 925797) (lf 6124994649384040972300) (lf 925797) (lf 925797))) (node (node (lf 1515681) (lf 94567328989228) (lf 1515681) (lf 1515681)) (node (lf 105015777091751) (lf 954857686519414828) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704933443) (lf 981901274113589332) (lf 5704933443) (lf 5704933443)) (node (lf 2039929) (lf 7305793440084505690132) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293661) (lf 9060565064) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356244527) (lf 918833287144243252) (lf 35738356244527) (lf 35738356244527)) (node (lf 14698569883) (lf 1103490770289606676) (lf 14698569883) (lf 14698569883)) (node (lf 3277077) (lf 8560226083593100328986) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155659) (lf 3277089) (lf 7305793446681575456800) (lf 155659)) (node (lf 8265006124671624773776) (lf 1008922871206674439) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356162593) (lf 8412724202890844700724) (lf 35738356162593) (lf 35738356162593)) (node (lf 1794255) (lf 882782497342062600) (lf 1794255) (lf 1794255))) (node (node (lf 9887797121270128132100) (lf 3391829) (lf 1044943977549987910) (lf 9887797121270128132100)) (node (lf 1044936280432230564) (lf 6862999529118679597084) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 47833655337027) (lf 8486457139288823463994) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407277777095) (lf 891809487940616200) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46732801122309) (lf 864776894657298443) (lf 46732801122309) (lf 46732801122309)) (node (lf 1369155862660497452) (lf 1035913683719208988) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 936861435992506508) (lf 119854284357704) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856913457) (lf 7674593209172499939340) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1286173) (lf 1026919677798285323) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 94565517049900) (lf 12953526455) (lf 12953526455)) (node (lf 1531270608053633044) (lf 8412724221582542372950) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023663) (lf 7674593214670058078230) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335435) (lf 3309867) (lf 7674737337554715590692) (lf 1335435)) (node (lf 8338730055520019054755) (lf 117657073221718) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197695665) (lf 8412580088802280210486) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101206689) (lf 720658405899026440) (lf 15101206689) (lf 15101206689))) (node (node (lf 9961593105864873558022) (lf 3375457) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 837765199679471754) (lf 7527109337371195686940) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535120453701) (lf 9150611983537613340730) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 891820483057057800) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 99516339626117) (lf 1026906486276390940) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550840499) (lf 7527109346167288709164) (lf 12550840499) (lf 12550840499)) (node (lf 1695947) (lf 954875278302806092) (lf 1695947) (lf 1695947)) (node (lf 2007219) (lf 7674737324360576057356) (lf 2007219) (lf 2007219))) (node (node (lf 103914654638221) (lf 864793392365174842) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414164371814629402) (lf 8486340042399976734772) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14430134423) (lf 1026940568922259546) (lf 14430134423) (lf 14430134423)) (node (lf 3260675) (lf 8560181045397803286550) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 7305793449980110340134) (lf 4630814725)) (node (lf 15369281669) (lf 125351439925259) (lf 15369281669) (lf 15369281669)) (node (lf 13624713411) (lf 8486466144289054965814) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 909811792090447880) (lf 15504007331) (lf 15504007331))) (node (node (lf 10805715085) (lf 3309935) (lf 10805715085) (lf 10805715085)) (node (lf 103915728511117) (lf 1026906483658915868) (lf 103915728511117) (lf 103915728511117)) (node (lf 58829979639883) (lf 8265105220901695832128) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712016101) (lf 6124985642184786214924) (lf 16712016101) (lf 16712016101))) (node (node (lf 14429905047) (lf 918828891043889196) (lf 14429905047) (lf 14429905047)) (node (lf 9002839869819446395028) (lf 7822338316140471222316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396716473473078771784) (lf 1035940071595622476) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7986798679) (lf 7305658332095684329492) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228112407) (lf 1008911878707740736) (lf 4228112407) (lf 4228112407)) (node (lf 12685107381) (lf 981883680853655604) (lf 12685107381) (lf 12685107381)) (node (lf 1843413) (lf 125351842627684) (lf 1843413) (lf 1843413)) (node (lf 3195149) (lf 7305676349792728727578) (lf 3195149) (lf 3195149)))) (node (node (node (lf 145136138895364) (lf 3227975) (lf 8781541985277836836906) (lf 145136138895364)) (node (lf 12282355879) (lf 136347495776267) (lf 12282355879) (lf 12282355879)) (node (lf 97926090784102505085681668) (lf 1116992771199942710) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099005867797004452) (lf 792724797103849480) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 8412679153700431380508) (lf 7449468967) (lf 7449468967)) (node (lf 5167996941) (lf 105560633327680) (lf 5167996941) (lf 5167996941)) (node (lf 827437) (lf 8781325796003048243212) (lf 827437) (lf 827437))) (node (node (lf 50031738724379) (lf 1116987273641295883) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841239) (lf 963864885371519020) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107586627) (lf 1008922872280514644) (lf 6107586627) (lf 6107586627)) (node (lf 25233924200) (lf 8560181044298291658772) (lf 25233924200) (lf 25233924200))) (node (node (lf 1297089473536073756) (lf 963882479503720524) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 34638576148527) (lf 8265096207105371308084) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305051) (lf 134702523744288) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 828753601639006240) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548883) (lf 3227941) (lf 8560181050895361425440) (lf 548883)) (node (lf 6644080675) (lf 1035944471588290644) (lf 6644080675) (lf 6644080675)) (node (lf 175926222913568) (lf 8486529193584326639668) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008926177661403294) (lf 675621309442588680) (lf 1008926177661403294) (lf 1008926177661403294))) (node (node (lf 95118293049477) (lf 3539285) (lf 1071967774337515594) (lf 95118293049477)) (node (lf 127555698294948) (lf 8043591149838238384156) (lf 127555698294948) (lf 127555698294948)) (node (lf 56630687899719) (lf 8412679170193105797178) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 1071953475719790600) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10182981059645083369476) (lf 918820090991050763) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953460911) (lf 7084360466799689891884) (lf 12953460911) (lf 12953460911)) (node (lf 1695823) (lf 1035953265466703944) (lf 1695823) (lf 1695823)) (node (lf 7583965233) (lf 7305703363693911605260) (lf 7583965233) (lf 7583965233))) (node (node (lf 18143888187405) (lf 98963563118603) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622839) (lf 7896026217641687826484) (lf 16711622839) (lf 16711622839)) (node (lf 14832804037) (lf 9150611998930776129622) (lf 14832804037) (lf 14832804037)) (node (lf 140753999085758) (lf 7305703369191469744150) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1597603) (lf 3309873) (lf 828755801064947750) (lf 1597603)) (node (lf 10773348923200854310916) (lf 1026940568519524363) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9445602264933595545760) (lf 100062672257078) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1859683) (lf 792716001010696200) (lf 1859683) (lf 1859683))) (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (node (lf 3288703019) (lf 837755299711893532) (lf 3288703019) (lf 3288703019)) (node (lf 44535120453641) (lf 1116994970223247418) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498697) (lf 936857579513495560) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7822230220957683957892) (lf 85771235967004) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 837764095804915756) (lf 12282388643) (lf 12282388643)) (node (lf 1958095) (lf 963882477960216652) (lf 1958095) (lf 1958095)) (node (lf 1859795) (lf 7305586274501646270484) (lf 1859795) (lf 1859795))) (node (node (lf 6936696433977169445004) (lf 963872580610506763) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105016045559963) (lf 864790089333997620) (lf 105016045559963) (lf 105016045559963)) (node (lf 16577650887) (lf 119854284488794) (lf 16577650887) (lf 16577650887)) (node (lf 3350935) (lf 828750302701420570) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 8560181054193896308774) (lf 11074183301)) (node (lf 125906229436549) (lf 125351842578443) (lf 125906229436549) (lf 125906229436549)) (node (lf 14161600707) (lf 981884781439172662) (lf 14161600707) (lf 14161600707)) (node (lf 6778806341) (lf 747685501624123400) (lf 6778806341) (lf 6778806341))) (node (node (lf 14027071633) (lf 3359091) (lf 14027071633) (lf 14027071633)) (node (lf 846773498580123788) (lf 7822338307344378200092) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 99740291233317385788735498) (lf 8412697187890150195264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181459499) (lf 7010429357724455305228) (lf 7181459499) (lf 7181459499))) (node (node (lf 10805764245) (lf 954857688331354156) (lf 10805764245) (lf 10805764245)) (node (lf 30239992635415) (lf 918828889097732140) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008921229322190992) (lf 1117004865827897420) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130791) (lf 828759098391920660) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671579287) (lf 105560632983563) (lf 10671579287) (lf 10671579287)) (node (lf 12953559213) (lf 98963160629300) (lf 12953559213) (lf 12953559213)) (node (lf 1794139) (lf 1117019159479009382) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 828759098794573850) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138699) (lf 3408201) (lf 7305766433879904206896) (lf 1138699)) (node (lf 8486322024707295297670) (lf 136348770959472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311491) (lf 8265006138411358617658) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616135) (lf 891803990382395400) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 8265123215508996046876) (lf 12819243183) (lf 12819243183)) (node (lf 12248998395249496195084) (lf 112157702848584) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129856929871) (lf 7305604284502109274124) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 85232590957989897410068490) (lf 864790093830291508) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802505322647) (lf 981879283881033772) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916691) (lf 1026937270790029396) (lf 14295916691) (lf 14295916691)) (node (lf 16712016057) (lf 8781587009179482718228) (lf 16712016057) (lf 16712016057))) (node (node (lf 15100813471) (lf 1026932871938015239) (lf 15100813471) (lf 15100813471)) (node (lf 106115691405495) (lf 9150539922645040398388) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305045) (lf 134702523826218) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 7305676353091263610912) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 8781587015776552484896) (lf 1138821)) (node (lf 11476967587) (lf 116557561593940) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389105) (lf 1035926877456089140) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556703776) (lf 101165002031112) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 6346382602072256233604) (lf 3490135) (lf 7674737351848366751806) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 810733701947621404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98531217821735768159698950) (lf 981886980865081402) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 111063023042568) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 117108525670547) (lf 963856087935844363) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460881) (lf 8412526040109193527340) (lf 12953460881) (lf 12953460881)) (node (lf 5302214727) (lf 126450951569480) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 891813890684928012) (lf 974931) (lf 974931))) (node (node (lf 1279039888305586188) (lf 954863182198259723) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 16711622837) (lf 8486322028001467220020) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 117655261233238) (lf 1761367) (lf 1761367)) (node (lf 17249018081) (lf 936849887629803542) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409359877) (lf 3506485) (lf 855785095410728998) (lf 1409359877)) (node (lf 15369281699) (lf 119856096477274) (lf 15369281699) (lf 15369281699)) (node (lf 1597507) (lf 918834387058524214) (lf 1597507) (lf 1597507)) (node (lf 6913024067) (lf 909809593067159560) (lf 6913024067) (lf 6913024067))) (node (node (lf 1695883) (lf 3457383) (lf 1695883) (lf 1695883)) (node (lf 3288702989) (lf 8043645193033766928412) (lf 3288702989) (lf 3288702989)) (node (lf 57729259970569) (lf 918839884214009920) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 1044946171204288520) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10256632915856606773254) (lf 1116978477548142603) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 6863008549520194945170) (lf 8412580083304722071596) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62128917192783) (lf 981896876469731404) (lf 62128917192783) (lf 62128917192783)) (node (lf 2040053) (lf 7674539170375017906196) (lf 2040053) (lf 2040053))) (node (node (lf 8117414155484147122316) (lf 102261695397899) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015911211163) (lf 8265006135112823734324) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577650887) (lf 1026943867457142880) (lf 16577650887) (lf 16577650887)) (node (lf 3383707) (lf 7305649328194964455450) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3506497) (lf 891813892698193962) (lf 1105927)) (node (lf 56628540137507) (lf 126452897808486) (lf 56628540137507) (lf 56628540137507)) (node (lf 8338874188302428700867) (lf 1008906379606097974) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 882793492458504200) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1543675923) (lf 3506547) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 7896161312436369653788) (lf 3288719403) (lf 3288719403)) (node (lf 8043708269824413548682) (lf 8486511185782886891584) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 925803) (lf 7674512144379207122956) (lf 925803) (lf 925803))) (node (node (lf 1515671) (lf 1008900880973791243) (lf 1515671) (lf 1515671)) (node (lf 11437512784544503578646) (lf 8265096202707324796972) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123159329734800) (lf 9150548947436481200212) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023607) (lf 936849887495585812) (lf 2023607) (lf 2023607))) (node (node (lf 1302679) (lf 119852807815179) (lf 1302679) (lf 1302679)) (node (lf 12684992669) (lf 7896125296833490157620) (lf 12684992669) (lf 12684992669)) (node (lf 1558295504352788506) (lf 16443179016) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326223) (lf 7305793443383040573466) (lf 3326223) (lf 3326223)))) (node (node (node (lf 614411) (lf 3195211) (lf 891817192172601406) (lf 614411)) (node (lf 12416589991) (lf 7822194192156302082076) (lf 12416589991) (lf 12416589991)) (node (lf 125907840311429) (lf 1116994970222919738) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 1071947978161569800) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161240211) (lf 117656804573195) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 9150566931048665137180) (lf 16040452267) (lf 16040452267)) (node (lf 121509793849541) (lf 1026937269984591944) (lf 121509793849541) (lf 121509793849541)) (node (lf 110620845065368920025317422) (lf 7305631306099873546252) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120409073885339) (lf 954862086109429812) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651925142) (lf 1008900881645305900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569923) (lf 116555749605460) (lf 14698569923) (lf 14698569923)) (node (lf 2105533) (lf 828750302432985110) (lf 2105533) (lf 2105533))) (node (node (lf 15100813469) (lf 112159246647372) (lf 15100813469) (lf 15100813469)) (node (lf 12953575599) (lf 963869283820683316) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 1103509466014089296) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 7674638256163890004000) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 1071957877122252832) (lf 155653)) (node (lf 15100813457) (lf 963886877550231636) (lf 15100813457) (lf 15100813457)) (node (lf 12819292319) (lf 981883681927544884) (lf 12819292319) (lf 12819292319)) (node (lf 1843407) (lf 747674506507681800) (lf 1843407) (lf 1843407))) (node (node (lf 1155085) (lf 3244369) (lf 1044942878038360132) (lf 1155085)) (node (lf 15637880997) (lf 774704904928591900) (lf 15637880997) (lf 15637880997)) (node (lf 1026937276495052932) (lf 7896161328929044070458) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608643271) (lf 1044928579017981960) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 29139004465157) (lf 774704907143184412) (lf 29139004465157) (lf 29139004465157)) (node (lf 62126769446959) (lf 1026906484061798428) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510062301325) (lf 117654858416200) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407076245678) (lf 828753600296828940) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 8043618172539944263818) (lf 981883680853491723) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416639157) (lf 9150611975841031946284) (lf 12416639157) (lf 12416639157)) (node (lf 186922681647172) (lf 981902373625217110) (lf 186922681647172) (lf 186922681647172)) (node (lf 2105591) (lf 7674584207470803320854) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335431) (lf 3162411) (lf 936849888569327652) (lf 1335431)) (node (lf 15235080355) (lf 117654858416139) (lf 15235080355) (lf 15235080355)) (node (lf 141300197744801) (lf 8412553067204515938358) (lf 141300197744801) (lf 141300197744801)) (node (lf 2105569) (lf 1044916484389896200) (lf 2105569) (lf 2105569))) (node (node (lf 385055) (lf 3490139) (lf 8560226106682844512324) (lf 385055)) (node (lf 6862972516324592599178) (lf 819740901202378780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1035945575395639430) (lf 8486529196882861523002) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8781695141208057757862) (lf 891817184522125320) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12147925125) (lf 1026906483658555399) (lf 12147925125) (lf 12147925125)) (node (lf 3557187619) (lf 8264961094718503436332) (lf 3557187619) (lf 3557187619)) (node (lf 1712335) (lf 136347495825480) (lf 1712335) (lf 1712335)) (node (lf 1666396739890462770) (lf 7305766414088694906892) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 103914386186381) (lf 100064618741814) (lf 103914386186381) (lf 103914386186381)) (node (lf 1531963) (lf 8043618184630142189620) (lf 1531963) (lf 1531963)) (node (lf 12618104419007622332438) (lf 1008926170815397978) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195139) (lf 7674728322658879438870) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 1044936279760633894) (lf 4630618117)) (node (lf 15369347237) (lf 123154362925152) (lf 15369347237) (lf 15369347237)) (node (lf 6644359235) (lf 954863184077553718) (lf 6644359235) (lf 6644359235)) (node (lf 15369789635) (lf 101165404733448) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695903) (lf 3162479) (lf 1695903) (lf 1695903)) (node (lf 95119232770189) (lf 9150449837458353291292) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 954868681233039424) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 5682263784414951669772) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12282159251) (lf 864785690750451723) (lf 12282159251) (lf 12282159251)) (node (lf 169328347742228) (lf 1035922479140896812) (lf 169328347742228) (lf 169328347742228)) (node (lf 12396644407632502292552) (lf 9150593979034708475980) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8121147495) (lf 7305649324896429572116) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128799) (lf 918839886160166976) (lf 4228128799) (lf 4228128799)) (node (lf 846779546229620890) (lf 918833285130944564) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16711950551) (lf 1117015860944175200) (lf 16711950551) (lf 16711950551)) (node (lf 3293449) (lf 6494019610548032061466) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1237127) (lf 3195205) (lf 7453376411968333201450) (lf 1237127)) (node (lf 10847144912193109417990) (lf 7517061131) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 55530505183301) (lf 1035927977370370102) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909316706469) (lf 1071944679626637320) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 3422740499) (lf 3424633) (lf 3422740499) (lf 3422740499)) (node (lf 4228243499) (lf 954848890023739420) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921925) (lf 1026926275673751616) (lf 44535388921925) (lf 44535388921925)) (node (lf 925773) (lf 7305586270103599759372) (lf 925773) (lf 925773))) (node (node (lf 101165808402580) (lf 94567060602924) (lf 101165808402580) (lf 101165808402580)) (node (lf 101717107859607) (lf 9150539918246993887276) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107619411) (lf 981901274516242516) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161192) (lf 7674728321559367811092) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1297071879269629980) (lf 9060614216) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 35738356244511) (lf 918833287546896436) (lf 35738356244511) (lf 35738356244511)) (node (lf 14698504347) (lf 134702523662358) (lf 14698504347) (lf 14698504347)) (node (lf 3293461) (lf 828752502127362080) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286731) (lf 3326241) (lf 7674728328156437577760) (lf 286731)) (node (lf 1335331) (lf 1008922873824018516) (lf 1335331) (lf 1335331)) (node (lf 175926223028272) (lf 1008905279691817012) (lf 175926223028272) (lf 175926223028272)) (node (lf 1794207) (lf 891789696731021320) (lf 1794207) (lf 1794207))) (node (node (lf 95118293082253) (lf 3424597) (lf 1071965575314260038) (lf 95118293082253)) (node (lf 127555161342116) (lf 7084360458003596869660) (lf 127555161342116) (lf 127555161342116)) (node (lf 56629748359235) (lf 954865382698156090) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407277777063) (lf 909823886718533640) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10182836931262867980292) (lf 85770967253020) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1369155863667154990) (lf 85769424027676) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 990906280989769868) (lf 1026943867054456904) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856716849) (lf 7305676342096147333132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143888236565) (lf 1026919680415924276) (lf 18143888236565) (lf 18143888236565)) (node (lf 136902151184567) (lf 1116987273641803820) (lf 136902151184567) (lf 136902151184567)) (node (lf 186922681532436) (lf 1008923971792142422) (lf 186922681532436) (lf 186922681532436)) (node (lf 16577847487) (lf 828755799991205910) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1597579) (lf 3178801) (lf 8560181053094384680996) (lf 1597579)) (node (lf 1351717) (lf 1117010364392734806) (lf 1351717) (lf 1351717)) (node (lf 141300197630113) (lf 864791191127326774) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101305041) (lf 738672804676943880) (lf 15101305041) (lf 15101305041))) (node (node (lf 1187979) (lf 3408225) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 7822257242551085383708) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 1035930176393625658) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 936856480001851400) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670533) (lf 1035913685531148316) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170915) (lf 7822257251347178405932) (lf 12148170915) (lf 12148170915)) (node (lf 16040714443) (lf 954875278705459276) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 8560181039900245147660) (lf 2023651) (lf 2023651))) (node (node (lf 121506840682637) (lf 102259413696523) (lf 121506840682637) (lf 121506840682637)) (node (lf 1414164371814563866) (lf 837768493851426868) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1761479) (lf 1026940569324912730) (lf 1761479) (lf 1761479)) (node (lf 3293443) (lf 7674755344256643710998) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3162431) (lf 7674728331454972461094) (lf 10000375941)) (node (lf 99517413499013) (lf 125353654567012) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161584323) (lf 963870382929657910) (lf 14161584323) (lf 14161584323)) (node (lf 1035953273856082082) (lf 936833390257324040) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 11879456909) (lf 3342703) (lf 11879456909) (lf 11879456909)) (node (lf 103915460010125) (lf 1035913683047874588) (lf 103915460010125) (lf 103915460010125)) (node (lf 99739700883462732043010058) (lf 8412679173491640680512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093924) (lf 6272559594774731063308) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 118209782145171) (lf 918828891312324652) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857884217955877012) (lf 8043699245025388494892) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085573325) (lf 1035940071998275660) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 7674593213570546450452) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805829787) (lf 105560230330379) (lf 10805829787) (lf 10805829787)) (node (lf 12685107373) (lf 1008905279020531764) (lf 12685107373) (lf 12685107373)) (node (lf 2040021) (lf 1117018059967381604) (lf 2040021) (lf 2040021)) (node (lf 3244301) (lf 7453250302382673575962) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188989884648439812) (lf 3260743) (lf 8560226092389193351210) (lf 1188989884648439812)) (node (lf 15503581351) (lf 136348770959466) (lf 15503581351) (lf 15503581351)) (node (lf 97926681079912863791333380) (lf 1116992771199991862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099004218327990436) (lf 101166210138120) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 8486466129995403804700) (lf 7449600047) (lf 7449600047)) (node (lf 5436448837) (lf 1116998268758081600) (lf 5436448837) (lf 5436448837)) (node (lf 630829) (lf 5903651734897633214476) (lf 630829) (lf 630829))) (node (node (lf 50031738740763) (lf 1116987274916986924) (lf 50031738740763) (lf 50031738740763)) (node (lf 100617327796375) (lf 963864885774172204) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430150867) (lf 9150593983432754987092) (lf 14430150867) (lf 14430150867)) (node (lf 16712130793) (lf 8781541973183208931348) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805829789) (lf 981896874993221643) (lf 10805829789) (lf 10805829789)) (node (lf 96111964126363120197550110) (lf 8412670159695316156468) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 1103490771094913056) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 7305658338692754096160) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548899) (lf 3260709) (lf 7674755349754201849888) (lf 548899)) (node (lf 2886000675) (lf 116555346771979) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421881) (lf 1026919678201331764) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843297) (lf 693635708220506120) (lf 1843297) (lf 1843297))) (node (node (lf 112710479093893) (lf 3359063) (lf 1044949475108126800) (lf 112710479093893)) (node (lf 1400875) (lf 8264952078723155656732) (lf 1400875) (lf 1400875)) (node (lf 98530627489893313900199942) (lf 963872582355566650) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526567) (lf 104465953177608) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10537312403) (lf 954848891969896476) (lf 10537312403) (lf 10537312403)) (node (lf 12953460909) (lf 810742495758942252) (lf 12953460909) (lf 12953460909)) (node (lf 5436465227) (lf 125351439925320) (lf 5436465227) (lf 5436465227)) (node (lf 62129454063665) (lf 7674638245168773726220) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1279039888305635348) (lf 98965375549492) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953526453) (lf 8043600170231632674868) (lf 12953526453) (lf 12953526453)) (node (lf 14295802005) (lf 1035945569153761366) (lf 14295802005) (lf 14295802005)) (node (lf 2105593) (lf 7674638250666331865110) (lf 2105593) (lf 2105593)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 828759099599880230) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 119853881704459) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9445602264933595480224) (lf 100063074910262) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913040483) (lf 101165136265224) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695889) (lf 3539297) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 837755300114546716) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 981890277923422272) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642343) (lf 1044943972181000200) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1237015) (lf 85770967580700) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 837764096207568940) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 9150548943038434689100) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 7674521155976508391444) (lf 1859763) (lf 1859763))) (node (node (lf 8117288054694580748428) (lf 981886979388424203) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916399583387) (lf 7822284277342989189172) (lf 103916399583387) (lf 103916399583387)) (node (lf 14430036119) (lf 1117012562409242714) (lf 14430036119) (lf 14430036119)) (node (lf 3449251) (lf 7305631313796454940698) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 7674755353052736733222) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 125353654616164) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235342531) (lf 981884781841825846) (lf 15235342531) (lf 15235342531)) (node (lf 6778806309) (lf 792721498568917000) (lf 6778806309) (lf 6778806309))) (node (node (lf 14027202705) (lf 3391859) (lf 14027202705) (lf 14027202705)) (node (lf 846771849111306380) (lf 8486421093999130017820) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 113813212455107) (lf 981890278997311552) (lf 113813212455107) (lf 113813212455107)) (node (lf 7181262891) (lf 7231790286609372577804) (lf 7181262891) (lf 7181262891))) (node (node (lf 1237141) (lf 963864887586111532) (lf 1237141) (lf 1237141)) (node (lf 34638307581975) (lf 918828889500385324) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912791199888) (lf 8412679184486756958292) (lf 114912791199888) (lf 114912791199888)) (node (lf 16712130743) (lf 7674638249566820237332) (lf 16712130743) (lf 16712130743))) (node (node (lf 12819095707) (lf 116553870278663) (lf 12819095707) (lf 12819095707)) (node (lf 12953559197) (lf 98963563282484) (lf 12953559197) (lf 12953559197)) (node (lf 190221619183690) (lf 1117019159479058534) (lf 190221619183690) (lf 190221619183690)) (node (lf 3244303) (lf 7305703371390492999706) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106507) (lf 3457353) (lf 7674728336952530599984) (lf 106507)) (node (lf 11879637157) (lf 6862963500321660567580) (lf 11879637157) (lf 11879637157)) (node (lf 125908377182403) (lf 9150449853951027707962) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 909818389160312840) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 8412697168098940895260) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082885) (lf 1117004865827602504) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856897071) (lf 6125039685380314759180) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 120407194837147) (lf 98960878764043) (lf 120407194837147) (lf 120407194837147)) (node (lf 135801968320663) (lf 981879284283686956) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698602707) (lf 9150611997831264501844) (lf 14698602707) (lf 14698602707)) (node (lf 9445854497302812360888) (lf 828747003898052630) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 123708011454623) (lf 1026932871938015243) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575611) (lf 8265105214304626065460) (lf 12953575611) (lf 12953575611)) (node (lf 15101305037) (lf 134703463465030) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 7674611234566125731872) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 828753601907441700) (lf 1204357)) (node (lf 12013838499) (lf 1117009263874179083) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389089) (lf 1035926877858742324) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556703776) (lf 855765297221763080) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 7526974222789667537028) (lf 3539287) (lf 8560226103384309628990) (lf 7526974222789667537028)) (node (lf 90068884478223274941366282) (lf 810733702350274588) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127007486173379) (lf 9150566947541339553850) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143297191) (lf 114361557975048) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117110136283283) (lf 963856091493089308) (lf 117110136283283) (lf 117110136283283)) (node (lf 864788446912544912) (lf 8486313016404165951532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731147) (lf 126451354222664) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 909828289194442764) (lf 974899) (lf 974899))) (node (node (lf 88521223397525) (lf 981884780365135883) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581241) (lf 819754095341912116) (lf 1581241) (lf 1581241)) (node (lf 47834326425623) (lf 1117010363385987158) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018049) (lf 1044936278686892054) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483101701) (lf 3522869) (lf 882806693175001126) (lf 2483101701)) (node (lf 125905692565667) (lf 1026943869403299936) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 9150503894947532996662) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 936831191234035720) (lf 6913024035) (lf 6913024035))) (node (node (lf 1302663) (lf 3506535) (lf 1302663) (lf 1302663)) (node (lf 3020201997) (lf 8412580074508629049372) (lf 3020201997) (lf 3020201997)) (node (lf 57729796874249) (lf 918839884616663104) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 1044949469739221000) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10256777031044682629126) (lf 1116978478823964700) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1482805) (lf 864785693569187884) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 9150566957436944203852) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007269) (lf 828750302298767380) (lf 2007269) (lf 2007269))) (node (node (lf 8117414157133615890572) (lf 102262098051083) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 102816351084699) (lf 8412580087702768582708) (lf 102816351084699) (lf 102816351084699)) (node (lf 14430036119) (lf 1026943867859796064) (lf 14430036119) (lf 14430036119)) (node (lf 3178761) (lf 6272640667264605274138) (lf 3178761) (lf 3178761)))) (node (node (node (lf 73735) (lf 3522881) (lf 909828291207708714) (lf 73735)) (node (lf 56628540203047) (lf 126451354222603) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 8486529194683838267446) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 891800691847462920) (lf 6778560549) (lf 6778560549))) (node (node (lf 1812111379) (lf 3539315) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 8043735265026314502172) (lf 3288719399) (lf 3288719399)) (node (lf 927853687049044106) (lf 1008911876761583680) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 876645) (lf 8559955859918876213260) (lf 876645) (lf 876645))) (node (node (lf 12416458901) (lf 1026915282100977708) (lf 12416458901) (lf 12416458901)) (node (lf 11437512780695877238806) (lf 8412670155297269645356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728595) (lf 8265123246295321624660) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 1044936278552674324) (lf 16577781975) (lf 16577781975))) (node (node (lf 1564831) (lf 125353386082376) (lf 1564831) (lf 1564831)) (node (lf 7084401006900703232156) (lf 8265060178308352278580) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 14832853147) (lf 134703462531080) (lf 14832853147) (lf 14832853147)) (node (lf 3178773) (lf 7453376403172240179226) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155211) (lf 3244363) (lf 936853188446388286) (lf 1155211)) (node (lf 15637815463) (lf 7895981168451274506268) (lf 15637815463) (lf 15637815463)) (node (lf 125908377182341) (lf 8265060181606887161914) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798918) (lf 101166478606344) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7748434236364146507923) (lf 123154362793995) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 8412724189696705167388) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 1035944469373550664) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143666798638) (lf 7674566187574735667212) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 102815008776339) (lf 954862082686615563) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076626847213796245654) (lf 1008900882047959084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569875) (lf 1117009263874359380) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 7305631311597431685142) (lf 2007261) (lf 2007261))) (node (node (lf 106113677893777) (lf 112157702848523) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575583) (lf 9150548929844295155764) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 666609712007053320) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 891813892027105312) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 286725) (lf 3211553) (lf 7305766425083811184672) (lf 286725)) (node (lf 15101075617) (lf 963886874261880843) (lf 15101075617) (lf 15101075617)) (node (lf 7084410014100092207262) (lf 981883682330198068) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843359) (lf 792710503452475400) (lf 1843359) (lf 1843359))) (node (node (lf 9887652997285959254020) (lf 3342673) (lf 909835988728627270) (lf 9887652997285959254020)) (node (lf 15637881009) (lf 774704905331245084) (lf 15637881009) (lf 15637881009)) (node (lf 1026937276964839556) (lf 8265096210403906191418) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 128108608643239) (lf 101166881308680) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 46731190509573) (lf 810733698323546123) (lf 46731190509573) (lf 46731190509573)) (node (lf 62126769446957) (lf 1026906484464451612) (lf 62126769446957) (lf 62126769446957)) (node (lf 121509793800333) (lf 117655261069384) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210993) (lf 7305658327697637818380) (lf 7584210993) (lf 7584210993))) (node (node (lf 8043618171440365453450) (lf 1008905281637974068) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416639157) (lf 1035922479409578028) (lf 12416639157) (lf 12416639157)) (node (lf 186922681647124) (lf 981902374027870294) (lf 186922681647124) (lf 186922681647124)) (node (lf 2105583) (lf 828753600967917590) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597575) (lf 3195179) (lf 7674701308757696561188) (lf 1597575)) (node (lf 12013887651) (lf 117657073172566) (lf 12013887651) (lf 12013887651)) (node (lf 106115557171377) (lf 837769593363054646) (lf 106115557171377) (lf 106115557171377)) (node (lf 1843361) (lf 1071938082556772360) (lf 1843361) (lf 1843361))) (node (node (lf 647199) (lf 3539291) (lf 8560199086184591867974) (lf 647199)) (node (lf 783720904639398026) (lf 819740901605031964) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1035945575865442438) (lf 1026922976736215098) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076843046387410583718) (lf 936853181466918920) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14295408773) (lf 1026906486007955484) (lf 14295408773) (lf 14295408773)) (node (lf 3959873587) (lf 819749697295401004) (lf 3959873587) (lf 3959873587)) (node (lf 16040730831) (lf 8265096220299510841420) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 7674701295563557027852) (lf 2023669) (lf 2023669))) (node (node (lf 121506572230797) (lf 100063074762763) (lf 121506572230797) (lf 121506572230797)) (node (lf 34638576050203) (lf 8264979113515059462196) (lf 34638576050203) (lf 34638576050203)) (node (lf 1761491) (lf 9150593986731289870426) (lf 1761491) (lf 1761491)) (node (lf 3227907) (lf 7453376400973216923670) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 1071957877524906022) (lf 2483200005)) (node (lf 12148056197) (lf 123152819290123) (lf 12148056197) (lf 12148056197)) (node (lf 97322144410151951708749891) (lf 9150539923744552026166) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15369789603) (lf 882790193923571720) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695919) (lf 3244399) (lf 1695919) (lf 1695919)) (node (lf 103915460059277) (lf 954848888547246108) (lf 103915460059277) (lf 103915460059277)) (node (lf 58829979623499) (lf 954868681635692608) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257893) (lf 5903624713299868942348) (lf 15638257893) (lf 15638257893))) (node (node (lf 14429642899) (lf 864785695783780396) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759972) (lf 94565114118188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716465226540220488) (lf 1026932872340865100) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8121147479) (lf 7674584206371291693076) (lf 8121147479) (lf 8121147479))) (node (node (lf 2080595991) (lf 954868683179196480) (lf 2080595991) (lf 2080595991)) (node (lf 855786745484361882) (lf 954862082686779444) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843415) (lf 1035953266137808996) (lf 1843415) (lf 1843415)) (node (lf 3326217) (lf 828755800259641370) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1368199) (lf 3162439) (lf 7674737340853250474026) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 9329049706) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042054213) (lf 9150620988537844842550) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474179749) (lf 101166075904008) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5570224147) (lf 3449251) (lf 5570224147) (lf 5570224147)) (node (lf 7449468971) (lf 954848890426392604) (lf 7449468971) (lf 7449468971)) (node (lf 44535388921869) (lf 9150611986836148224064) (lf 44535388921869) (lf 44535388921869)) (node (lf 925741) (lf 7674521151578461880332) (lf 925741) (lf 925741))) (node (node (lf 1269787) (lf 94565516541963) (lf 1269787) (lf 1269787)) (node (lf 135802102669479) (lf 8043744281021662281772) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151171) (lf 9150566961834990714964) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161192) (lf 7453376399873705295892) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1297089471455674396) (lf 9329049672) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 35738356211759) (lf 7896161325630509187124) (lf 35738356211759) (lf 35738356211759)) (node (lf 120410684874907) (lf 1103489670912180246) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 7305649331493499338784) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548875) (lf 3178789) (lf 7453376406470775062560) (lf 548875)) (node (lf 2617548835) (lf 1008922871206674443) (lf 2617548835) (lf 2617548835)) (node (lf 175926223028256) (lf 1008905280094470196) (lf 175926223028256) (lf 175926223028256)) (node (lf 1761487) (lf 936825693675814920) (lf 1761487) (lf 1761487))) (node (node (lf 112710479126669) (lf 3473749) (lf 936859785516154954) (lf 112710479126669)) (node (lf 127555698213028) (lf 810733699665920028) (lf 127555698213028) (lf 127555698213028)) (node (lf 47834058006599) (lf 954865383100809274) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805324288199) (lf 936845484885409800) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10182981046450943836164) (lf 85766739034123) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11879702701) (lf 1116978477548781596) (lf 11879702701) (lf 11879702701)) (node (lf 990904631520952460) (lf 123152416637000) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584161873) (lf 7453250294686092181516) (lf 7584161873) (lf 7584161873))) (node (node (lf 18143888236557) (lf 1035926879402246196) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515703) (lf 1116987273641852972) (lf 1515703) (lf 1515703)) (node (lf 14295916741) (lf 1026938369899003990) (lf 14295916741) (lf 14295916741)) (node (lf 2023615) (lf 7305676347593705472022) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335443) (lf 3211569) (lf 8781541981979301953572) (lf 1335443)) (node (lf 29140078338083) (lf 1117010363385823243) (lf 29140078338083) (lf 29140078338083)) (node (lf 7121298999747529801888) (lf 864791191529979958) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17248821457) (lf 747680004065902600) (lf 17248821457) (lf 17248821457))) (node (node (lf 1187975) (lf 3440993) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 8043618171436002656284) (lf 26941055131685) (lf 26941055131685)) (node (lf 40136939708425) (lf 102262098444346) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243941) (lf 1044942872669356040) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117110136348821) (lf 85770967531548) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 8264979109117012951084) (lf 12148170899) (lf 12148170899)) (node (lf 1695943) (lf 9150539935839179931724) (lf 1695943) (lf 1695943)) (node (lf 2023635) (lf 8560226075896518934540) (lf 2023635) (lf 2023635))) (node (node (lf 103914386137229) (lf 918836587625283642) (lf 103914386137229) (lf 103914386137229)) (node (lf 1414162721943142426) (lf 837768494254080052) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 2023639) (lf 9150612001129799385178) (lf 2023639) (lf 2023639)) (node (lf 3318163) (lf 8560226081394077073430) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3244351) (lf 7453376409769309945894) (lf 11074117765)) (node (lf 125906229502117) (lf 125351842578439) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235326147) (lf 963870383332311094) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1044919782924828680) (lf 1876069) (lf 1876069))) (node (node (lf 14026940557) (lf 3482023) (lf 14026940557) (lf 14026940557)) (node (lf 846773498580123812) (lf 85769021095964) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 99740291179273090748661770) (lf 963875880487796800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960523) (lf 6493920523659648335884) (lf 7449960523) (lf 7449960523))) (node (node (lf 118209782210711) (lf 954857688062918700) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424645268) (lf 8265060173910305767468) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085556881) (lf 112157703094348) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986667575) (lf 7305676346494193844244) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819112095) (lf 105562445267008) (lf 12819112095) (lf 12819112095)) (node (lf 12685107357) (lf 1026919677798449204) (lf 12685107357) (lf 12685107357)) (node (lf 2040033) (lf 1117018059967430756) (lf 2040033) (lf 2040033)) (node (lf 3260685) (lf 7674611231267590848538) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1188989884648439812) (lf 3293511) (lf 891813893100847152) (lf 1188989884648439812)) (node (lf 15503646887) (lf 136348502524016) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115941660810297348) (lf 7822284280641524072506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099005867796758692) (lf 855775192826560520) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 963856089278496796) (lf 11879702699) (lf 11879702699)) (node (lf 44535388872717) (lf 1116998268758130752) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 6272586616372495335436) (lf 1957999) (lf 1957999))) (node (node (lf 85231410240267290920763402) (lf 837768490630152203) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 8265123224305089069100) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698586323) (lf 8486529211176512684116) (lf 14698586323) (lf 14698586323)) (node (lf 17249018089) (lf 7674755343157132083220) (lf 17249018089) (lf 17249018089))) (node (node (lf 106113677910173) (lf 1008918475777507404) (lf 106113677910173) (lf 106113677910173)) (node (lf 11732417495893935505438) (lf 8486457135990288580660) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832853197) (lf 134702523777060) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 7674593220167616217120) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 8781559994178788212768) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 116557293158484) (lf 6644097059) (lf 6644097059)) (node (lf 106115691421873) (lf 1026919678603984948) (lf 106115691421873) (lf 106115691421873)) (node (lf 23623114832) (lf 720657306387382280) (lf 23623114832) (lf 23623114832))) (node (node (lf 112711552835717) (lf 3408215) (lf 1071971072872398928) (lf 112711552835717)) (node (lf 58827831877675) (lf 8412526031313100505116) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217785703672605851654) (lf 9150548933142830039098) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 107764488110088) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12147925139) (lf 954848888546885643) (lf 12147925139) (lf 12147925139)) (node (lf 11879686289) (lf 7527082324569524437036) (lf 11879686289) (lf 11879686289)) (node (lf 5436465223) (lf 125351842578504) (lf 5436465223) (lf 5436465223)) (node (lf 13577312605488242360368) (lf 855785093665898508) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1279039888305635340) (lf 1116991671687872523) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953526453) (lf 8264961099116549947444) (lf 12953526453) (lf 12953526453)) (node (lf 121510330671253) (lf 1035945569556414550) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105569) (lf 891813891356016662) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1089541) (lf 3391797) (lf 7305703377987562766374) (lf 1089541)) (node (lf 11611185315) (lf 119855828041818) (lf 11611185315) (lf 11611185315)) (node (lf 9445602264933327044768) (lf 8412634131997808754742) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7181475939) (lf 882787994900283400) (lf 7181475939) (lf 7181475939))) (node (node (lf 1302667) (lf 3391845) (lf 1302667) (lf 1302667)) (node (lf 26941055082509) (lf 864776895194464284) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874309) (lf 1008911876090298432) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454243913) (lf 1071965570347876360) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 47832446984211) (lf 85769423388683) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550824099) (lf 7527136367765052981292) (lf 12550824099) (lf 12550824099)) (node (lf 53331750412361) (lf 8412697194487219961932) (lf 53331750412361) (lf 53331750412361)) (node (lf 1728691) (lf 828747003763834900) (lf 1728691) (lf 1728691))) (node (node (lf 8117414157133615939732) (lf 1008908580172857402) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015911276715) (lf 7896071253637961613364) (lf 105015911276715) (lf 105015911276715)) (node (lf 16577650839) (lf 1117012562409291866) (lf 16577650839) (lf 16577650839)) (node (lf 3514795) (lf 7453205266386399789082) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 8560226090190170095654) (lf 13221798021)) (node (lf 1368103) (lf 1117018059967332363) (lf 1368103) (lf 1368103)) (node (lf 14161633475) (lf 8412724203990356328502) (lf 14161633475) (lf 14161633475)) (node (lf 7047258181) (lf 101165807435784) (lf 7047258181) (lf 7047258181))) (node (node (lf 936845490254913676) (lf 3424627) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 846773498580074636) (lf 918820093004709916) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410416455883) (lf 981890279399964736) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 7305577262904345001996) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12416458903) (lf 981879286095626284) (lf 12416458903) (lf 12416458903)) (node (lf 65424633159703) (lf 7896161321232462676012) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229322190992) (lf 963886875604074580) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023655) (lf 855785094202769428) (lf 2023655) (lf 2023655))) (node (node (lf 1302683) (lf 116553870278667) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 1116991671688036404) (lf 12685058221) (lf 12685058221)) (node (lf 190221619183642) (lf 136347495825514) (lf 190221619183642) (lf 190221619183642)) (node (lf 3260687) (lf 891813891624452122) (lf 3260687) (lf 3260687)))) (node (node (node (lf 221195) (lf 3490121) (lf 7674755358550294872112) (lf 221195)) (node (lf 12416508069) (lf 774704902646890524) (lf 12416508069) (lf 12416508069)) (node (lf 125908377247941) (lf 954865381221662778) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273252903) (lf 936839987327189000) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161207443) (lf 105562176487435) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 981870487788011548) (lf 11745452199) (lf 11745452199)) (node (lf 121510062301387) (lf 981901273039798344) (lf 121510062301387) (lf 121510062301387)) (node (lf 61030076833839) (lf 6272613637970259607564) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 102814874558611) (lf 918833289090400308) (lf 102814874558611) (lf 102814874558611)) (node (lf 7010591510958326464662) (lf 9150566939844758159404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134467) (lf 1035944470044786772) (lf 14430134467) (lf 14430134467)) (node (lf 2105589) (lf 7305604289999667413014) (lf 2105589) (lf 2105589))) (node (node (lf 10805813393) (lf 112157300195339) (lf 10805813393) (lf 10805813393)) (node (lf 106115691372703) (lf 8412679166894570913844) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304989) (lf 134704134553680) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 828759099197227040) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 7305658340891777351716) (lf 1335429)) (node (lf 15235063971) (lf 981902372551442443) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744825) (lf 98963563561012) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843421) (lf 882786895388639240) (lf 1843421) (lf 1843421))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 7453376426261984362564) (lf 7527046280383705464964)) (node (lf 90068884532267569981440010) (lf 9150395794262824747036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 127008023044291) (lf 1008908578226700346) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 127555697704968) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10537312389) (lf 981870486713761803) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 810742498040643628) (lf 1466419) (lf 1466419)) (node (lf 7449731143) (lf 1117019159478976584) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 936849886958714892) (lf 811091) (lf 811091))) (node (node (lf 88521223397517) (lf 1008906381149601846) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 819754095744565300) (lf 16711688377) (lf 16711688377)) (node (lf 65426780905495) (lf 1117010363386036310) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248821441) (lf 7305766419586253045782) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 891813892429758502) (lf 4630585349)) (node (lf 125906229436579) (lf 1035951068658057312) (lf 125906229436579) (lf 125906229436579)) (node (lf 5033730115) (lf 8265096208204882935862) (lf 5033730115) (lf 5033730115)) (node (lf 7181459523) (lf 1044917583901540360) (lf 7181459523) (lf 7181459523))) (node (node (lf 1433735) (lf 3228009) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 8486367050803601473564) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101532530700077023300) (lf 8043735284817523802176) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66527500738633) (lf 1071971067906097160) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10256777044238822162438) (lf 810742494416699403) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 169328347856932) (lf 864785693971841068) (lf 169328347856932) (lf 169328347856932)) (node (lf 62127843418185) (lf 8412724216084984234060) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007253) (lf 7305631310497920057364) (lf 2007253) (lf 2007253))) (node (node (lf 1302559) (lf 102263910432826) (lf 1302559) (lf 1302559)) (node (lf 855787295844221098) (lf 8486367063997741006900) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101255893) (lf 9150612004428334268512) (lf 15101255893) (lf 15101255893)) (node (lf 3211529) (lf 828753601236353050) (lf 3211529) (lf 3211529)))) (node (node (node (lf 188423) (lf 3547567) (lf 936849888971980842) (lf 188423)) (node (lf 10846928735012479320070) (lf 126453166243942) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336097181763) (lf 1026920777712959542) (lf 42336097181763) (lf 42336097181763)) (node (lf 13134550210374361710628) (lf 909815090625380360) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 3422724115) (lf 3252619) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 8265096193911231774748) (lf 4228259887) (lf 4228259887)) (node (lf 981897982156300426) (lf 1008911877164236864) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 876621) (lf 8781316788803793485836) (lf 876621) (lf 876621))) (node (node (lf 1319061) (lf 94567060553772) (lf 1319061) (lf 1319061)) (node (lf 105015777091763) (lf 8486457131592242069548) (lf 105015777091763) (lf 105015777091763)) (node (lf 5839167571) (lf 8412697198885266473044) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 7305766418486741418004) (lf 16577781943) (lf 16577781943))) (node (node (lf 1318945) (lf 126452897726536) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 8412634130898297126964) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 1103463281961631756) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195157) (lf 7674737332057157451802) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1269899) (lf 3342667) (lf 891820490707484740) (lf 1269899)) (node (lf 15637880999) (lf 8043555121041219354652) (lf 15637880999) (lf 15637880999)) (node (lf 1026937276964839618) (lf 8412634134196832010298) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 108203214782563847118798886) (lf 882798990016725000) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1220629) (lf 126452897726475) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 8486511165991677591580) (lf 16040452263) (lf 16040452263)) (node (lf 121509793849485) (lf 116555346772040) (lf 121509793849485) (lf 121509793849485)) (node (lf 13503521126143398363182) (lf 8560009903114404757516) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 120409073868947) (lf 963869285364187188) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651826838) (lf 8486529189186280128556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8043744303020015894674) (lf 1117009263874408532) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007229) (lf 7453205264187376533526) (lf 2007229) (lf 2007229))) (node (node (lf 123705863938193) (lf 112159515082828) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819325111) (lf 8265123228703135580212) (lf 12819325111) (lf 12819325111)) (node (lf 15101288663) (lf 675616911396012040) (lf 15101288663) (lf 15101288663)) (node (lf 3440925) (lf 909828290536620064) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 548869) (lf 3244321) (lf 7674701306558673305632) (lf 548869)) (node (lf 123708011454609) (lf 981901273039798283) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581121) (lf 9150566944242804670516) (lf 1581121) (lf 1581121)) (node (lf 1794263) (lf 101164465094664) (lf 1794263) (lf 1794263))) (node (node (lf 9887797112474035109892) (lf 3375445) (lf 936857586492899398) (lf 9887797112474035109892)) (node (lf 101166882275492) (lf 6715425576528734748700) (lf 101166882275492) (lf 101166882275492)) (node (lf 1630279) (lf 8412670162993851039802) (lf 1630279) (lf 1630279)) (node (lf 135805726957799) (lf 882802288551657480) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 46732801187861) (lf 837755296490422283) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369129474381430828) (lf 9150611967044938924060) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 990906280989769924) (lf 119853881704520) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856913489) (lf 7453232280287582666764) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8043618172539877081226) (lf 1026919677798285319) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526455) (lf 1035922479812231212) (lf 12953526455) (lf 12953526455)) (node (lf 1531270608053633044) (lf 9150566962934502342742) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105535) (lf 7305658333195195957270) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1204363) (lf 3244331) (lf 7674728330355460833316) (lf 1204363)) (node (lf 15235113123) (lf 117656804786262) (lf 15235113123) (lf 15235113123)) (node (lf 106115557105825) (lf 837769593765707830) (lf 106115557105825) (lf 106115557105825)) (node (lf 17248821457) (lf 693636807732150280) (lf 17248821457) (lf 17248821457))) (node (node (lf 647215) (lf 3318163) (lf 8560226109981379395658) (lf 647215)) (node (lf 837765199746654346) (lf 7084387479601361141788) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8486466157489704943750) (lf 1026922977138868282) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 1044939574134423560) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295670933) (lf 1026906483658555403) (lf 14295670933) (lf 14295670933)) (node (lf 12282405043) (lf 819749697698054188) (lf 12282405043) (lf 12282405043)) (node (lf 13893198023) (lf 8412670172889455689804) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 7305793435686459179020) (lf 2007267) (lf 2007267))) (node (node (lf 88521223348365) (lf 864793387331960843) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414164371814629418) (lf 8412553066105004310580) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14430134471) (lf 8486529214475047567450) (lf 14430134471) (lf 14430134471)) (node (lf 3252619) (lf 7674737329858134196246) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 7305766428382346068006) (lf 4630683653)) (node (lf 15369412773) (lf 1117015861950873696) (lf 15369412773) (lf 15369412773)) (node (lf 13356277955) (lf 8412679167994082541622) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 891797393312530440) (lf 15504007363) (lf 15504007363))) (node (node (lf 7600842271574581133446) (lf 3285391) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 1008892084880998428) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829174300739) (lf 9150539929242110165056) (lf 58829174300739) (lf 58829174300739)) (node (lf 16712016103) (lf 6051198665889813790732) (lf 16712016103) (lf 16712016103))) (node (node (lf 12282224791) (lf 94562832187403) (lf 12282224791) (lf 12282224791)) (node (lf 9002857885867424759956) (lf 94565516771372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473473078771788) (lf 1026932872743518284) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8121147447) (lf 828753600833699860) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228112411) (lf 954868679756480523) (lf 4228112411) (lf 4228112411)) (node (lf 12953559227) (lf 963869282075738164) (lf 12953559227) (lf 12953559227)) (node (lf 2040023) (lf 9150621013826612281444) (lf 2040023) (lf 2040023)) (node (lf 3178765) (lf 7010528444612839030810) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1630343) (lf 3211591) (lf 8560181056392919564330) (lf 1630343)) (node (lf 12282290339) (lf 136348502524010) (lf 12282290339) (lf 12282290339)) (node (lf 55531042086981) (lf 100063075188790) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099005867797004484) (lf 936838887815544840) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 5570256915) (lf 3473785) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 8043744272225569259548) (lf 4228243495) (lf 4228243495)) (node (lf 42336231399437) (lf 1035933474928508992) (lf 42336231399437) (lf 42336231399437)) (node (lf 827469) (lf 8559964867118130970636) (lf 827469) (lf 827469))) (node (node (lf 32437539397651) (lf 94567329038380) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015642841255) (lf 8265105209906579554348) (lf 105015642841255) (lf 105015642841255)) (node (lf 5839151123) (lf 1008922871877861460) (lf 5839151123) (lf 5839151123)) (node (lf 25233924214) (lf 7674737328758622568468) (lf 25233924214) (lf 25233924214))) (node (node (lf 1297089473536073758) (lf 954875276826345483) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 35738356211743) (lf 8043735278220454035508) (lf 35738356211743) (lf 35738356211743)) (node (lf 990912328639266970) (lf 134702523695130) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211543) (lf 7674584212968361459744) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286739) (lf 3195173) (lf 7674737335355692335136) (lf 286739)) (node (lf 2885984291) (lf 1026937269984591883) (lf 2885984291) (lf 2885984291)) (node (lf 1441187619047604256) (lf 9150593965840568942644) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1761439) (lf 1044912086343319560) (lf 1761439) (lf 1761439))) (node (node (lf 112711552868493) (lf 3490133) (lf 1044946176573243466) (lf 112711552868493)) (node (lf 127555698294950) (lf 7822230220953321111580) (lf 127555698294950) (lf 127555698294950)) (node (lf 56630151028807) (lf 9150539925943575281722) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608413863) (lf 1044931877552914440) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10182981059645553156114) (lf 918820094950866972) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 106114751783085) (lf 1116978477548830748) (lf 106114751783085) (lf 106114751783085)) (node (lf 990906280989720716) (lf 1117015860944044104) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7584161841) (lf 828759097855049740) (lf 7584161841) (lf 7584161841))) (node (node (lf 15944730714125) (lf 98965107114036) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622839) (lf 7084369478396991160372) (lf 16711622839) (lf 16711622839)) (node (lf 14295916693) (lf 1026938370301657174) (lf 14295916693) (lf 14295916693)) (node (lf 1958079) (lf 7674611229068567592982) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3244337) (lf 8560226089090658467876) (lf 1597587)) (node (lf 55528894275619) (lf 1008926172358901850) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602264933595545776) (lf 1035927976699035702) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101206689) (lf 765694402843820040) (lf 15101206689) (lf 15101206689))) (node (node (lf 1302673) (lf 3490145) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 8412553052910864777244) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874311) (lf 1116994970223198266) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755045) (lf 909835981346619400) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136283269) (lf 85769020735499) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550856883) (lf 8412553061706957799468) (lf 12550856883) (lf 12550856883)) (node (lf 16040714439) (lf 963882477557563468) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 8781587004781436207116) (lf 2023603) (lf 2023603))) (node (node (lf 121506572181645) (lf 954865381221548043) (lf 121506572181645) (lf 121506572181645)) (node (lf 105016045559987) (lf 9150422829054728552500) (lf 105016045559987) (lf 105016045559987)) (node (lf 1761431) (lf 1035947768579670106) (lf 1761431) (lf 1761431)) (node (lf 3326211) (lf 6272613645666841002010) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3309887) (lf 7674737338654227218470) (lf 13221601413)) (node (lf 125905692565637) (lf 125353386180708) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624729795) (lf 9150548930943806783542) (lf 13624729795) (lf 13624729795)) (node (lf 7047258211) (lf 738678302235164680) (lf 7047258211) (lf 7047258211))) (node (node (lf 11879587985) (lf 3506545) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 85769423749148) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99740291233317385855918090) (lf 963875880890449984) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7181459531) (lf 828743704692031500) (lf 7181459531) (lf 7181459531))) (node (node (lf 7896026205551422750854) (lf 954857684640038923) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 8412634126500250615852) (lf 1499191) (lf 1499191)) (node (lf 123159329751244) (lf 1117004865827848268) (lf 123159329751244) (lf 123159329751244)) (node (lf 2040055) (lf 7674611227969055965204) (lf 2040055) (lf 2040055))) (node (node (lf 1319071) (lf 105562176880704) (lf 1319071) (lf 1319071)) (node (lf 12953559221) (lf 1035926877187407924) (lf 12953559221) (lf 12953559221)) (node (lf 136354475983060) (lf 126451354255462) (lf 136354475983060) (lf 136354475983060)) (node (lf 3162383) (lf 8781415875692177211418) (lf 3162383) (lf 3162383)))) (node (node (node (lf 145140366778374) (lf 3342663) (lf 936849889374634032) (lf 145140366778374)) (node (lf 127005875298467) (lf 136347495825419) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111747289283) (lf 8043645209526441345082) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 882796790993436680) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 963856089681149980) (lf 11879702695) (lf 11879702695)) (node (lf 5436448781) (lf 112157300195400) (lf 5436448781) (lf 5436448781)) (node (lf 62129856929895) (lf 828747003226963980) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 85232590831888008332066826) (lf 864790088797028363) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322663) (lf 8412697176895033917484) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916739) (lf 1026937270387376212) (lf 14295916739) (lf 14295916739)) (node (lf 141303956185273) (lf 8560226080294565445652) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 123705863954589) (lf 1008918476045942860) (lf 123705863954589) (lf 123705863954589)) (node (lf 11732417495893667069982) (lf 954862084565925940) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853149) (lf 134702523793446) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 828755800662294560) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 8560226086891635212320) (lf 1106053)) (node (lf 11208532131) (lf 116555749425163) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421857) (lf 9150611980239078457396) (lf 106115691421857) (lf 106115691421857)) (node (lf 23623114784) (lf 747678904554258440) (lf 23623114784) (lf 23623114784))) (node (node (lf 112711552966797) (lf 3424599) (lf 7453376422963449479230) (lf 112711552966797)) (node (lf 58827831894059) (lf 8486313007608072929308) (lf 58827831894059) (lf 58827831894059)) (node (lf 98531217821735768226848774) (lf 8412697184591615311930) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 108863999754248) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14295408787) (lf 963856091224653852) (lf 14295408787) (lf 14295408787)) (node (lf 106114751766673) (lf 7896017206044386557996) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449747535) (lf 1117018059967332424) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 882806691430170636) (lf 974947) (lf 974947))) (node (node (lf 1279038238836817932) (lf 918834384642424843) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1515701) (lf 8412535051706494795828) (lf 1515701) (lf 1515701)) (node (lf 9003002017000365523092) (lf 9150621006130030886998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105537) (lf 909828289865531414) (lf 2105537) (lf 2105537)))) (node (node (node (lf 872488965) (lf 3424565) (lf 7674638259462424887334) (lf 872488965)) (node (lf 12148056227) (lf 119854284357643) (lf 12148056227) (lf 12148056227)) (node (lf 9445602263833815416992) (lf 918834386655871030) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7181492323) (lf 891795194289242120) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433739) (lf 3359079) (lf 1433739) (lf 1433739)) (node (lf 3288703013) (lf 7822284264148849655836) (lf 3288703013) (lf 3288703013)) (node (lf 44535120437257) (lf 105560633049152) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755017) (lf 936859778536783880) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 47832447049751) (lf 1116978478555529244) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824083) (lf 8043645201829859950636) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434569) (lf 981896876067078220) (lf 62127843434569) (lf 62127843434569)) (node (lf 1108019663920054450) (lf 7305604288900155785236) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 8117414157133615939724) (lf 1026922976333217803) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105015911276699) (lf 8043645206227906461748) (lf 105015911276699) (lf 105015911276699)) (node (lf 14430134471) (lf 8486529217773582450784) (lf 14430134471) (lf 14430134471)) (node (lf 3547567) (lf 7674566195271317061658) (lf 3547567) (lf 3547567)))) (node (node (node (lf 882795696851353733) (lf 3440961) (lf 7305703380186586021930) (lf 882795696851353733)) (node (lf 30239724199971) (lf 126450951569419) (lf 30239724199971) (lf 30239724199971)) (node (lf 15235375299) (lf 1008906379203444790) (lf 15235375299) (lf 15235375299)) (node (lf 7047258149) (lf 855771894291628040) (lf 7047258149) (lf 7047258149))) (node (node (lf 1204243) (lf 3473779) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 918820093407363100) (lf 1433647) (lf 1433647)) (node (lf 120410282221763) (lf 9150566950839874437184) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355938164155175485482) (lf 7453151215494289850380) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1319063) (lf 1008900883591462956) (lf 1319063) (lf 1319063)) (node (lf 11437512784544503578662) (lf 8043735273822407524396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123159329751184) (lf 963886876006727764) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023639) (lf 891813891221798932) (lf 2023639) (lf 2023639))) (node (node (lf 12819095703) (lf 119855827861576) (lf 12819095703) (lf 12819095703)) (node (lf 12685058205) (lf 7822338320538517733428) (lf 12685058205) (lf 12685058205)) (node (lf 190221619118106) (lf 134700106678280) (lf 190221619118106) (lf 190221619118106)) (node (lf 3293455) (lf 936849887898239002) (lf 3293455) (lf 3293455)))) (node (node (node (lf 352267) (lf 3162443) (lf 8560226095687728234544) (lf 352267)) (node (lf 15637733541) (lf 7527046286976412385308) (lf 15637733541) (lf 15637733541)) (node (lf 117111747289221) (lf 102262098165818) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808365639) (lf 1044926379994693640) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 12013756563) (lf 112159246352395) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 981870488190664732) (lf 12819226795) (lf 12819226795)) (node (lf 114912724082829) (lf 1008922871206674504) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503521126143666995246) (lf 828750301761896460) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 120407060603027) (lf 918833285130780683) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925158) (lf 8412724198492798189612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 9150621005030519259220) (lf 14430134419) (lf 14430134419)) (node (lf 2105565) (lf 7674539171474529533974) (lf 2105565) (lf 2105565))) (node (node (lf 12953329821) (lf 112159515033676) (lf 12953329821) (lf 12953329821)) (node (lf 12953575607) (lf 963869283418030132) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 134705745166440) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 7305703374689027883040) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 7674638258362913259556) (lf 1597573)) (node (lf 11476983971) (lf 1008923973335646294) (lf 11476983971) (lf 11476983971)) (node (lf 106115691323553) (lf 1116991671688314932) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305041) (lf 891794094777597960) (lf 15101305041) (lf 15101305041))) (node (node (lf 253963) (lf 3391835) (lf 8560181070686570725444) (lf 253963)) (node (lf 102816082665643) (lf 8412535038512355262492) (lf 102816082665643) (lf 102816082665643)) (node (lf 963883583311200390) (lf 1008908578629353530) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266394310) (lf 130854232637448) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12147990677) (lf 1008892087498440732) (lf 12147990677) (lf 12147990677)) (node (lf 3691421747) (lf 810742498443296812) (lf 3691421747) (lf 3691421747)) (node (lf 14027448523) (lf 7517061192) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 1044936278015803404) (lf 811059) (lf 811059))) (node (node (lf 86322065875085) (lf 1008906378532012043) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711688377) (lf 7084387492795500675124) (lf 16711688377) (lf 16711688377)) (node (lf 1540295949585891398) (lf 8412724223781565628506) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3162371) (lf 7674701301061115166742) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 909828290939273254) (lf 1409392645)) (node (lf 12148121765) (lf 123154362876000) (lf 12148121765) (lf 12148121765)) (node (lf 5033746499) (lf 8412670160794827784246) (lf 5033746499) (lf 5033746499)) (node (lf 7181459491) (lf 720660604922314760) (lf 7181459491) (lf 7181459491))) (node (node (lf 1695879) (lf 3309929) (lf 1695879) (lf 1695879)) (node (lf 103915728511147) (lf 864776897476165660) (lf 103915728511147) (lf 103915728511147)) (node (lf 12101532526851584983048) (lf 8265096213702441074752) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 66528037642313) (lf 1071984262045827080) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10256777044239291965446) (lf 819749699509993516) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 169328347856916) (lf 9150449846254446313516) (lf 169328347856916) (lf 169328347856916)) (node (lf 62128917192781) (lf 1008918473831350348) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007221) (lf 7674566191972782178324) (lf 2007221) (lf 2007221))) (node (node (lf 2214846491) (lf 1116994970222805003) (lf 2214846491) (lf 2214846491)) (node (lf 855787295844221082) (lf 864790092018352180) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711868629) (lf 123152819372128) (lf 16711868629) (lf 16711868629)) (node (lf 3227913) (lf 7305658335394219212826) (lf 3227913) (lf 3227913)))) (node (node (node (lf 319495) (lf 3457347) (lf 1044936280029069354) (lf 319495)) (node (lf 10847144907794593103878) (lf 1117019160485757030) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734143692867) (lf 1026920778115612726) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108474425541) (lf 936836688792256520) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 5570207763) (lf 3375481) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 8412670146501176623132) (lf 7449485359) (lf 7449485359)) (node (lf 981897982089117834) (lf 8486529200181396406336) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 876589) (lf 5903633720499123699724) (lf 876589) (lf 876589))) (node (node (lf 1515669) (lf 94565113888779) (lf 1515669) (lf 1515669)) (node (lf 101717107957927) (lf 954857686116761644) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107603027) (lf 8486484175180238897236) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 7674701299961603538964) (lf 16577650871) (lf 16577650871))) (node (node (lf 35736342749213) (lf 126453166161992) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356244535) (lf 8486421107193269551156) (lf 35738356244535) (lf 35738356244535)) (node (lf 14698569931) (lf 1103489670777962516) (lf 14698569931) (lf 14698569931)) (node (lf 3227925) (lf 8560181047596826542106) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1400971) (lf 3457357) (lf 909834889216999492) (lf 1400971)) (node (lf 12416589989) (lf 8412490002516081475612) (lf 12416589989) (lf 12416589989)) (node (lf 954875284410613892) (lf 918836585679126586) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108202919607636519910162470) (lf 891806189405683720) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 29139004465171) (lf 9060614155) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040583343) (lf 1008892085552283676) (lf 16040583343) (lf 16040583343)) (node (lf 121510062301381) (lf 116555749425224) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911055) (lf 8781370831999322030092) (lf 16040911055) (lf 16040911055))) (node (node (lf 6862900449933387776138) (lf 963869282075574283) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653868811560468630) (lf 1026915280154820652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 8265123247394833252438) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 7674566193072293806102) (lf 1810621) (lf 1810621))) (node (node (lf 123708011454621) (lf 1117004866834595916) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325103) (lf 8412697181293080428596) (lf 12819325103) (lf 12819325103)) (node (lf 1843419) (lf 693631310173929480) (lf 1843419) (lf 1843419)) (node (lf 3490077) (lf 936849888300892192) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p33635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4406347e1918e1f8290ec70b0a89486e20481e2a43301dc8dc521790ca1eea90ac0650d1e1292909c00323fb016c03451f9887e47e28cbd197015145ce170917290cf219c43cc8ef10f11f3e03f82ed018d137604084dc80db016c05487cf11da1eec036800523e5466602d91fc90d302a48cc813a8fa702a43e787d311da23743dd886923fb47f424944df8102137a908c06505de031a907c4b70a8548361a99180a4170d4c8dc5209806e0222903d1bb104d481628c87a6a403144c02d843f2401480e02d9201896212528ffc8810a8947f6003806a8fb31f6405451fb80b604ea8fcc6d509a147de8dd88828f4f12cc02d87a6a3eb1f3c05451f3a2ee097a469c8f111a61c8a8f8c62f0aad47ae02d91eaa3df46ec417406fa31a01ba8f6c05b00dd47ae01d8068a3d30b6c8c051e780b6463a8e4c05b23914796204830aa303016c8d288a7103e097400780052301469602d87c30fda46928cbd19704c5478e3f487f4a30b005405491850f4520a64538828a30f01fc8c351e1818a155a437c85110dd205e40b80a88fa31f44054410b8072016c0c5806b0fba042a8efd1d5082147768de81e2a3b746ec3e551d981c204e214cc0770531210e4788842a3af016c0e081e302721fa440351b180f6032c16391b0a3ab238c42b47ad8f5a22123d5c8a70f5545b6054916d00d51ed63da888ea3a7156430b489f91e2227a429c7e9104d2106429884091c7239447147d78fae02a2444c8f111114746190833ea39f0e341bb51cda2a60cf28e5c3210679472625c803d00d9471e41d885d11d61d9a3eec7dd11de1ef28e2c32123870ea442088f311be1d928e0c525018d46de19091b6904723b441151bf80ee02a48cb91729037237440d51bd900e46ee46e87bea367017c8d951b980ba02a48cc8140a36f0cf489b83a8a36b23cc420482da2a61d92412c825105a0c228d9c03900d145568aa87648f9323bc3e4516fa2de0c228d8c04d013146be4778824a32f465c40d51a980be46a28c9c1bf031a02a404388178f9e23b43e347b1856a0c223d6c0a90f621f623d0c817103e1e843d687bb10da464a8d6c7d301511e9e05487cf0fa61e843d387bb10d2464e8c9806ca357237443451a98426097a8d3c0e12329469603480030271468e042830723431f24416c8ef1059467e040919d8a3e031a8cdd199015146568ca80a88fd323743f451998fd2465e46e87d2a32b1f54877813890631eb44185193800e12523f2c8ed0fc9464602e803b231f01a48c6c0a922db45b43dd47f7918e1fda8bed17d102d462e0e28138a31323b440b47f391de1fca8c3c219055121964768864a30b23bc3e85183900607920c1c07d03051fae3f588c71039460609c806922ff1f948bec8ed0f7545ee47787dca2eb01fc8ba50e5810243928bcc7ad103d230647888c0a2ef207c05487ad0fad45d617b82a6830f01f40c35173842609720c3c0f1030d45c6183916f815220ac8b6c8ed0f9d45ae36c8b8ca2d301f40c3483f8a821afc88547b78f6e20fa89bd1371081459e11082230e6d44561e985fb222945962a08614a2c716148b0c88f0ece1ed63da88e8a2bf05241bd515d811a143a8adc7430d6e1d8a8acc1690325455e44783210f6a20e419f5129a25221028aac33f22a7238441ac8f110694536470876691271cfc8a647b391c61ecc42b840a8f73224c3dc88df0ecd45462ae8584a29f1d24248859ea29b0c9c1a3514b8e420cfa8a4d0e90065451e0f08616a28b222c2c25143915e1ed442c840ca283157c2ea48538f72214c206513f881a0d64429883d91e620f289ec88911e222aa89dc1e1081944e62b185d4a2670f248994837906e10343d98856a26f23cc4195133872e44ca89ac31f067d44ce39e8329024e0d1a46ac8d50e4544c63fe888b91ca222a44ec89d11e61fe2897c74f0f2144b6443912b91e62272894c8f311bd449e39188a111ca2352892c59f110e448e4798892a2430efc1e083350549447e88c8736a23b1ff488dc8e5106d4466016802f0c95445e11382f9054944560fd808d036d444e1e98780a2230bdc151510f85ea0a92886c5f708ea141a885c763221318542acc8e311ca22b22a7c54f01661562333c73b0ccd441e3c98772a20b15742c15103843608641e15101877e0f0c03f821905ee0a92313c44f0c4d43fe0408527089e137a87ec73f07260f3c1a250fb8612205c476882aa1f30f2c1e150f78a5a07642dd8610909723b442550f58f2e43ce1e88780a1e321ac877c8c70fd51a0e341868d0e6d43b61e48329068943ae05c80bf006543a610d821d0e6d439e0338527093d439629484dea1c72e341e58cb0a1c314c406350df8be6142a86ec52321b7073c30850d98be6143a639c0ad0176082259fcb3f079631ca86bc62921ab148c2ab50d381820822868c0cf0635189e040852709b1187e313861f0f01433e39f82470cd9432604084492191433629090cb80ce111c25050c989e6147c26c50c784a208f401950c58bf60f643c050c38bf61e02860c2f9054d42fe10f82a2916b23c445a50bd8be61e0285dc69b215942e63a28766a16f03e40c050b58e8e1d9a859c56f0ae200ca858c7670e360cf2857d0af0dbe091c60e50af8486091c58f43a7864a0f7c1d350ad843e0bd413850ab8ac6174a6a1c53d0a82350a854c4910979) (ReplayFast.packedGroup 6 0x4aec2af914511414b5e45588ad1112238c2c287190ecd4b56322864300654b4e2c2858301fa116c0dd850f03ba14cc30d52d18e761e02967c3cb0f014b368ea840c83fb07f40f780c6a59704b41a54a5b820e065a52bca5b0db2295a964d1b50ff14b1e19083aca58b0c4c21752c38f1a0efa960c07500e64afe0f08194a57b44e445088e30ecd4aee2af85d8a573017c43691ab22f24ade8d6800b04bd4ad603c851b11614ace03d80c9018d44562fd911507a6031c03d81b6a5631dfc28352af8bda179a956c447093d4aae33e885f9172217a954c04f01354a9e26e84df08924362937c0d124dd4a9621f84b325354a8e29681cb0b6e42dc2f081fd0c2148860e780d124410fae16e840907d54a8616e84090fae213c1f5529f8bea06ea94ec03d095a4a6e24a9299a42e01aa94bc5e90be6060400d809aa38b0744078817ea16f178485b51b78e0e19c437c48c38812070c034463983920d4c09c4561a38a0b84109805b00ee00e48d980d90f761ef43cf9189104645ec8b991a9053a1d2c1a883530c7246dc1d48111108a158446152958cca1202949c04309da0222412c2ad041e20923d5c7ab04bd4a460d48780a51f00ec03546918d221a5c39b528d85921e02229c5f90f01114622984510e6d4a2e8be825ea51318bc2a7528786a603648b987eb0271109e21584270f014a1629084a0a507105418d5281850a3ae293fc20d23d645f412e527d8e561dca93dc3270689424628b85152122421434484a0a4f306340f14425884a1e0293bc037096e13b493ac06b23b6021a939c2e5235949c60628550a4df18a4104526d8f2e1e42935c1db080949a62fb8780858f032c163831aa4cf0bc40ed9222a1c3076c8705191841e0a6c8c88230a4cb10ec249526381d2053a930c1e5010e1f24402525fa3e6120a92ec37106d21cda222c44510bd438617f90e08fbf1f7c3e547238abe1c8a92dd1bd03c94966296849ea4af13b40435255869e1012929c03723f94946290849ea49f14842a8524d85961e0220ec41d0f01492e2d5849ea30722c48c151ff916247fa391c8490e4549263108556a48f062409852458f0e1e028f1c13b23c605ba3d4c10d0fc21ea2921c447094d4906155809ca47f0e8c202523da1d2094a91dd1bb00d548e63d78832a46f0314202523585fe48ce29780c6904b0b64412829aa46345cc3f5918aa45f1b84118522d8cca120a914c89911a148963f2918aa4130e8c2038404a40b465c3e55203a37647b28fdc1bf031600e403451f9888e120a8fad17f23f947ce226844b0e6d47a61558098a3cb47f48bf918aa38b0b6401d82ad041e0a6c8d1c827232f46ec8fe51919022209a479c041056a23ca1bec5b3093d0dd61ba872f06f923ce03991a2902f01cc40b48f180be47ca477c05f232d23b63a391c491cb01e490247a180c21e8246ec1c12321236e16e91e491b301e48fc410b81b6042a46bc1c1245123560339224919b07048fd48cb838247a2464c5152405231e039920880d7016c035416d80ea05b212ec05f04b902260398088853701dc14d416f80ea05ba0b8c07502e112560308494810b01cc04244cd80f21332249c061092512660308498892f018424b426180be0982132c05f04c9098e02f8262828301740a0413b80ba04ea09ec05d027904fe02e813e8273017409c44cb80f2132a267c079099d021e0398086853b01dc14e44d180f21342461c8e511a9225e47288968ff723c43fd47a591ba1e9245ec8dd1179204646e88108fbf23743ef48b191da47d23cfc8ed0f3d21de47688c290bb23b443b485b90ba216a424c85d109120ee42e883a9003217440048af916222ba451c8b1114522664588898911f22c44474875916221d23ffc8b10ffd111646684449173233445c487f919a21fa439c8cd10e51ebe47987ae916f23cc45b485190a2232a442c8511109229e45388c8917f229c45f4815914e2052404c8c710111e8e47787a290c723bc431480f91de203a391c8db0e45234646c872290bf235c39147af91a21c8a222c85f088900563d780148f531ea400a47a58f4a00523d1c7a300291e7e3cf801480d3016c034517380be45ca8c5c0e100ba462a90ac1bf245947762909214a22f01fc88b510f80fe443a888c07f2221441e39c9106a1af034486b44d98102136204ec07b013919a639d866886931cfc1a4434b8e7e0d2a85dc0652175136e04084da84e3019413842a980fe0aa2151c07f05450a9603f82a4854f01fc15350bf80fe42fa250c0670941053e031814e813701ec04d409980f60262336c73b0cd919ae39d866a8b2f1cf42cb43478e7e0d1a1a6c73f06990d1639f83448ee71ce43b950b780fa42da0c0c07d030105fe03e817e830b01f40c244a380ce128a252c0670949127e033849ea1db1cfc87650e7889e439a856c065215901a68ee8068a45b01d406d818b02d91efe280855283671efc46e882f060e1b9418541b183661dfc0d8522b87aa0b328ecc2dd08120c1a8bbc1c700be0d4c8ec50dd8c524372253c067094d213e453884e886b1ddc3bf842e885b10d43bc842c90fb214443e47f191da1fc240fd17704c91eae00a87ab103d48a606c8138a44f01f40ea9222a183050c07d47d580fe430212fc05f04bd02a63ea80a8a44b034c29080c6a447034c910c523018d205e40b8088a43f)) (q (ReplayFast.packedGroup 6 0x12c425b907ca53b1eec4328492a4af1d4c1c5925684b747ac3dd825b11611fae21d929c828309943f58140a6230f6498854138bde05e40da5411906a0cfaa07c33f223622b23eec10d0fba47f2a06c3d72185502e1f983c708655026032806307fa0cbc1bf5407849a501697b834493bb172c1d089dca807019c03293ff8c821a924eec0bf0e9e02b40128017220e4ffc2ab89dd28031b2424149dd9d36019c84380bf017a420425686c713ba19e43819094a7ff02fc05680650aae41029fec7492452453a9fdc55d229e4fe630a912311514fde05f80ad0aad46663e0886b096246621f5c1c307d54fd68bf813ea7e70b6c47847a18f42097a89fc1c5038e44fa9f8c7310e6a08a29f7c32f27db0f2c1df53eb841a4fa6174825ea7cf48ec44150eba1d612829f2c52f09414f8e7f584b11fd94f8622484d8a7bf033c20f862504114f763ac8790a7b71e94413829aa7b3026404e93d7879a430a9eac07700ea3a041dc8e4aa7a715d49e8c4570e6d4f3e05680ab0892014c01953cd8bc6189a9e5c21f05494f260e48140a78f0714070818b23c54f169668768a787068498153c18dba30e29dfcd4d0dd62e226a5c6dd1a954ef636e8d2aa53f0f640db929f01d645a29ddc6dd15ad28a62e28a28a773352c3738dc4a74b14ac22b84da94531d1451485ff1b0928a63a28747189a1c6c38c93b907ba100420183fd0c0628a451380c71926366436e8d31274a0ea49dbd3b7108d4ee63a287410e8636545148a270f2a1e4430286030e02031c6cc86dd1a6215346cc85d10dbe2dac04792a721bd4e962a685d102d22bbc04692a727494c4e1e39312a76f228c2ea53b5913a06529d9c3c70f014ec63a18762a1e71e74879539b8e321c6c9cd531b870a4c6a9d7c39d24ad4eb6196811b06954ea61ec809705a14e962f9854d011a142a9c2ce6b207612b481e528b8ea2495e3cd8772a0b71244843496b92d6240a532c07b00fe0934169496b80f601fc189823f059d250611f834c927f4a2c0354903928224fc2e6890312d524fe481893f12d729944b54a25879e0d124a9c5ed13ed24fe49f89530b8e28924b3c9670a11254e36f85c712a53cd60219256927f166405c80b5127e18424b3c0b90156155a49fc96713ee4ea449f89f7817202ac040807b2709259e2f693a90bda24fa4b0c205086d2546468888f0b05252e2fd850a927f1bac4fb490392ce0e6c49f890312a20c943a3894a92ab3cec79a818d1d9d252e040807f0ece23849d2894b12aa234c4b086cf0da2416a4aac08100fa156c2af92af12a9240e481893ea757238441a91d092074eac03d807d275a240c1e9812103714eb69c9895502d242d4470889f0b8244e44a953ab8bee4ea69d2894aa74f471c19f53a58dba25829d1c3d300f601f42fa81ff036d4e86355866893ef1b7c4fb539f8abe16129c9c08100fa17ac9c9539d9072223c8a8539b8b0a4e6619f9397907622429cac07b00fe0b429c9c56d0bcd4e4603d807f05a529c653586d914e14e1e1ea9386a71f0f4403d807f271129963728a7092cf259c3728a64a54b1464952538d80fe01ec3bf9388a717259c53286e512c1259e36c86df12cd4e2618982d094a7294c37086db14c9294e52586d914a54e1e11f82d28f6f1d1c1ac87670f6e23aa972c73f25c94e162ab850aa70700dc0359381a3b6231a9bfc07b00fa17d40fc81b6a6fb1ed42c2537b804e02d42d7814ea61b0f4498653798efe10da4a0c9410dca26f29bbd17f02711c76027809c8e2f1c5c38e859e857720d415d8342a6eb089411387368eeb1de43ba83350e6e089c1e15373913e4dc6455861690cf01dc16c87d689a3146421f849910ce13429b7c05f041a1e7a9b6c51b087e19e424c536b82460d329b4c0cb058202729b3c1d3077205fa9b2c0cf039b07340635363819e4d860e780c6a6bf14bc252535d8a42154a15ec2ed057a08641514857881a215442b883511c642c29adc6bd0d72346a9acc6b30d6e1abc68a535780aa497a9aad2cd21694d4e94c8492a6a303440648ed8892f14542589299092d4d3e01b934d89ca021a3fbc7990f011f363fb87cd010d4d2e0e280e102d94d261788404a68f47dc2a2534590b622929a1c6d50df54d0603f82f7018d4cfe07b83b70c0e45a299ec0d901c23b0a99dc0f722d14ce63d187bca66f00e48fe486980ba21a2903d20705314cd6157933384260a62998c05500654cbe323932d8eba1cda995c31707a2023c168532985b2083c156829aa64f14743388494a64b02248d0830886171c2c185532383a203c40a753218b564c7e29684a4a5fb149c97e531d8b563cc28cdc1c1233604fa98dc32707ae0d1a98cc1d307720bdc20251118772444298bc5bd08fd4c5688d8856a6270fc419783bca62317ec04b81baa61f077430b530d862610da985c23f06894c260938395068d4c1e3cd8780a60b17c43c0530381d605fa980c55d032e44c42c252ff88b6160a97ec44f0941121604b82d488fb11f400f8484a5f7033404e52f9809e13ec224847ea5ef1ccc33552f586520f0a979c56d0b2d4bc6126834aa5df0e541a652ed82f206e2975c75f06f14ba639886690cce0154225847ea5cf08e401952e5879e1e02971c32706914b8623a866aa5bf211488d91d0a5bb1d7c0a48378a5b722ac30a52d98c8a00ca8a2c07500f2) (ReplayFast.packedGroup 6 0x3e647ff9081212616b42d281c1090624cc326865f20461cdc01d91eb041a1eec3de87e5101e233409f823301c20d3c1a9833b1fae0ce41db907a9267009400b922c921f019c9fb90868fbf02ec010801703424f0c1e48130845b276c033806500c600940108017004608bc1168df31d2e40f47ca84bb282a42243ef8f570b26173c0ae84830b3216b42d28ffb0c9a197c33281c10e6e408401d91eb041a1eec3de87e5101e233409f823301c20d3c1a9833b1faa0ce41db90788fbf08b4033822f1d2e50540318f9500ca40f429a853b0a82276c05d80fd007203643ef87bb0f7a1f0c3f287c922f620c431c9079121e3c64499816327be06740c48fd5021a07142bf813b0b32173a499c06300ce3e5407e8065207a02b402c801720da0b6c18482ab013a026427d908500f222c40e28163033a3f52487c0671d2e00e405d8023010e231c0c48191031e0aac7fd8fd522224f7c82c82af20d91f7e03393371d2d08b611785350a7602fc05d806700c60964513815f0fbe3cc401c8611045a174400880db1eea178c4ba8fa48fbf289c4ed85410a7608bc12c815f0b9e058425d85350a6602fc05d80670fbe38747b48f3d0b2218442e8890f1266004400180e11e6e178c7b28975899625268cb887a9267019c79e893323d60a0c7a149338ba2070403280671e9201643dd87e50fe218e40b78f5d1e6e1e3c2f18f6b1eca0ba495a4925806e4814043490f8e7a019c0c481e1121e3b540c68f370bc6142c4fc490f815a005c04c90f5139d1f7e06c822c8fbb06443ef422d84b200e451389db0a8214ec117815f0b9e1cf42bf8161097614cc05f80bb0c2215b42f58597045a27e423a87dd124a1e0404184fb0f2e4abc5368933284205943b481e111c21fec0ca47dd807206243ee422d8bd61cf42bf80590ef239344ff89e911ee1da43a288e111be23a441a9123115e167c2b2890f03120f641e683d7021a25244d689750fb6472c116879e921f02ec05680670042005c04d890f125a185c0bf81e12766270a726c56d0bd6165c056801708ea393449284fb01320f2ca12492580ce142c2f18925125b24b47d9818f1df124b60c8818b1de1249649286db125939361e694250bc613ec0d84a598e421c6c2cf4a4f8fca04e2513c59904b212dc11785350a82019c0318025002e057c2e08a270906293a513ca270b3212dc0338063149f38747d08161007203645279008944f166425d806700c6289c7d48f6902c200e406c8a4f2021289e2cc806700ca018c0b08a271f0e3fac7a4803901b2293e8fa88cc946b14149464a2782c2199432f873b0c9a019c03180210046285498e8f7b1f0200e42d685a5041a47ac39b87bb0f7a1f0c3f8880f106208cc19d8a271f3a0d7419c83a3076e48547ba4a2780ce018c46d82851f21285639d864d0b32019c50a8a27055628d403387bb0f7a1f94407813b0006003c06c82311e85289e0338a270f7628d68f593371e85289e033805900461f9409d813f00120364070835311623cdc7ae82e122223d3250ac1610176019c0e481c5038240147d985ad0b4a4cfc39b48ff86a60b9c8cd42598a8214ec117806711fe019473880631c6e14d44ed80bf01760164012815f02c2387c72d80d90382289c2cc85cf0c2217442b685eb0b2e28548ca91ad0fa21f641a8835310f22144751878f1d6a1bec37e863704b24ff42b287a5099600fc7578e0b09f6136a50ac06500ce28547384a2780ce018c71b81c101b201947388869142b0ba41738eb50f1e3a8a4d1c0970a1d08be2a089db095e12a4536876911c222241178a15220a160c2af8a350c0e289a3d4c06302c508be52c8f610a7615044fc85f70afe29644ed8a6d0962018c2e0815f02c2289c3d4847507360e5c142838d2842263c4d1822f1c620c7c3db84091c5108be2a089db071a268c1cd9421091229b4257876911d6216c4708835096201941178e5106a610323d4c0bf0176165c2b68610845f150447f8059149e0e6c1cb838d2842263c4d181e1063e04d419f833d008a08bc3d44e23949e1ba44b14a5993b6150453684af0ed2238444484b10a6a3a7471e815f1c46036472684af00ca12c473b8e3d11fe019c2e08161144e398424881c114b23afc3aa86a705ce50aa726c4a90a6a14ec2a089db0b9e28542cc85831c9a157c51a542b8f1e3a9a726c4af0962057c7118e3d1c9a05847304e4d8382174406c93c7027639343f385e310f250a475c4ebf80ca39dc02c91950fb20d4c4288ea70dfa1e3c75f5429887e132aa13c0bb004206049eb9168a84b17b405d8021255e142c0d1817ea80320d419e53aba7561da2709cdff1c2a37ec0c68e129bff37fc700818f1c7d37fe0c8818b1bfd3d8625884a91d2a164c355854113b629b43b488e9115e018c98781628fbf021c3ef810c93bb01cc03c88f71c0e13ec74c49db93ba506c3b889db0b96019c01280171ec23a5ca0094149ec3009400b84b109523d82a11d4151d2d50864e48541139d276ea0d86c913b5507e0338e97095e3a72a0ec0671c4612bc70f513da27a162a94dc013000a4a6a71ec06700c638f42578e369cc3019c73084af1cb5506e1d091078e9e441aa09c3cd2825506601e806b08d6218c3de54178aba453a7b0d4011d2938760338e1d096212dc7b04e1d80ce387c2548e1c93b7276c37089e2a82b))) (q (q (ReplayFast.packedGroup 6 0x19c7588599042a03f405f80bb13b608b430885cf148e15b42f587450b2e116c52186bf0ec621d425f44b580ce396472f84a91cb512ae03384ab1d523ac425a8eb2895712ac75684a91d753afe2548e749c1338342548e089d0f3a1c2548e8c9d5f019c032875b0d4939ee0318e35095238ea255c4af095538961a988ca9c43496c8fe4e1f8f7647f270ec2b50111386e320866688530a148394425885210923d6c7ad0a8d386614a83a68f6b1ed43b44e17817600848b48e15879a06026f0c7b50b05377e16d88b110d21eec9094dd7842623c2536c2e1235127762f9847e8fbf391c353c3cb02fd18d63a38441905a44d2119c025002e1cf439d8482842b11043108215088208cc31a86a7017a02b403280630c4a18743118a6d02be17247358e331bb239543c087df1c8603844ee82e105ce0b6c73d8e931d0a0afc94149dd89523a54012801708fe13844ee80651cd63a744998e65041a018c71981c10a2a21a424888f094db08541198a6c947705e419783be8d4f12bc53646359bc208ce2208215046612dc22d862100ce18d2119c441042a1a9c033806500c6016401280170c42189430e86231476057c2e48dd709061cec3c087df0466421c7cc8fd7208212cc03a80e1212624cc811803b041a47ac3dd87e50f3e12244664233804a005c241864d00ce01940318021096212ec7ca9089207a07044999021007608348f587bd0f82203c404823303ca0cec9234dd7a82a420251fd1c723a128ee033815f14173ffc2588ffa935b4024258900a8e2f188484044418d4e276c5238717088228f424886b70e86287c3b188e11112282c25685c11359282e10a815f0d4e276c5238441147a1adc3a1876311c2222438b821527ee3a6c2548e950b2626b62c58a0a88830854353871708821b146ef44418882276c523815f1bae3a72220c0bf015a12c4259844102be155c8494441804a005c4d68593088126b625880bf015a019c2ab863582be26b2260c45b0d561cf447088e710e63ad42608737063a290c51f88d30a7a18d44f68475147527e64fc87688e2f378410a8717017e02b4033815f282a155c4d64e1187b2255a6f0c21500ce057c74b4dd78d7e290a38bc6a7042a1c5c2c989db004a005c24188fb00ce0194031805902be173c0ae8e97207a3e542cc8ffb097607048448933204247ac3dd86c50fca290c51e813f0a6e096a38bc21527ee1c5a52fc8e1106a44d238bc06702be421a10ac6a700ce08542218f6714be1c5c4f68a158a7a290a38bc6a7042a019c70f84431ece12ec7b48f570ee2297c52388fb096e38740328f4900b228542e08475143e1c5c51d4a1580ce387c25d8f690ee238740318f3100ca3d2401280170b9e24cc241865f142a14dc5214a5f842a019c70f84431ece12ec7b48e1d1bc2018c79880651e921a9c0568025002e189430e86231e7a07042e4893309063d0c3c0864d007608348f587bd0f82203c4048233046207940f3833b0556062420383db01323b540c682b31e6e0ecc7a649f991c227a6444858a8e2f1d143b188e111be22d489187170b3e19742b285670076083499c91ea8b87172423f44438c424fda10ac0bf015a085425884b3088649247b74443842a110c9fb84b113f23d62221c215095a27a425886a7015a01940318025002e18847998f4b1ec6189430e86231e7e07042e4893309063d143c0864d007608348f587bd0f82203c4048233046207940f3833b05560624203809907b63b640c682b31e720ecc7a744418d8a120a10ac2150882170c4ed4441842a02fc05685c50882507475744418d4e08542e28a4711f616640328e1700c6384470c80590d564fdc710851502c238540e088ff0882386c3c78e24888319e417491ad235612640088443088246e41aa835114431d8c3d788de842b386410a81611c2908560328e1700c638440338025002e085431085cd0b92388470e941d095e12a4241865f14be389433c8a210eaa1aa252fc0630c42388470e85c9283a009400b8483095212bc28a85cd1c22297c24886c51441297e0328e1700c6384402c88f911fe1e3c70d4a2194be2844510859b0b3a161c40fc7b50ec508560318e110382019470b8dd70d4e02fc05d806700b2276c47d8a1f0c22291c2e784910b361674246856d0bd628f42cb875527ee3884a0e84af0ec6238475a87370d520c743c788d31c3608541738353103d3ad632f8ddf94761b6c51f46a7817e02b4309822d0d4e377c757c5571c41393643591ab21de46b4004813a9bbf184c6ef44ab89563aaa6efc6a7017e02b42ab8dde9beb19043344df38e7e503243ac87511d1377e1168a6d82be3a6a4ffc0752325243e173920c8d4f1a9c0af890e8d4f08b405f80ad13fe1a9c25985571edd289e41a83428d4f08b405f80ad00ce289a351c6a70e561a8a4ffc22d017e02b403389ff144f155c7b349ff921e08b49fb89f993f20a0c7a249f993f201947a582db041a018c79981611e7e07048f5920d0f763d7c8c4878f04be19e47b849f9850a3d4a4f4c025002e1cf439d84831bbd270e76281c11d81243e11680bf015a243c2ab8f58921f057448789db0b9e164c4e149cf939e12e42569088939f41f425990829387019c11693f7135b421c4bac4ad2101243e116806500c600940108017004616642e0890f095a12cc9fb8df52082) (ReplayFast.packedGroup 6 0x2940e081c31f2a3e1c7d38f91096e12ec29b91b31f423ea43dd87bd0f821f143b8918922f6203c404888503d215842bf810d001e037412e87b70b92291a2b0c06300ce01947c38025002e24cc23f84831f021384326820d0a8e0c141184355897e085401c806700ca018c2b09087209e3e9c06c83552365158625f8215007214dc71044c78afe0432222c1df097e085401c806700c6111429b84c71c6e3e52263c4450a6e12fc25d81df042a00e471b84c68a6f184c11644c780ce018c1428fa8888b077c22184bf042a019c843806300ce3e9c0e080d9007247f41aace210f761ef430987e522f6233408685990afe0e842e742cb8382036401c87bb0f7a1f043f2917b1012233408681e50b3215fc30989db0b9d077e22184bf042a02ec056806700ca018c0108017031206440c581df209e3e9c7948fdd038202640bf82ab07460b2c8d882c1205241948f5820d05c2481a165c021017605fc1d1806300ce3e9c032904f122e46cc90687bb2132208c9b3933320c9077e10a8191031212fc03380ad00ca018c02c8017096e12ec47682cb1f2a3e1c7718fa11f52026c04c84fb05560a147d28f91122e01e428991b30f761f0c458883103be0c1a165c021031202ec10a84bf096e12ec476817f03220b2c03380ad00ca005c1aa903d1e0a4124828809b01320a1427d9035209a01e4289844505860ee480e904705ba2372222c28505060b321aac1c1042a03640c48021097e12dc25d88ed0316064401c806700b214dc78c8f2b050a3c4448b91b3119648343dd87bd06aa0d4479187e526ce233478580770ac23acc4588565098e18f42224937804a005c2f689258b2211fa29bc0bb004206041658443097e085407e80ad00c6005c04d80990a6e46c416081630976019c49b8e4709f60a14492902b20ce01e44ab4e47897612dc0338285213d24de28985e3124b019c14290a48a6f14dc05d80211227178c0c04537922e02b400b809b017600840c085ed038205fc033850704661e0449289130a6a14dc3118a42924b01dc03c90630772483484b491780ce008416d82e705c241c49b390569227070401c8059231d23b60c5818900ce02b4032806300b2005c4968fbf1faa3dd47ec8fdf0136070427d8fdb050a01e42898fd323660b6c8c642cb888612fc10a8067015a0194031801711da244c4928189031624dc25b8917125a3efc7ec809b013213ec16282cb1fb63f247dc80790a263dd44abc2e111b924de0338f290d4e3f72492c44311da184c25f82150072019c03189251c6e3e9a492c4bf042a23b422189130c2600e40338063096e245c8fe87c1101207940e081bf1ee9245e0338025002e385c35385e31e4e437c2e14913888623b425f821501fa02ec0128021002e020c0c88913079a06c48b485e321be245c25b85c30322019c84e84e51249245e03380631c8e3e9a489c5c90b8a17344898917126e15743dcc7450f72167a476c443097e085401c80bd0176019c03287a91cb623b4041819112ae38dc116904f1fba0e6c1c691fd23ca1eec1a987f1213248fc9a54985845a247a476c4430f52396c25f8215007202f405d806700ca018c02c91fd0f761f043f287f1101239c4476904f1f4e3f7446b818b269647ec8bb834f0746101c202909891db12fc10a803923fa1eec3f8806700c612ec116839b072e0e341d089c9130a2674523831f11da3dd43db81bf01b6062c1ef816c91db00e48fe87bb0fca02b40338065002e03640e08e210312062c04c8fbf079618e447689b49ce3110c3d48e5b042a019c4ab892d1e52070411681e49cb712fc03380650d4e255c0e08e5b1e523c1425d8f2b050a3c44465834f07360ec416d920d1e450ec605e80bb076210123d4c21501fa1ea272dc21503221a9c4ab81c1097e00e405d806700ca008471b822d209e391c0bf83b30762419484c82e12419391e0328067209e070405e80bb00460f341ec83d305464194170920d2302495484c4e37838238824abc21500ce018c7ca8fa71dc608b44ab46a7817602b4010801703461a9c04c4957817a019c03180230322247c1e683d90546255c7c682af05663e4413f8f809c1700e48cb4ddba3b646ca3efc2e905c241a225fc067042a3a5c25f81611cb639c4309806700c638dc0e080d902761fa44038ddb017602b40f287df031206440c58e0b1c8e4a5c73fc6230f0139c603380631c6e085474b84bf02c2396c0e080d902761fa440393f71d6208b40f281890322382c03380631c6e070406c813b0fda20c487780651ce202b402c801701320aac7998e7f1e620b042a085371d1223ec16d80a89e67019c0318e370382036409d87e9100e1f9c8d780651ce202ec010807705c2084c43482990a6a0e8c0f2817f0316391a798c0ad002e0264155806500ce39c41608e8905b60c22778c191010d0b0e056801705860262759c07704261e8a756c03f010d3a8e01f818f0219277601280170be2277225fc067097e3a5c0b08ead0c3a3a8a756c795097d3a8e10a80671d2e12fc3098e5b0fbe376c3c047df80ce018c71b81c101b2019473880bd017601643ef81e5100e20143f487f311ae18e41a78ea3082610141d183b1242a391a3efc0670322382c05d80ad00ce008400b818903161f7c04c4ea98322498225fc0bf015a155c25f4e598cce21d63988596897f)) (q (ReplayFast.packedGroup 6 0x3c1a1d7c85702190b2e08882150072077c0b083af102a0b2c20791fd096212b4032904b0072036405f80bb0f761ef43f2885d22f6233426385990912123427084fb0c22414c2e884ca881f12b4258803900b21ea4465840f23fa10a420780590f5212c401c80d90f761ef43f2917b119a131c24484fb050a41d480f807926dd103e25984b1095a00e406c8059214640bc8fe820d0f761ef420787e509f62334853848900f21e8a465c0590f5212c4259828304fe41da3d4c1c101b246cc16d87bb23761f948c488cd0922123495b42cb896212cc3d482cb05063cb2165c03905951ea625984b100720364032805911da232c82a87a9205d23b625880651e123c048f587bb0fca4624466863909223c949f5878f1e5d232e3b8803901b206448fe87bb0f7a1f948bd88cd021a166442bc57f0b9d0b2e8fe819105951ea603987a8902b12b425884b300720364033806500b226b47f69017102a3bec03982831fce1ea610687a923d6122499c4815902a0a0c7f3481580ca3fb401c8059041a103c27d901300f210fc99c91b28f53083403991eb0f761f948c4936f0276122c051825e875f18742e48613095a12c42598161075e1ea440a82852145205625884b3015a019400b828520aa405c40a818903223cb497c809904fe429c160902f00f214644ab906a902b070401c8e208fc7280c2488a108f7f25f4248898c8f5300e40568065004a005c7fc907720e640dc0e084831266193480f91eb041a38843de81890322203c78991e904610ebe1cd8613096612c401c816101b201948fe87bb0fca0ebc82a90171bf218e40e088cb1c42188c3c0909b069e062c1d88fe0875f17142e48161050600e48fe87bb23121f9406c80650f5208cc1d747a9896212b4825900b204e0b6c3d443af81b200e48fe87bb0fca1ef43e491890c2612c40338065004a005c23f848309c2197c1d793e303823884778862303163c243c086a71f810ebe25882db0c72188c3c087bf075e0d3c465927f1fcd1efe2589007204a1ea6466820d0922097a1d7c0bd0176009401084050bfe1e341d787178afa1cda159c8af0c3508be208861b115e21620efc7a903be04441598e9b09523a54a0f80651cd6019c0318625045e1c5c4ce83750f1e1e3474f837b0cf21ccc3548a3c8e2f018c71980651cd6019c1a98e930f1e1e3474f8679147a3ad43544565807e01cc06c81c11de21f2c3e387e90f4a22c412b8138897f1fa409d445d817e02b43df441f8c5e1542207c0ad004a005c240809d098e193415587e3102a08c2161c025002e141449241df842a00e48fe8111096612c410a8039017e02f4056806700ca018c02c80230f7a1f240ef89cf20863e6c84987a90c5e03642a884e109e614048478f1f087e022475982ab054a417a0efc7bb0fca1ef408884b1042a019403181df0f520acc7cc904101b218e483d82c30c4a085408884b100c63e6406c823322f61f2401c80bb004a008400b841f08fe131c2bf85911e3a04347518189081d107e05d802109c213e427d8f1d010e06240c7840f98e63f5c211840e8587085408884b100c63e6406c806520821ef48bd87bb007201640128017211a01e421f936f1d66408c82e89330cca15fc2c88481021a0624161850a85670acc3d441df822212c42568717022212b425893f72101044605f80ad00ce12fc0ef845d0222505420f4111897e019c22e81df017e02b408890890976107e8f89086881f4ecc0bf411183be1894088430b8d92173a088c45d00ce077c0318f950566421c3558065207a276c1168a4702220c2c1ee835306ea2672185c06720da077483c841f1392103c8ea8768822312fc10a806300ce11747ca803903be0acc843822d13b6291c06c8065207a077418082db23661eec3de87c3050e1f948bd8831045624cc31c857f20f2044442b878f0616422a263c0ad004a005c04d847f0312131a2b0c2b5010911760b081de86ab0c1420842b3817e02b48f841df897e085403381df1ff60d547fb82b30aca0b242b0845d00ce37ac05f80ad0976403c30f85508ac3019c2b0456580ce02b400b809d0ac3158422ec28520210ace03380631ef603640328feb0072016401280171df201cc1598e0b0f96021c270827f1fca47ac10687bd0f4645ec22e810d201215fc23f42b380ce3be40318f7b00ca3fac01c8189125a0acc80284458392243a159c021017605fc1d1806726ce3fc422282b304fe3f92222c06500ce3fac10982e123460a621aac21500ce018c0ef8f7b01b201947f58ffb097e02ec01091b305b61eec41187e50c7240141aa8189088a3be4496936702fe3fc41d19334888b085425f81df00ce3fec1aa818900ca3fac8d987c310621ef440782db007202b400b809901360aac18484452022158625d84b9201e1404804444580ca019c7f5844505063f92222c2ab041a48ba1aac06700c63dec06c80fd00ca3fac8d987bb0fca18e480287bd101e45ec3e48039021a15fc1aa900f088a402425c846108be40440438ef905063f949b7807911ee13dc806444580ce009400b847f09c214040438ef886ab01940338feb017a02b40128017004614cc25b84bb135a4044499847f09063f94270864d041a021c1188ef905560ab428280991fe20a8c88883cd0369077e10a84bf0072019c03280630886077c22283550146) (q (ReplayFast.packedGroup 6 0x39841d78079087e24cc14284911c9e394c022820d05b61eaa00ac4ab004a005c11685c908fe138410a811103be0b2c21480bb0a66277428585cd0b8a184c25785150466036425a84890b360054050810500f201d4724862310ad04160e0851500b21c443d640a1842a04440ef82cb095610a405d81c1095e145406c8059014201e42468815232a21e40f381e506a6132c0c5840b268a1752050d2811d150056088821501b2077c16584ab085202ec28a84af045a17142e68025002e172423f84b50b36167424481c113ba184c119845b00b2028417382db09821fbc40588d703ca095c00a810502060e5c4bc44c18222138430984af0a2a22142a384c10db2299a260c76311c223ac444885b0dca102c2c1894d21e6271225ac1c10c26016447c8a2b096a04ea116c111042a077c16584ab085202ec257851502c2036402c822d0b3217042e383af038214dc09d88fb148e12d63f488ff10d2201c16d81e708871ecc3b443af8a2a036402c8e5d1cc201e421f8933050a393c7298045041a0b6c00a886910de07249b68e570f1e398a116c111042a077c16584ab085202ec1d7822d084b12ac0ef8161059608540888429017639843b885cf0b1a12bc50f8a47092216742cd8763147a1d5426043af842a04440ef82cb095610a405d8537143e12442ce859b13b6173c50a8111042a077c16584ab085202ec257853713b6291c3b188eb10b6238444f88430b1a164451e88fb0382145406c8059084a110c3d68711075d110e4ed8a470ec60b6c17484b51d221a1c2604425842a04440ef82cb095610a405d853713da23ec257816101b203f402c8301075e1d5421289852622170a212c2e105ce062c1d585d5136a28bca0485e7050a0e6c75393191d050ebe0e08515102a46540f38353081502ee0b08025002e0ebc24184810afe17242e084e1084a1f742218eb71cbe070421f851900f2036405d8e8d050a09fc75d8e670cea0114106936f11e21f6c17382e1021a3a9447b8e808177070421f851900f202fc05d805905b6123443c882909951f760328e7508ba380a212c017004a120427084830afe0364032803f084a1f747284425802e009424084e1017e02b402c85650aae397a1d7c16101b2019402c8025002e1094039803f08863adc73a8e5f0a3210fc0e081910aca138423f857f0b92172c08683af0fb61f943cf825711ad159601f807301b207042b28ef0884b110c21248298ba21842212c16101b2019475b8e751cbe383428c843f038223f4746842502761fbc43784990cea0a1475d442582c2397c0e080651cea005c2cc842513b6232c2e78ea508ea4da49438e80884b0b0c0b08e5f0382019473a8233017a02ec01186230f0210941648829071a0a8c2028e81250e3a9247ec2c303823adc28c807900ca39d411980d900b20b6c3d18815232a16641a783531d4a232c309879503ca079c0c584070f020ec472548cb858608cc05f80bb0c22276c2e787870b1a179c42bc6a70f0110a621488ca89f314ec50a4429895610a416581df02c2085406c811100ca016427084fb09f223f442b89171cea397c0e081911d5a15963e587c90fd2123409d80a70912159248bc215007e0b2c0ef8161050a39840e085371d51215e16581df10ae044247ec07310af383425782851c1d13e625584fb08520b2c0888025002e13e40398e0d095e14dc70788fb0b92171424188f909221b1447e44f9895613ec27c84e108520b2c0ef81610222085407e80bb0042245c72f8e531c0214547308857038a38fc2f18e170376060242bc03f00ca394416d8059102e0ad442b4917895613ec27084290596077c0b0821501b2044405d806500b200840e088f51c1a380c702853705b620540f28189122637fa47ac1c10596085406c811100ca016401f81911d5a3aa43e48537091a39d416d8e8c885313cc21448cb817e009426d48578506393a414c77d0ef202b400b83cb27b11ea631085508f47070443444ab888612aa25ac0651d1e0b6c73b448d8fce12343e844ab82220b2c3d187a91d0e0b6c0ef8161096a070410a80d900b212ac414853703ce20541cd88f490531e8c16d8161096a070406c80bb004220a431c83530fda1fa4427880707d6078c1d18189031605fc72548299d56011c21d8161096a1e8c752839b0382036402c88f5102a078c47b88571d023acc3e844ab85961ea40888e8703be058425a84090956145442b8ea489570b2c3d481111d0e077c0b084b50812101c4658e090f460b6c0e08215017602b402c8021002e12ac25485371d42245c0f281890316026472282ab02fe4d9c1d18e7d04260a644148866922f070406c8059100e20543f4807700ea235c73e8e4511db0d3c98c44ab82c212d420487a305b612ac3b881c101b201647558ea50876011c47688150fa23acc74088f703ca184c1d748f7804206240c593671c9523b620380bd01764f541c68404875f036443488b10b321f6c1d748cb82220b2c3d187a91d0e0b6c0ef8161096a070410a80d900b201cc01f8191102a07940f1853708123aac752843b10ae22c42b287db08c2043242bc51d0f1e3af240ac80710061fa4458848d891a04ea3d4c2cb03be110c14284aa8f47019475f8e6e8b8702f4056839b0635131e39d90f2885302fc0568025002e170c2a842cb88860b2a207c07300f2) (ReplayFast.packedGroup 6 0xaa401884de9c7b1b646bd4e3b8d664ec271cc31f247244d271bc3791c6b074407881809c631d9c717c8e1106a222447e4e2da72e1612715c45b0cd538a606885569c4f08ac710d1cd0ed138769e984de9c2f07840cc49dd8d922772708c6c31c3526d618989b49c1f1b6c60a4e0d944e2382704c1071c11382e2bb87369c13078489a8e05a62a1042701c41123aa1d9264fc55d193d22a689588a89c031c943c04c178aba305a6ffd1610b1537f636c8ca69bf31ce49834deb8c3615643b44de5a58e44dc8e54ddb8db233126e3c4910cf5351623291049a3b127c3544d17995a1b846524d118dc232b267cc0bd0065327e0838c1698e71b1433449cf8db6273a4c2c98519d1305e3a2916294bf297c85a4a6788f22996127866a948f2c3c0838d7c9487446c89a4a3d88f2143a517c6d9193d28ae36c8bee943f1b646ce4a158db2333a508c2430cd5280e36c8bbe93db0e241ba49dd848619b24e7c6d91b99272617c918705a927161218668936b090c16a490b802a242a4d6c6e11af1268e0f08192933b2494585497d92fa33a24c6c21f05ea0aa24c2c6e119c125f636d8ce292f303ac0984957924a23ea4a6c6db0db2338a49bc1cb041124ce18a82d4924b1b6436d8b04923f1b6436d8dba922f1b6c57d48ff8db21b6c6b848fda296161247dcb030dc22c2a47ccdd50dc2372a47bcc170db6307a47ac8f518261b6460a48f58dc21b6c60e48d98bea4a7a46bc0552529232e28e91b6884b1d14212488180823872357c6af26b5215e1789364902b146446c41e98a2607a2408c1d51225202e01f8ef08fdf17ec4d147e3879e4c223eec1cf24dd15863cb85608fb70f5453247bf823e4c6a3d9c1d5216d1eb63c9912e8f570bd485f47a18d4e26da356c67909191a9e03a8077258d1a1e29882f9018d170e29685ab2559159636485648b3b0cbc1bb45918d8e441a2b2c39d220d15861fb93dc8a8f1f4c000800d26a514de3ab926c8a071ccc35244f98e6a0dea260c039118512d615691d8895714ac17c8702891b4a6c3d0448b80a204c2244c45d09121b8c3708d44891311746e486e71a99117636c86dd0db6351a214cb5f0dca35e2212c55d0b450ece35d86b50d7e371a1d8cbcd19f2041c56443af8d5a1aec35c8d1c8597345c9ac8d1085870834173825c84af1cdc8f982338c9200ca10ac44724a107a621e84e30995077e34493e48353087c887411187aa501a050c21704e101660fb83d30f2e10c200bc67927d10056031801503be0444050801700b205847144059817e02b42ab84b100c605847bf401783520284031801503be044410a806503d200e4258801709c201649fb8f891dca376c7784059802e0164161850304ad016605f80ad0aae12b411984b30962018c032805904ae3e247d684fb050a1e047d58f9300f2146416d91b30f7622c40e187871f3d005e25984b10072018c05f80ad00ca009400b855104ae3e247d684810c9a19941428f831f2608348f587bd0f92203c165823124823b9212cc5fb037507a600a80630142077c9fb8e3b1c7a14dc1428e310e22290a0d4c0a1002a044405f80ad0352116c25685571cf506a60ef80a102c2018c00a8111042a02fc05e80ad00ca016401182591c5a38a40f48e35035238ec2a8845d09c213cc6fe8e39007e064428c843f1de21f1c3f8885d0996174470b8e2701b606fc8c9816d05c20e8c1548e2e8353005403180651c5a077c08882150a2a38f429b82831c56011410682851c620b6c1d78dfd0d4e06a471383d90316247a1d7c537042a064415a8e11130909660b08063007212c425993f71f5a0a0c7c18f7f23d61eec3de87c904b2462403180651f12083416d825f09160b2c77286a71eee01d406d936e859706442b0423380c608cc6f240a18c42018c00a82cb1c76077c088825701420852182c7cb102208c20d4c1e9015a018c02c80170d4e027404c8e2709f606a406d8e391c5210fc0df918483d302f4031802300ee01cc03a8e2f1bfa389c16283b30545028671e861300c6009400b81610b921714714848308fe24cc32684e11c5602841428e308143018c0328e2d041a011428a82db03d2462405083ae83d3018c0328e2d041a011405680170f8e200c40688811de208c42a38dfd05560c1404c818903d10ebe02c918904be19bc24887e311f21e7c1cb81010f7d0b2e088801504ae018c0ef8215017a01940128017004600e425884b31f5a3e242e48483126619347c1820d23d61ef4407823105560a147c982ad054a3e3a12cc2851f25095e0318e7b095a12c47d1422d8bee165a082c19d013502ee2af85828143122c12f4015842a077c0888025002e058416584ab046610a405d8015010602843bb89dd0b2224dc23f94270bf637fc4c240a1842a04440ef8161059610a425580bb002a028404180730a660a1411685c909f223d4082422d804a005c285847e820b085408881df059612ac21480bb0b92170412c8424814312bc03280591cc239dc75c84e50ac90056088821503be0b2c2558429017612bc28a8065002a39cc7018e770a6e01e405082851cd10286161806502c2394405082dd05be39b43c78e788143070411980d900ca016440a919503ce07941a784070812062c7368e410762491200ac2150222077c16584ab085202ec0b080d900b208b42e480151cba))))) (q (q (q (ReplayFast.packedGroup 6 0x11848824f6987124b7243fc87f11193d4e3a3916101753c068848766962b2c547804eaf836a06e4064809c9bc30074018847e969b4074880866893af1cec320932c804b00947bd498f969a3da24c0c6450c863f82012cfa913ae1e1c2fd8ff9004a181c81383cd203a27dc39d8de10d56199c71d845b08e23abc4c0898e9bc3275c3c385fb1ff200943039027079a40744fb873b1ea6116c23889811bc13d4e01283cd203a19ac880831d1fd9275e4eb86ab1ea63ea24ebc7870bf63fe40128607204e0f3480e89f70cce11c44eb4f538f0e3fe401285fb0c0e409c1e6901d13ee1cec7a9866b08b611c48154f538456440418e8e209c770f3480e86670cd211c48818fe0817b11c433540258bf627dc7cf8ff90eae1cec0bc9027004a116c23880bd0f0e3d4c4eb89811f52263e2c1888f11d2378435586691c7608e44c78fe09303156c2af8e9113020cd24ebcfa908b61cec81586ab0cd208ac11c8fe1002a40a42af89d69ea71b14a018f530cd140ae6f0855b0abe3a4419a801513ad1e1e3ba842988521b6436f8b60817b0f343998645017a1e1c1de50298b062244447883b11d242c2012c179204e17ec4fb8ff90e7600948028fe10c8615d43358e91063a199c3558fa91fdb08ac7108fec947b17ec0498a3ca04f17ec00f809308f23a02812c6d919f937866f08768a03f1ed42c3501d8e6619147b150179b4a157c6b550119b46403e36c8da0a0170cd41de40bd817a3f82804cd690db2359a803c07d00523d8a7a9c2391fc102fe0688f52804b02b405f80250aae141a802c645047219aa7fcc5cf0eeb3ee43ba4ff78a7e15045e14e699cd244e27f8c52909b91dd62fc87749fdb42bc36c86e5163902f605e82a49c7738ec7f5c6bf179d2f2e5e586bf18193f9e1418162877f0efc1e0807f06693f9603e807f07813f861e68335006605d47b14fdf8166184219ac335066e00ca7b2c07d00f606e23bacf650ada4e4c0bc85970bce046409587751ef533e61e083bf00fe1cbc67c4fdd87e610c27b2c5f91eca3f6e09085969ecb3dec39a8731079a4b847b291009d033a042864f718a3e137a7b2c56f0bf23d9426f910d0a1a03342ab4f658bf201f439892e1017e3d9428680931ee133e63cb83f322420f043c1c2f90f211dd60bc83cd1f3e135c3c187870eea33e48904fd9818a18427e9c3bd222e1cda7e0c7350e5a0ff41bc4f6580fa17e409085970e624b842b8856f09be147c7b292e69f7f112426d4fb988ea3dee7bd86dd0dbe1b645a94fb380ba469a7d6c53f0a76347a5b8cb711f5736c436f8b7296e31b645b84fa99eee1b7c8b54fa78db234e27d2c6df0db22c9a7d1c6e516493d3e0908f4e9e271d747894f6f9f3a3dba796c6671e5a19b25a6c6df0dba2d327d0c6a50d4214bc24f4f9f8e764f5a7cec6df0db22dea7cdc1650bb13e4e36387729f231b1c9454f8f865e0ff41df4f8d865e0ff41de4f8990aa10427c3cce90dca2cea7c1c6e516153e0636491069ef74efc37186e516a13dde6ea86e51715344e7bb86b90d7e344a7bbcdc90d7a347a5b8c6e516e13dd67ba86e10dca2dfa7bacdc90dd22e22743ce8706853dc611c90b29edf2de43728dbe9ed7012c04c4f699a7e1bac5bc4f678eba192439b4f658bee024c23b850e9ec70f0c1df82f70549380e0f08e029ec3191411c86689ebf0e342ce4c358dba30d27aec75d04ad2d562b18b549eaf0cbc1e24f2586023c926c3c55d1b0d3d4e2fd915c9e9f07dc0dd4f4d88ca160a7a5c05509053d2618f88d322991676136859c9e8b00b41524f43a732162a79fc75307160dda79cc4910d6e3ce43b348b7916e237a79cc8e7117219ea799c31f0e961eba798c66d0cd211e496c4f2f9e5e3cc43748d6e9e631b7c797cb5b0db62d7a796c73322013cae3ae837a9c5b1574716913494ff29fc794c6db1e5129fe53f8b029d633ac485a4f298dd22a0a53fc6df14fd3c9e041819896ef1b7c5bb4f119e222c743748c129e4b07742084f23871e1dca789c26d239d3c4636d86df16313c2e18f833c9e1311549e84b158dbe1b7458a4f07878e0cbc1f883be8b3b1d742ce4f0581fa38c2780cb1d0dd62f8277dc1071c613afe18f8ebe9de31b7436d8d269dcb0c041664e31a73638c269ec6dd0db634f275bceb719c13afe115833c9d7b147c26d4ebb81060b5275cd14b0b113ade3738cb89d6b113c29384da9d67090c1664eb1863e4732756ca170db2284a755c6d912693aa652d92c90d4d3a9e36c8a509d4b041c8a24ea394c61b6c5284ea1820e4c02748c7570e6d3a3e28f85569d1b474419f831f18453a2e70687669d1305d40dc47058e0a102a743d1530ed13a0e35c86bd159d3a0626f851f0a1d39f608b90c08ab3185c2ac87629cf700bc26f46bb8d721aec6904e798dc233a273bc3d11bf139d673a86db0db2345273acd1f0dc2344a739c1e11ce3150430d49cf939e23e2737c1e11cdb0f7c9aa49e18db200544f04e3f8182030c71f4e69913e4b6a733c165258d398e2af8e61812e0f6472fce450ed1397636d8daa9cb738f46be4e578db236d2723c3d9012e26d2012c0251c8d1fde39c87f69ca715d40194e518dc236c2727d1df0ecd392e36d8dac9c9307ac0634e47817e137a722c5fb11c223a444488af25a5288631b87431441390636c8d62844f089c10c86689c7f) (ReplayFast.packedGroup 6 0x1512999c05504a549f61cc824726660d143bc927d0cd14cce3998668a62b0e5c98a532da12e00cc08a8346a63b0f241a5531b8c8e12743525315848e3d8486786690692113402981150065115e39885e708ae3fe2985c52909b1217e42f867a87030f3c1c0927aa33b015488441cb839601f4068919ca52306ac948516d80b645b2984c68f21951fce01c80db031605bc3f9806aa60f01fc17a80c6a60b146421f8492884703c440844178846105c3c052d3a5a62152438c88910e14c063cb93b2a5cf4e748e852e5a3a642e296dc6ab05194b0e3978179079a4b0a96cc3df2541159e06c85670b414b4e42192a0a59b041c89a52bd8bde444a95bd1ed1cd54a8619083a88b3f15742cf51bd83c646f40354df98bde37e294fd1d322b54a6e083858aa52f08ac743529586421eba946ce6b0cf23a5a945c5eb0f014a1e9be8762a5070c941ef8356a50321d433549b587a226d28ccc51523313f763cb8fdc91b3025c46c507187ae41c2890c3c92241096e02f825aa32b01748ca513f837e44fa93fc1c32541424628990909c9b0174726526f838242fa936c4b724c300f40354f89903a1f048fe800504bd38168cc84b121de2334008800326a50aee70291d085730ae415d8f88861f0c5c18780c6a4b70fcc219831719f14916323849ea473090c6fa523387aa4c2a612c7550e021e425cdc22b05260b3a315c5cd18d248cc3ca862b0b9217146208c3118961d1491c88e1106a319c5cd86e5164a491430f92cf07b230945519247820e4742922c73b0dc231725cdcc6717361cfc3728b2524830f543c0523f80a611fa919d2330c02312c3a285c9188230c42ae923f11c248e291fc889113e48fc2ff8c510176174c22d84610986141c61b523f8be6160c2308c36a4731d8c35f8c66a467173463451c181a2470288ed11d23a148be3c882f90f060f0407b8180a45b081c8ef5213a59a1d92906cc37240f1b8c63351fb8f2a4c128f8c42f23d30bcc9b151df87f60fe40634fdd878e3f728ecd1d91baa1b8c6a751d98db21b746a851d585aa0b4c18782a8a39b01ec040850ca38f052c1bd51b786f209d41bf509b8b6a426a8d9c14306f546c6396872f01f515de23a8666828b0cd4019811302ea15dc0a251ab8c8246a63ae826d1f41469e32184730ccd468e33686690c8611fa8cdc1b12646058a8cbc6450472099c1988228a3271ccc3958378a31b191411c918584ce08a28bbc16105191fce3f987bc8d331a6439b50a7866a429a8b5c5f902423d92853c5f92166429c01951638c8a08ec3344227844e0aa28b0c1cb22d1457e0bb8113037145760198175077d05160a280fa969b1d7c5a64b358dba2cd28a6c2ad0815452e239856f0b2d451637586df1971382e3ad8e0aa26f01f403f83c2a2130204884512f87ae047c0fa81baa06f02bc81b512186520d1a887c1d322d144262248032a17f036409d50b785ee0aa2858c45509b120de41b833ca09314b42504a0b941639526c3d0491b0e3592853c119079a428e0ba80fb02ae06d284fc75d0b6a1cda84ec4af09763a5a84dc75f1c15425e195832d006516d619890968b5316d42d48736a13305140b15097866600ca847c5230aa1377e02f8ddea11714ec30d5085a75a0d2c1958032833b06740788162a0fb1d7c2bb83330e6d41de3af915ea0eb025c4a5507382920dd2838c11f069941ae19c87368a8f01842a3506781da03bc39b4e4983ea392246cc5fb0a1907f60fe80c701162362832cbe30a762f4a831c3d9012e090c169505fa1be4a9c26990e4a0af4c8c0da50558a0e0272829c26706f5414622384a28d631ac46e9504f8abe15746c2504d8f3a4b92825cf750689371e3778dc696ab157c5aa50498abe158c6ac478387fe1e0c1de502b8a9a152c063501f8d9e397a80ec75b0e6e08ce3238232a00f11bc2cb4fe1873610c27c8c6e11ac53dd611b824500652e0e5c186df1b953d8e37486e10db62e227a4c6e90db62e2a72fc7471e912dde817883291a31d3418f88d094c32ddc6dc49f992ba18424edc39d1f21008e01189819eea1b6436f86db1701258e23280ba92bb14c43d647878a5218423bac52b1e12137a3b7c067246515d6355941a82531144253402380461e1a012cb1d0dca3072011c57502f2008c01289db2056008e7bd857502f20f34194910121da3d8c01187751f3e04a43b78fa88eeb0f342ba8179203a1d84012832922023d8c0118f7b079a0ca41a580fd025219ac355845b13f115d63ba842916e215d47bd8f9f0f263ea22bac9630aea25743728a608aeb157c4b183cd1ef63e7c3c980250652401c813873b025226043558e5f220208f40b28fe1208e15d47cecd990dca2da24b1c77508522dc44b18f9c9cbf0ca41a5866b01fa407a4b1c3cd1ef63e7c3c980250652401c8138fa90db21b7c4b1812913021aac72f9101023e0d2a72fc3cd12c6157c194873b02ca05d48238b6b0aea431c1a5819f1cbd411e3a292bca05740ac58a50378186154281ac5310c213a463aa87908aeb15d47484b4d8aea1cda094c3cd06522d340ba8129200e2604333866908e2431a817d12b0ba904a60948251069540ae19d902a919f22bc467502b804a40a6364941a9e5b0e843b94e3b8d924eba4edc9db0d9217ec1e68f2d08f227dc71d501f88b6407a67cc3f319f13fe629484da9fdb)) (q (ReplayFast.packedGroup 6 0x19bc11587bb0f86462445f85b71d921a6c3478edd1db612ec38386c1255a19622dbc20f05c2097a1b7d17d00d5088e6fd803b019e3b140698ed901620704a4f8ec90446144c28a85b71dae3b541389353069e16649fa91fc844737ec0698ed9019e3b14a4f8ec9038200ec03b80b3016237749478ed5044609c41a791fd11ba1eec17187e51da204fc1b3836f0b3204a2947c0cf1d8a37ec0e0807700b6034c76c84b1251e1eec8dd88b12916129e172949c844737ec0698ed9019e3b14a4f8ec90442088c01880b31bba51ac25345b79bba144c28a8ed71daa16dc9a9549f80ee070417088dd121e145ca4eced129371e3c76e520985b20ab48f79209053152661dc898ca92f3b3c13a8ec6a92b003c12f54938962188476c54918746523e0c4817ea91b070c16e88b0a91701dc17191aca913029428a85130a2e3b5476b8edd01024d4c8f487011d994cc68f99330a90f01946ee91eb23fa3b1c01a8217007a00cc8f98ed2a90b4d446fd947f251d520e01d92a4a903003c12e547f896237eaa3ec2ad061111562948454a8f70d847675479a1ce3b526ebc0771bad51de76593191d8543fe6fd8fbf85d212c43564eb59da621462798fbe8def178c87f41558ce629b441088510dee1b5476b815521fd1bde384867305b61bda0aac1bd02aa14cc75a93511d8a06fca3b4eb58a4e019c33993411d9629b48c487bb1d6a13cc76991c91bf5055676c86f91daa055487f54778bc63b0a0aac3010d5609542f18ec3037e07147628ec102aa0a3a036ced90cde0b6c49f89df060201b428a85171daa3b7403387011d8a03548708ed11c4a3b042dd90e6927f0004005893e8e0319bc033869b0d123b2476d82db13be1c049108ed91bf612ec4629475a8063b5a462c0790a2601b23c2d1ed1bf5071e0de8ddd0f1e3b440e381c91d863b042f1842301e245a43c293d6917b056476046f98e160b7ca3a83090ce2145445e88c50df122f638582df28ea0c2433884af117a1ba436054758ce20b7c3858515105621dc37e48cb9d9a0b7c25886ad1d92232ca39c2751d9d232e76694731db612c416f85151d8e00ec03587bb0f8a21dc44288cb0dba4872a39c2df09621ab4764947184fa3b3a0acc1591d9d51be33c843b0a3a1262a36d2df254106ee1ec808b037525561828954a8d716c42d387368b6f16dc2dc9166a1f30f2c87c4cc7998e2b0c0838bc0a8d316d497553e78bf6141a7b6d3e71eda139c76c53e789da138c76b4813a7ce4cd23f0c7e11025519e0258130a8cb014c098533589c64cd29a1c2e52685518e4348e4d0022124a87cd0f903a60ef291cc0f702fd3d9600e8031090529c60f0915894bb04b47b249df94a64e2c53886ab14ba2794359923913bd297653886ab0d6e1afc91c8a5c9ecb0f5c2fc8f64a8c3091c639545f810201fc03e83c1078a1dfc39a85e6a25342d489483a6a70f01ec03f9386a8bb17dc23a91cca8b708ac63954598bea39faa2bc08100f6142aa2ac07b00fe1de4169496ba5ea25aaa29c72f0e661a7a538c57514e1514611582cea89f0e6c03d807d27460f4c0fb81b70eee10dc189802312054e2603f807d065e43e279bd44f271124b64968f36a89f0fcc1898902a89b02dc05a89030809140e39785028cb33b1c32c8ed2a89701fc03e83fd1ead51263c98f22a88f06340f254458b26120a352c75d0d494e2603d807f288a240c1e89388a88b01fc03e9440a58b0f4496246a584da1a943998376a88701fc03e83cb078151061e383c0a87f188486a52f580fe01f41e492f4a87b4bf4942850aa87700c40178338a87308fc83848758bee11d443a92e0a55f00bc2bc936f255d50de0909310a86b0f2ca1982a1201550ce019817d077d299623d8a64a8630b4c065809aa85f191411d92e0a8030eec39b47278e761c9c39287390d9609ec3544bc784aa19f245acbf90a822f1a32ec8b528021c7c32e542d8bc6436a130c20d04c120b63a3882d1e1550ae0b48ba0a42f485c98254278dc2355a6aac6d91aa933de67b8107158d509604782d4a8431404954541f84e20a1aa0ec1c9217d484e3a39212a81b1b6c6bd5409870e0dda8f8c3f312ba1eb41e3879723e1501e1dd87b31fa547c68f88fdc9dcb0f7c1d3840b05263b92229c73d07b2114aa01c5ab21cd115622a85df09bd4fde3cb83d107ee4b122cec3fd0b394fae9ba82a4a137426c01951e98a6247a2791c7531e453d762da8f5c9b8f1ad46e3432386460cfa479c40905ba23ca8f7d1ef23d539f62b6832f02fa39f2945c73d25154f7e93387aca2171d1488553d38bd217d40c042d18efe0b42892d1050aba4492182d3df060a4f4a9f4c5f90b2d4f8e1c1927aa7c301fc17c91c0a7bf06449e946ad8a3a1ab29ecc5310e054f5617c82a89e7b14842524f379daa3cf40c68f36a7a73bdc0c58eee860b063c7d8404180820ad41828880891f018424788b0810b00dc04253d181c204ea9e1c3d3036d4efe9ba82a2a76314a42f193e0a75f17440c053998cca4cca8f7d1ef060d4df621f8519092903d607a814e9f7f147c7df43a9864a0ea29b7c1d502fd3bb603b80751dd94d963319332a6b700c4017833923e54d6632086c30cd14d4e293844f094d4d16006801311e11be637286df0df131ce3208c7286b7017402f835aa67f049c1a65339a63616d483b53358a26) (q (ReplayFast.packedGroup 6 0x23bc342c0a91d8600bc03c8ed706c314a41b040f981523b0c01780c501f201e4265ced706c3178c26f40f9800e3b240ac8ec100ba125c8d6881b01f23b7417c91731d9503e69258ed5092e19e41314007800e0bd476582fd1dba01dc24b82ef1d9a0564760805d05f63b440e487d910fa0d844588803018a035c0de80f91d8a102443481c90b3222fc308436181523b0c9258ed50ba2178c40a8ed681f3001c17a8ecb00ee125c0ac8ec100ba0bec76881c90fb221f417e8edd018a02a4761924b1daa03e42cc86250d3e436c76b85d1102903e600381591d820bec76881c905ea3b2c03b8360800f02a476180f901ee0564760849701ae00b46ee800709963b7434c837d04e20d3c8dc8547839252da265c4cb1bf6492c76a82791195001e6fd924b1daa05647608599099602a4761849701ae00b42a38007038207247628ed10c4a1a7c76b878f01523b0c07c80f7005a37743c687370d0a45f413846859dba492c76a84cb005a1a1476d947b0df2520c766469f8a5250b22a3d24b1daa12c40548ec3005e06f403c80011dae01ac29485e309b21f1430884e1110a184c2a1400780ba46543ec91e7069e21bc00382710cde2322265c0a91d86492c76a81591d82017424b802f0042009c0de8ed92442148c76281c11bf6151c2cc86210c2217442f18ed700f210fc3e888b123ce21e43dd803d0076132ca5c8ed31d8e138446b8eda8a8f02a4761924b1daa0564760849701ae21a42a38079095a3b5c76985e321910d8624b836086fb02a4761802f005a01dc03c8ecb1dae14ac154817d09bd0d8606b886882e34ae49a28498815305c41b08edd01523b240ac8ec1038a01d49258ed5092e035c0108027037a0bcc1be80c701a63b6428a94c723290df61b0946a82e3056476080a91d9205c41a9837c82e33b340b8837d9da20d84a4d417182e202a476493cb24963b540ac8ec10042009c0de85110a2a031c9a88dfb1c4a3b120b8c3611dba02a476481591d8207149258ed5092e035c01780c505fe0be47688ecb06a60e94a5e93cb02e214642e884df1dad0d869258ed50a3a02a476481591d82071403a805d092e1f5c8bc801706fa37ea054c69f06c2056476081c500ea492c76a849701523b74767827d1db637ec33887a6a363148c3108610815301d40ac8ec1038a125c02e869f06c202a487780d7005a0bf4138834f02710d869258ed502b23b040108027005a06f4288851d0a2a3b7476c82fd2382488c13880c706c237ea34fc16502b2492c8d894710d3d46c63c791b1293d4f2e0ac8ec100ea071406b8497232946c60b2924b1daa05640108027037a1aac34f82fd2362144428a80c71db24d4406993cb1d8946c633781591d82071403a924b1daa125c3d38dfa8d3f46c4a29869f0e6203eaa63c353296d5316385949aa98700f440985451dae13849e6524b8a5a00bc9255309a6123b6aa60c06b000a0972a5fc2791d9152f63fa881b04261a761a9825c8d2b1a5434e8736a97709dc76354b99bf612cc8f654839daa09c4139866f04f63b1c6fd94831db5125ea5c84971dba0b7ca5044978a6252e416b8021004e00b40de80c729760aa47658703092e525aa5dc02705ae0084a5c802f0036377419a94bb0e061a663498698a97700bc013802100360cd4a5c80f90f1e4fb40d483c4a9733b24a4ec2e905ce5272a5bc78f1da14ab62cc92ad1da951ae2988edca51f097c8c487bb23d50fbe28b851d0a363b6476a8ed7010223521b0cec503820d3c0558ecd037a035476783611da24a3c20483ef109a46ec13a946aa91f070406b8003267a523c03454b5839201743dd800911620b9c16e94a11d9152ce337869b11923b52a58c03b1c9b09cc76344939c9a124aa57c4b7295b170c76954ab910a150aa54c4a924c906f60de8dfaa94f00f48c7548ba6ea0aa20ded48b1d9206f40ec81db1d8252964878ed0a9474bf476b54758a3a146ca3a8ed4a917076ca4581cf1d89528613c8ecca93f51c476d548b84f203049e5cecd23df37ec768840905ba51cc76391ef05560ab49e58ecaa8d747ac763427984f23b3a9f9d2ad1da5387e478837d9162001470f415580ce277c063934105f60bc47658ec91d9a01dc109837d02aa4fca111c2e51dba0b64766849704454fd625980a705ae01944ef843f27ea19bc856827101423b2c0168ec705b200ec766806b0f762194249859903ae3b0411190e083af075c0a753f5a54a00eca4b528f85ba0bac7668edd01a614949085235827207040b08ec4a2fb0e3476746c18a2610f42664659850a3b3a2dbc4b909b712842238ed286fb277c33a86731daa48d476e42659dba1c2c28b866f05ae03142cc837d1d8201740e481411d920bd47658867114e1bf20a0c1c900ba0d4c0a091ad2372206c0078264828300240058140893b0bec87f8ec886fb12741be44a78382070c760836d1da1125e6fd820f04561a6c76a868b1db619bc059803b096601ac95287bb0f7a1f0c76b8497101e20c476682d9055a08c418486590e26112476c84f309b5125e0698ed9092e145428b8ed50d363b7224bc0cf1d8a034c76c803b0cde01dc2db8ed5092e166436082e3094d22fe30981e68d83016c46e88b11d8206fc0e18ec31da20db499145b7819e3b140698ed9016600ec03b869b0d1e3b7476d82e5097623740358ec10b76) (ReplayFast.packedGroup 6 0x3b546fd81410cde4334769803d1292018c76a8521028219bc25084391e7a09ac76b8edd037a019c14c806f26823b2c36a806d099a138492785bb0c52270a0b5c1c11d8905061358ed71dba018c76a8521037a019c14c806f26823b2c36a80651d92084c036801305b6001c5368819235e21e414e83a30aa6138426785d102d6050214cc26b1dae01e413f801300ca3b2416d826b1dae01e46fd805b00da018c76a866f219a529c769427f80da004c0328ec905b637ec02d8e1e80df3b440e1806e84d7018ca018ed480db51d476e81591d8202940318ed50026170c2d58ed300da3b64010870126bd01b66fd803d014a018c76a801300ca3b2428984b700d63b5c3dd806d26a501be86b8ec480c7018ca1f8ed880c7121c00980651d920b6c6fd81bd1f7e0e9425885151dba1234337826b1d9601fc17c80c700c63b042a3849d00dd09ae0328ec91bf63efc76e826b296d01be02d806e84d7019476480770a2a37ec258801305b6016c03780f9839222f2032c013060237ec1b782fd1dba03e476c806511963b52032d47106de0bf476e801301f23b6417d8ed105ea3b2c16b8dfb1db612ec13f826b1d8e4bf4032427f80ee016c01d82ad041e01ac3dd87c3104620c4994829904fe0c1c1f186f1116103e61b782f51d960bf476e80131bf651c476d870928e63b1c412827f0daa20bc76b91bb10a247247694065842e37ec1b782f51d960bf476e80c5016e01940038ed70daa03e48e48ed300aa00cc2238ed5096619c41358d1886df01940de836f1db2467c76b8497088a3b5224bc36f1db201940de8521018e00ac4ef8edb0d1e4a12222c36f1db201940de8523260e031c76589df06fa3b7436a89df06fa3b7476d8523002637ec2ab9493092e52ea1b7c065002606f4a388edb13be031c2968ed50df251aa13fc2d928f909ce01e84b71025004e0098ecc838f12c403540138026071a130c533096e3db4409843d00d61bbc3dd885d0999004ea5f801313be06f433986751dba3b54179876e802737ec139806300ca019c7608ec91daa12cc222826113420d4c7688ecf04fe3b1c01d806b0f76004ca4d426184e637ec0338ed509660194764834f04c23b1c13f8ece84c3098401d836e888b09cc222806700ca1aac3c786a2888b37ec0328ec900c63b042228ed084e7129c76e86ab1bf606f425582731d921a8c26587cf1d9629b48c487bb23da37ec25c94ac84e7277c0de92110a5a3b5413984d11d8d12ae25594be89a337ec01d92a50a523b5a255c4a71dba37ec0de82e909961f3c7658a6d23121eec2688ed50a3a12aa268cdfb0b6e37ec035803d09b5132e1748dfb0a2212ac2968ed4895712cc24644a793be37ec0de80a905e63b6406384bb0a5e14ac76a8ed7240221bc3e2878487d70b7c8d6437386e605fa1d2ced51d9243fca35437387460faa1b1c4a703ba0d3c7668007037a51ec7688409074a0dcc767836306ca0d7c7609487291e4dda1d2ced11d9601f47618f57074a26a41c6842c86e7129c1a7800707460cbc1f5884d109e46ec8d2948706e63b02110c22106d609c2009d18910ca005c009932680db14cc16d805b0cde231449f8ed7116201b428b8edb0d123b7224bc03b05be1ab40358ec90f76019441181bd05be4ca43568ecb260e3b221becedb038e3b34767837d04fa3b241418dfb1d8e02c429284970cde1c0a24ec4ab00f23b5a24bc20d05b64a3a1bec52524910af69b38ec2838f196476d417182c23b3a0a0d1691d8504de259932681f306f403293071d961eec43b89df018e484417e8ecd1dba1c2428d9342804337ec01094b7014a019402ec90f1d91008602e81bd004202a6179922280bb001c0148019005602044ef8ed71db6146476a868921d500867628dfb1d9a0174764878f1bf600848f7405d9c4a52da010c2fd05fe3b247128ed0800f00bc9258ed501523b0c00385110a32132a003c1591d82125c06b8021004e06f407c8137000e3b741be8531018e01749a887a31d8901769258ed528fe37ec02e886f0f8a47b202ed24b1daa51fc0038edd1bf60564760849700ba03e409b837d0fa614c40548ec3005e4c1476b85e3038e1362003d24b1daa001c7648679026e03e40ac8ec1092e0084013817103823b149108dfb1f7e3b6209bc0f9000e3b249258ed502b23b0424b8137057a3b7433c81411da20bdc765849d14da3b64410886f26da51bc76b90c91da50af607c80071d920564760849701ae0bfc17c8ed11d9607241a99218826f03e40038ec901523b0c0ac8ec1092e035c2f18ed700f204dc76e82ff1da20724905413781523b0c2f18ed70ba203e40038ec924963b540ac8ec1092e19e40a084d11da21b5417b8eca81f3492c76a81591d8216640038ec901523b0c06b8021004e03e40e081c9026e3b1476886250f1e37ec34f8edd1dae19e421f82bd24423b64464886b21de48d476742bd8c4a02c406290db07f205dc49b40f98d0a05647608699069e03e4768924b1daa017424b91ad23761e9c0038ec901523b0c0ac8ec100ba125c0168dd711e23b2c10683b922224c6476382bd0556101c8b88ecc8f4f12443c2469981f23b4434c949a81f3492c76a81591d82001c764805d092e0d4c07c86991dba0df48d691bb10361e9c24894c11bf51e9e24b800711de3b2234cc0071d92492c76a84970cf2)))) (q (q (ReplayFast.packedGroup 6 0x146c00440039d8a00d476481591d8237ec010801301aa00040058ed523fa01940018ed3219a085433785991f1243bc4664035a92e37ec0108ecd00ba004c05881bd23d61eec3e188231062018c76584b5006a3b42031c7c310620084766805d0002002c76a90ad21761a3c76e8edb0e120c2415581a88043000405281591d82004c0588dfb037a034c1f78ed91dba0084764878f2949017600080a502b23b046fd834f00ba4604764405d869e002c76a80a502b23b040098dfb28e63b1c0108ed926a2034c76291eb00da46941b187bb267a20c43f2813f0b32477476d805d1dba1a6c9af405d8026008476c80d31d9a4d44762870911b65264768402180163b5428b8edd0d364c82005c1591d82004c28a851d1db24d44004c0211db90016194931c80030564760800902d6002400580051d92000402e806306ce019c76a801326a237ec465949a80cf004c0ac8ec1038a3b0c6ee932125461a52031c013001205043dd882302b23b040e28ec300160014764800100ba3b340588dfb000e06f40318ecb006a525a031d36703f64c6201ac20f2411002600580051d9200040ac8ec11bf6016c8c78035000600f401d91951da63b1c1a780f8800305647608013016237ec00381bd1bba01dc03c8075013e00040048ecb1dae3b0c8fe821f07724d9c3dd911122d21f942ee81390376105c92a4005801605647608013016237ec00381bd02aa3b1c10680050f761f044119189101209741a78ecf00c63b349048ecb00ce101c20d8ec50382078c46e818900ea0af2033cdfb037a0554763820d002602c400580050f76462412e834f1046018c76692091d96097c0ac8ec100ce4c6412d81c51d8505560318ecd02aa101c0d980059bf647f40a08001000905560318ecd0016056476080131bf6019c00281c11d8a4d440a087bb0f8a462444281551daa3efca4d41558026056476081c11d8a4d440e28ec3001602cc05680ab1bf6001c6ee92a302aa05fc76994c5298505fe02a84470066082c874825f0b7219bc92141558026056476081c11d8a4d44a578dfa8283004c0ac8ec103823b149a88dfb24da47b4769947f0b863b52002c0631d9a05647608013016637ec02d88b1235a463c6ef87bb103600142cc91ed04be124433784a51da9019e0ac8ec11bf601dc03a809f1d963b0c476918080c7002c0ac8ec1002637ec0678ec503824604767834f0832017403b807528ed01760ac8ec10026033c76281c101a63b640598dfb00b622c48c787bb000600f48f688691da612c4956400b82b23b046fd8ed103920174a508dfb02b23b0476881c900ba018c0ac8ec11da207246fd805b001622c43dd80651da6019c01a803b1d8e03e610b8013016202b40558dfb000e09c433780332212111c76b82771daa239476d406782b23b0476881c91bf6016c005918e80cb37ec01e806680173b440ac8ec10002002c0328ec700ce1eec8c4869d28e63b22033d1fd1bf5019603c8ed7001205647608ed10026019476280671d920d4c161881d231243bc3dd93c9290a1664a3c406780263b4403180651d8a4d446fd80771d96003400090ad0cde3b3c13e8edb0e2612ec03587bb10ca21dca5986fd1db901966fd80751d8600040ac8ec10392001c0de8409118647ac0c487bb02fe212c1d183ec80c705647608ed10392004c0568dfb000e0d3c0318ec900ca01dc03c80091d963b5c10f80671da646740368ec680df189434f406d827245fc8f5406780ca0024000834f02b23b040e480131bf6019c76680d31db212dc9bb806a80cf019403a8ec300120d3c0ac8ec10392004c6fd8007037a019c9a88ec5081204e48eb87ed0312213c1b94067869e05647608a4f1bf61eec9364065869e056476081c91bf6016c45891ad0f76200c3f4806700ca49b4769406782b23b040e480131bf6016c00381bd1db24d440698ec51d9a462c204927f1d8652440f1406582b23b040e48dfb00b6004c45887bb016602b405580071bba14cc13c80d51d9e0d7c1b280651d8e00eca42916d1daa12ec9844065842e4cc2031c1591d823b440e4890f1bf5004e0318ed50a5a018c76a801300ca3b2407c81411d820724768806d037a0714761807d00ce438476e81551db601bc76c870b26823b2c16d82650f8620c4a3e8ecf05063b1a0a0c14100de3b6403680631daa019c00980651d920b6c6fd8007037a053c1a782650f7646248b9825d04c63b2c002866f00fe4d4c92180c71dae3b4c17c82611db909960a0806f1db2018c76a8dfb24da4fca0a0c0630b563b5207cc06f1db201b40318ed50026019476482db1bf603e4769803d096e45b449f80790cde528a07cc0631daa111c07c8ecb00fe01bc76c80631daa019c00981bd028212849a080c7093e3b4417c82648283018c76a85271dae01e40a084a30cde09fa0a0c01300ca3b2416d8dfb00b601b40318ed50a4e3b5c03c806f1db214bc76e870b22de0aac06280f91d9637742d385b127d503e60378ed900da018c76a801300ca3b2416d8dfb00b601dc6eb8867235a19bc45391bb24da3b4c22392fd27ca3b5c76e86d50e161bea037c06d00c63b54033801300ca3b2416d8dfb00b606f4290806f06fa277c06382f91d9601dc07c91ad1bae46ec33791c9219a3b4a07cc06f00c63b540338521037a0df44ef80c705fe03e4768406f80c6) (ReplayFast.packedGroup 6 0x1d1c1ea83a909922ae4545855f1d62397c3b3822b0ca618c44708abb11124bfc33544c9820e2efa1d4c3d1021e1704662410f864a1d1c2cc82ab07be42d49aa87b711c2237c47580d924de210c44f883d10b61f9c3f683a707520d5c20591af22f620c403b818b278e0b8410987a3053613242e986d90abe51f4758810e979b01ec1674bc38db22c324a4c29312912eae36c86dd17c52dde36c8024963b00bc00f8130955f1ccc398814b01f52a6636c8cc291cb05a408388e4949f05a45bb91d094874edc1d44a2f80aa19948fc49c3846a0904019481789de144c40b49a99c6231b24d0cc8d0d6632224a4c301059d24fe1ef83a8926f1b845f1490f9a521b6469548f188ca0552477cc09152a07845dd48a78dc21b6445348ed8db63442472d11d0325236e46b8c8c9193232401248d79566041c5d648cb8db23162464cab1020e322a462ca430ff9230e62f86db18cd0b8e17382e3206122fe16c9190917b116c0aa48b59576041c66048a9960a30546b88efb1b99229e58180251b9621f677d8d6e90f32e9c6438aaf1df632a243bc72f0e521cd4a45486f9d062c12434c0f303ad219e9b785e6830b03dc0c248518b824962427ce4b1b65213636c8d04909739746d8482f822e0494019482b8db63682412c1431eb9208e0df944684ff0ccc13f47f3837e1fca410c1c1027d207626b92ae903707040f148198a3250a2360c4e30d812056069856a858717cc16148138a2a52a2031c3d500c5200e2fb90068fef0e5ca1c47e9870e4fda10ec21d26c91f6601b806a8eb71d6c98d435f834e0d7a0e8c0731dd9061e0e881868faf1b2493e47d3819a50823e8c3ff245d1f361e6915c8f870f448ea47a78e8a3ce23c3c7511a391e162889090833b03ac0ce476f878e33e2396c3311ecd085687382150a151c2606492a8820b0324082417f8bc605fa380c05122911bf62e092f88df707149e8463990de1f148fe44818fd2206ca408638810b0abc0424421809e112427d8480882b1054210878089f31cb427c46f9a846421a012c0251839196630a85d30a66130c9f34025804a1962358c55d1c8900963588c1f004a302c5e88743107d08be0f0822e8d631e4c35846f188ea2772358c8f50d921d3c79646af870e123234fc5ed21e919ce3cb83c724b509be1378228804b0094339469d84d209b438146998be639fa0b5c7591f1e0cbc1fe8e36804b00942ff8c030c022fdc2b187450f2a30740b5876511c2227c2ea86e311ea2f8439d85f3259e43145d58169153117c6873850682d730740b586b90be11a5613689ec8d1f004c58a46858e7642f233ac5f3259d19ce2e68c1e8cb3306437288f500262c72314c3df0752062c9aa45f18026304a2eec40127b916ee047905e8b730f441898eb28327041c0c945b788fa120c02790de8b4f150485445958bda135c238850c8ad714942ab45538c920aa22a3c053288914f6a1d84508a4f0a1c17dc2fb04e1136e2f887f689b31db43c044d182d20ea2267c3f30919132e10084aa896b0c9446944ab863210da253c55d0e8a4a1a24ec5151c09125e0e081e4891b1e5c218842f090f47a43c842238a52088a233c451093d111617d926a87df2f341f6cbc308ce2f121ebc05324bd0ece3638f22875f143c2f684df0a110e963ce93b2870b071c28a929c86fb4a649824373815602d4104436f81de394a1b2c39924650d8e96a824d0cd50d7e06483098096026a183c45109450506126877f02820bd697b834a8597185c45485d2857b22d45f94007800e0ecc15e86bd0d6e371215ec3b3057a3732161c72521e50af632683b30d610ab6021818d0f9a05ba14ec39720e10a66128800484ff0fc478380f1070e0de213cc56b0ade46a2135c3d5212e0d2a132c477045909861e792ee84bf0c9c1c281230691096e193838520ed092e1ea92f0843f0f5411f93e2837b06f410f900e8447112426f421f8e8a1b642e28d82842f38541de41cd8db2341a0deca291b4506ce040852926c106a669c86e71b5505fe0ea878682e31e6c92b8f3f04f610ba0b5cc190d6630720acc7c70f7620ac463806b0a7a0c220aac10722ae162a0a0c47308f6165484240f98bda02b639f9240814f0f5c965409f945e3272036c5f91fb5019e11592e080cb415c0b14063849604bc1a5405d8eee141c01ac50d019a0262010c7330e560dda009c24318e5002e17f81cc801313dc97d801f1d79001e16586af075e348a001c04f2211000600080091d92000c76882dd2941000e0048ec904f2001c1a780091d9237ec0b88001014e004c76680d505be0b640018edd1d963b541be90ad27ea19bc76b87eb1d69001e0048ec902b23b046fd81710002004c00381bd00423b3406a82df05b20b740018edd1d963b4476a837d043e12cc8f6800b0f764894761402180123b2400081591d82004c0108ecb04463932010c0211da2002476481591d8237ec0b88013000e06f410f800b1d8652c48f2402180123b240ac8ec11bf6000405380a3296247f43dd94b5149d002e1dc9367222245a42f781ba80135274000400380020b7476882d91d960b7c76e82db1d9251ec85d4001802602b4000800b1daa000c9a885ab2911000e0008021002603540048ed71d8a002c76a81591d8237ec01a8ec900061eec3f2918921ce4bf42cc866f292a2332004c1591d82)) (q (ReplayFast.packedGroup 6 0x1b4c6df413d827a474217cc10301fe01048e8883b11d60aec3b083d90b8238c43b4915b0d7a2b8400987e68577170408180ff008204248e888390ffe0be430383d908be29c415d445f81fe040c1ec8e3108bd0aee71891d1107222bc56d81e1057618643888d628753020ca2841098c0e0f441ec8103008203fc2e08e3123a220cc8da912b064232f455b816902110be60818041064203fc30382f9099205a41d444c98b8a0f6456342f985f2040c07f80410642181c1d4c1bd274d0c8e0a4838d25d50be608180ff0082474441991b5258e44ac2e285d70da634320ccc2dd110246843d840418796171404f81990b8203fc08183d9079638c40208aaa833317041e5810301fe0f444d4404183c201042088e4f10aa1c6ca084041821e010409e83428083078432b80410ece1c6c19f813d899220e2020c8e111d21fec41a88af03320c8c30d84ef0081043e3d18768820703fc2e283d507960f44081810f174a2e7c09e85c1174104f696b9146821f171430383d501fe043c5fe85c117d204f4443939e827b1dfc1ea86070b8a03fc081810f0b820be45fe8be902d244ac95d84c3027a23843fd8197010613a42868bda85f32ff45f4855f08b6162444788e9027b2f2c3b4410f8b82040c30383d507a204f45db81e101fe2f9c96b861b021e15a209ec10307aa0f4407f8169027a07842e08bb3273e44b48a0413da2b21ff4400888b11664e7c8a385c11765043e3868c0482070f541ec8a9b07aa2dda07fc2f9029217141ea80ff0c0e0f641d4810f0b320f2c1c681850ff207740818817106205a409e483197921af435b8bff0026300240bc13d02d215a45fe413d9ee6390c06c813d007247d2081c0ff07aa17141ec8a8d1526040c2b447f985f20e340a480fd02c506160c2818303a64b7217cc3d501fe043c17c8b970dc22e7217cc0ff021e0f541ec8a8707a217145c78b9503c215a40098b990d662e7207fc5c101fd04261d682f90bad03fe1e880ff02121ed66ed8cc285f31b4c661410987a2181c1ec80ff020e2ae42af810907520c8417c822b0f6a1aac3b488e1111202ec22d866b0c822afc5108abc8f6b19b46fa866908b62af4318874312a10be608383a9239620ec47582f90ed1042607f860707b20f443da857f020e22d455c855f02122ad23dac5c107a203fc66086e119891c3e9de8d7888bf2b9436c8ae284231b844ce41098d7a1ed47a640ff81fe041c084860707b22bd430383d904210ec657a82118db22bda084c3d901fe041c4858109020203f42e083a90642043c3b0855f05f21da471088e10456210c44486a70176116c32d83b108be1184108870f0fce190433547e787b20f5445388a884231da411588e107b20aac3a188d30c62084433589230f3e2034118470f8c0e0f641e5877f154224ac5808ad30cd6190c3228e810c1e02540c18aaf00650ec61ec83d5076219ac566864114422b2a17cc5c102060f641ea8e83159e0ec435980131595040e1ec86bf0d6e2c24009886e81ff17041ec80ff158a040c35f8ae482070be43b488e9115e0f642e080ff158a0f648b28ae481ff0be430385c103c203fc67a81030ad3474c3b441038d7e358a07fc3a905f2078407f81030b820aac0b4883f07c20f8c2b4870f13aa274c40b87f908222a2495f470f83c205a441f83e10d7a1afc38791cb107220d43ff88af10aa4afc845932508211c3e0f08169107e0f84190870f0ece1c649b88843113e0eb454585d88e1f078419088e111d223ac3fd8843115e216c95f83ad2116104410780408ad3078419087691c422384475822b0ff6210c42d92bf075a1044041894885f317041d485c50c0e0f6417c85691ab605a456e45698b8a17041ec8cf70c0e0ea4190810715e2157c2b4876911c2222405d8e2108b608ac32d8afb0cd62bfc3208a2115f915a635e86b715f6004c57e42f98b8a17041ec8cf70c0e0ea417c810715e2157c2ea88a12236238c8e5876922b608ac35587e710610be61d486070b8a03f42e083d90ad20f841ee810f0ef22b7461e810301fe1d7c9ee82f903ba05241c681628ad34a84422884711c6228c3b387190baa06f217cc2ab0c0e17141ec8d5b1412283456e81690ff20c840ca808305f2104442a88351086227c2b442f986020f642e28add0c0e356c0b483cb0efa1c3c9638de5108e08ac45182cf0baa0be42ad948a8e1f0c0414982cf0456472c419883b225623ac2ea87190eca1c3c6b447f986421ff43fc911b225646d42b4d1cb0baa175c1d685690da6083c9ed4a8b8da64642544c30107b22b143038cf502d20c840418a890c3222ac41a884323962e6c1d64a898e2233fa40bc1e110aa21643fd889f115e4afc2eb88170c3120fe969840c90633a0c56486bf10dd1f9e6fa8afc875317041d447b78a821afc6f543a987aa0f2c1ec88db07aa0f2c1ec86d91191043e3f383d107960f541ec810f0752171441881070f6e2e92418c57f0c0e0f2c1ec876107aa2ab45448f530abe3ac422d865b1cbe08ac43c87ed8c6219aa3f3c3cb07b2043c3f385c115551f9e1e883cb07aa0f6408783a90b8a170464287b7a16a1e8e47484c9915e451a1d4caa7173e041c2e08c6c821f0f441ea85c5021e13241d487470db21e8c0838bb9107e2ec23d1c3d907a22afa264c3a907a2043c2e08a988753181c1e883d9021e) (q (ReplayFast.packedGroup 6 0x45524b0c79d12c1375e2f980ac95bb17ec56e437f9c6a0dfa6e3c3f3078e1d642b09407262536860b490469b074ed42ec4d6b873a133a6adc39b2589351e9ec87909a431d542674d1d899626a23f1c1270fc527e668e89f90f5934760ed8fd9080927e63c793d9018227e268dc30d062a031a689c5f70e7a1cdc3ba858d0a0d07ee05890d283db07ec0f690db0d0e05e4a204d0d8c1a031a683cd071a1a13942718f169a1b41fc2768f1a9a0f3c7484684e7210134161fb944d17f933e61e986ae99ef08ac65e4cf59e1644d41158cc181fa32f22bdc4010af532f69888f2509092b161ec8ac4996750ec23342798e6209e2605c319181521563d98181066e3f4a00ac01510a91a1e00a8686935300544d44579802a15e2267c015099d210600a88408e0300543804487802a121a4e1c015138520be00a882e904b00544124ca1802a47c2246c0150919050600a814084d700541354363802a0d8a0d9c01503650dbe00a836e846700541194c79802a4072637c015267131b600a919e800700540014c59802a4cc261ec015233902a600a80a8801700540054c1f802a51a260ec0152869306600a909e98270054a194c0f802a4b52605c015243d302600a93de980700549f04c01802a402a187c015061d2ff600a91de97ef00549164bf3802a4c525f8c01526591f3600a87cc828b00540a24be7802a39225f0c015214d2f6e00a910897a3005484b4bcb802a40aa2dac0150b6907f600a81fc866b005419a43bf802a0efa5e4c0151e61095e00a82568f9f00543e74bc3802a4d8a5e0c0152681215e00a8856976700549594baf802a44525d2c01521c12e8600a9266973f00549134b9b802a431a063c015018d00ce00a8032973300548594b8f86520e5c9194323865e0ff41914b838db61b8468f4b81871a05aa59fc10725cd19563c98df28ca30f4c6fc41cb802a025c98887ef11b2072c0dc464f8e8a157419286510c9e19544a846518e8a15743b188e1111212d432891048d5f1d643574afd823e4c4257dc7431e010bde15493d505ee1e4256ec3d9012e23640dc84c31f352b261e88313078a057421b46af802a1aba563c393062608fc14846af87ee1aba562c09705a52b0e1e88436957b0e5c8764abb81fa001255cc3cd25d92ade1fe8f5e956b00548254aad873610b2553c3f700b12a868a1861a953b00b41509160953318dc6e34a93887611a2546c395079e1e7410284309517093416a4a898be6413251fc39b050d029e09680a70e6a4fa251dc73d23f528362f592f293c70f3451d49e187be45341d34015802a27844f1448587b21212504c7951d21274e1ef840c92b71b8423548938e6e0eec9df44cf878e0fcc7f284ce8fc70e6c3f1826111260f1419689d31eea388c37086e512b527765c086eb1a8d27560b48e6893a71f8c39a8803091126a68ef848c89970e6c2654893879e049c1ca889312d5252617b88769283049c1ca83c4924711d42fb8e589217263416646bb9a26372c35d8dd487df0fbc5f5846117b923c678f81912001238e08182d491a737d424148bd9a361b6468c44938db23482006d463001a124a45ac0751f65229e2ef85292161228e1e583bc90ab42cc2cb4841969a426a2bdc795184915e62bd8579006520fe6358ced07be32c2419d3bb161520c628b870b0a91205e24594650cd51fe63648f2285371414954420384060352109c21305c20a6a3f3c06b0fb200e400043c587aa250210bc21707891eae3d5917506ed05f60be87b18af603ea343c07f0d0d0ede0e983b724711e8e05780c30aad1c6e39e92688e33044c0d8470d80ee0b648d646d381a6155a32bc72f0e661a822ebc0971d0116fe7a48b828ad30f6458783d91785117e2008c24827b158c9fe410986664302081c5c707b201040818b0f0082171c1ec8bc30207171402086070b8e15a422f83cb020632840848da502d215fc0839247106620e489587ff0279040e08180410b8e181c0acce571b65040e0ac856903c201042e383cb055605a40818889115631e430d854121c5040e081845f07c3041c9cf415988be040c083856903c2010430385c70796064c3fe911b11164e7c9238c9a820715a40f080410c0e171c1e585c11aca323c0b483cb07b2181c02085c707a215a46478103071a06140a4834f08be17142cc82ab107e3ec47b983e307c2183c10480c901a204fc18a8e431dde3f5c3f28fd1006e0562081c10318891626274833e8ad3181c1e883d908be01041e5856919ae2ae463785bf197a162466888f1196516262b4860707a20f2c1ec804119ae16fc65e8c6f1572117c45e89dc8ad301041e8856919da0f4402081bd0ad315a41e885bf15320f442b485bf198915a602083d907aa0f4415585690b8e2cfc0b48ac28ad3171c2af857f198e4e7c817888689d34e5c9cf445f8b8e117a264c169127d117e2e2860707aa0f6402083cb07a2308454e8bc1181e078422f88ab0c3215045ea445f975e2a746038169113e45042e08bf085f307540c142bb91164e7a0dec6d919d504f64d18da5202e1752084c5c11ad5040e1ef8841127d0106020810881ff111c30684a08083040c020832101fe181c8e8883322560be409e82bb22aa1c640de81690ba90aee15d86bf0c0e03fc081804105f204f48e88833236a44ac2e28a3f0e3206f40b492c70bb2) (ReplayFast.packedGroup 6 0x468a5a6c6bb16831adc02089a095972b2c3598ace958f002c61786b318652aee67d86b319fd15de72e8d74808315dc00980411ce92a9e11e8b9894db15c45cd494192822d0436e8b4492831b7c3758cee808301042e48940815b317c85a88e1108620d43ca80ad259e30546538e8d1cda062c96c4a51804a2c7c5df80fb175915de2bb8f7a90ab075442a45778d5601044c086410aed25064a080130d56250402086410aee3dea14ec24705392936123933e92831afc35e866f0016372462f8d0b13020aac4a08ce3052e329c85a88eb10b6238441a82ab149a29445c78c151e1644d411580fd07ca2c141f3ccbd09110f9685a88eb10b623a44578747227607841f283e71c9e186c29a916e852f42d4475885b11be20f43a383df22524a0c205829721f629b24a0c0410d7e1af4189800b18be1d1c4a08c150ece238441a8ebf07361aac148441da13a3a6c259908680830104009841d0d7521be39d86988d77396436c86e51689107620e86bf0456010400590af1d62319c36f8b26883b1074020c00b0ec2010473a86bd0d7e1aec6c78d7118be21bc67190b511c223ac421888910b626043318c1507aa08fc7728ca715764542437ce750d7e1af435587970736260456383d1062610dc0fb8da0895712344d48bf709550a56083939c81f70a5489440419cea1afc35e800b0ec2277c4c086bb1ae22a9c73a86bf0d7a002c62f804113be03ec1bc87f7194e338c4378e6d03c217146dd4aa798be010460a866306f2338a331c31f0e8e42d477d8eb1274e23ac582822b01fa216c65e845c86f31e5c6ad84cb06df18345fe40fb872e1cfc19490ed224208dc122836e817f32ac35b8c768017002c05f89df0d560de48d3824904722e643ac873b1ca616d441780fa86f3002c05f8e4b08ea107433440fb82861cdc8db80fb0cc6100c1fe8a0d00da060a05fc00b17e602fa0bbc3d925a1052e059831a817f002c05f814b02ee2d3433441778492090c1c687590e76277c34c81770cc611c42da8e530e6e050c8338fc106f2058c1fb81f907b505de2f9873b0d3218141c6875913be1aac33387330c86303c0a1865706f209a41fb83fd17960f6c283811302ee43920a5c00b017e1e54302838d169a1d644ef86ab27421ccc3218d4904d2351c1fb83fd06da052c5538bcf1a97180c0634aa78c0a1cec4ef86ab1c9a1a645e58e1507b6044c0bb8603154e417a6a4c38d25b502fe3b080bf0b9d2f3e18a8290969b002c355875904da02fc5a18e1a921f032c184470f921e1b8c3874b438c824ffc2238fa0955f00cc6078b4c8eb72eac01240bf8eb6002c05f8bf31d8126865c28e36908311d4334c1850d6e1acc75941859a92352c6e740bf8b8202fa0a5ce4b001502fe05f800b0e76277c0a58243049208e433188411cae16d20a5c149071a02fc005875b06761d644ef86ab029611e423886071c2a19a460f865707fa26345a18ac5030a2abc07e8e3113420c849d387431aea1afc5e7414b80161aac0a54e4d871a48fc0b1828d052209a4868414b82920e343ac873b0cd2468c974919300a6013c1fb840107fa058c148948b21a2010416940bf80161aac33682431ef6002c355866d0cce1ccc398864313be394c1c68759029646dc1fe84030802090c303860d018e393484c80fb017e0612726c0fd1c6210a23adc00b0e76190483e86ab04da1d6c7264ec19d821acc7f54ec197a61adc60d4e1b80161aac70d4eb39d66347a75ec5711ca53ad636f8b1e9b271b646c94e918bea3a42759c6dd19e13a463ce91129d07091c9f14b858db21b945c24d498db21b8c6a444c597c600942628c049cbb3bec5844b439cba1acc35f8b429cbb38dc35b8e599a3e1b7c5a34e5788e23dea729c249047200ca726c9df0d5631cc7b082490065392e355866c9c93190c322811a9be70ebc6f980989c6f373c36f8b86883b19049d044138826107268cc269018d2d0e68c86df168538d608c93e887eb0e241fa8147828e0dd2712c1e121152b4e54086eb15a52f3e5658cfb1df62f3a5f9c9df0d560c9c5f94e238b1a1cda70fc4710ccd38564ef86ab179319b42388bc89247469c23a89230cce19144174e058166030c1044dfba232419a6fcc55d252917a62f487809beb0f4c7a7486790ce03ac2f34c798e7a15b439b4c198e7a2e6460c4be78802031a097c10305a5046e097811a954f023406346a38d461a8429692448b2f2f9c2cb400b80161af473a49e38db635e2412c5310ac11efe1c48aa68f631b6c6cc411b823600ca32bc3332365140e36c8d6e84cb0ff44f1400b84ca1efc005417782ee1ec2005c761000e37e460a8df904ca09b44ef86ab071a31e46c7882520e641dc0fa86570a0614bc0054c79871a09b435590b911c220d455b8ca7239608ac1464c6f823200ca412c26d0eba277c355814918de165e08e816286f7046400a426584ca2adc3b0800684cb099413cc925160509963b080071bf237d46d08489071a17dc39e86ab04f21cb4136875d13be170463c881d105e46a42cb82650e6620941bd4df98d7e39d26fac21f1301097e122825e9a17342c35f8dba9b432c146b88efb18292df63728b7c98f3329c6c78da11b550dbe1b7811518f137ae1cd8960839717ec0e54de5a26a0092521c56314852ab61028aac836f025c2fd81b69bbf216c65e4ddd820e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c77d8ad68cc73dec1ec83e70e8e02fc020876511d6216c470884304863b943318baa8cd3172433483e70e8e02fc020876511d222bc50a86d915832a6c8a38c0c942b2eac23a945d024201b443a88031d7919a62e48747017e01043b288e1106a44d407e83e7105a08ac43a866900821d1c3b288e9115e1b6436e8ad70fc3451c6a046698e8e02fc020876511c220d489a80fd07ce20b411588750afe19340c480fb0cc71d1c020876511c220d489a80fd11d222bc44f86d90dba21046a08c81179e34e42b1901f215503ee41687470eca238441a9135008a0c7c46f883d108603ec1ef893f22520d64070820f04621f8408643e787ce285436d86d90cc619a21f3c8f50e8e02fc020876511d6216c4708835105a44d411580fd07ce260250ac5c9130223d43a380bf00821d9447088df107a0c7c1ad82ab0ff6285473a86d9123e25c44924a158e8e1d94470883511d6216c67a845c92e34b041f2424ba2a2116c07e824b0cd502fe59e80bf1429251608a858b08b60d8a05fcac1017e1d1c020876311c2251444486d9198a454407e897084971ccc1254945824e2512536c4751419251603186df166a25140a0c4751826200c536822c80c705043ed824d00c6092c8a5847b17a12b060208747017e1d8c61388e7117239d44be8a4d052e3002501c12712e30e5c1e240bf817e01044a686590e8e1d8c47388b912e22ec45df8c1d0dca004c58849718e8e1d8c4708835226a3c2c07e822b10ea04b232cca030e8e1d9447088350db22b049668cc4817f253414e80be8b0f11c45e840bf817e253402086590b0e2cf40fc93110259161e3a3876311be448c47388b911c2222441a80fd023a044c89a8bb512e22ec42ae8c0f0b0e116c1a886670d8a2ef232cc5c91bb502fe05f874700821d8c4708835129a196465f8cc90aba2edc0118c71096a18dc66c8d05053a2ee25dbccc90e8e1d8c65a88df2246239c45c83510026336232cc041017e376c36c812d199e15747308b3c817f25340908659025a11d443a80a7045602fa32cc0410e8e1d8c47488af11c2227c090812d08ea21d403680a7141a08ac2ad8eb10cb22eda220c02501fa110261ac6db1869347611580fd10e9343652292c1126904ae43a92e1023304ac08c8c0e97b71fbc5ed90749a1718dc25a438588760e125a8cb7921162d4259ac6df16693416a2d8f0a967b1b6436f8b3c99f7183c6864ccb895a3a72340c9ad1add0d462ae874706a1109636c93c085df0bbc13843518c6e2884248868106a21092096c6d902592c9659286e518cd31be2fc866b25024014321812b18dd317e5b58e19192531263728dc8985f1b8c6774c278db6332a60ecbb5177a29345df4c13a5c25174724887498031b6c66f406387aa4eb41b1866b0e66018a0bdc02702f529761f98d0481ff03fc82846b7879e1ada053ca5d014d2fde3218e1e92930ed44a4486986d221a2401c56f100505c61c581708fa303043e8438589620e125a6d45f18251ab617486ac82831f6c0a043638fb60d8a563d44318392a667f28c00949b1d2454c48c391861b845a647e3a106422425490928d6f0e4c52687e2852f1cfc3378ac700260f5411f821f0fee0e5c5c783c501fa1adc5fb86990556309c4ce897d11861d1c14b8abb0db607846df4c278dc21b646528b0319c231747378db897ef0e5c5c7823f062648ac5f9c98d050d24ce047893297e30254169c2d505a62d0618682a8815b02b458246b78d6e2b1ea308980956b18345634537872e2f4455a436f86de14da032c0650bf62d0256ec45b15b92f3e98794128cc737246718d710cc6305214bcdc919c60a5c6534b4d8db23172032c3d3073607dc0324b4183ee0f4c8cd8163013a4c8c26587771d5d2b2e1898f7a956b2fc40168ab4958f1e5c3ab8d1c85170f3c4c08b8f047e0c4c1454aa78ef20b32096c6dd1975029e09680a727d2094455344ab8eaa180c2554abb8ece393c47083010ff63c9c16a4ab9954a2c2c5428ac11c322aca130c2450246098253fc55d15dd27a64f486df150927a621486df020e297c593490b9216310a4efc3d1062637aa485cefb154922f63a28747188d210669886dd1b311afe18f8c268d6f004c24446b38e8e1d0c62d428b92160a2a0bdc3cb005e006c60083bf053e05ec063466994fe3cbc77d8f10866f1d0c334417d8e6238d4607411b866e05f205fceb1177101063b089df0d56010405f80070d662b1c3a38b4d22c6271486787330c86116c12580fd023637fc55d46b380821d8400380bf0016277c35586bf0d6e318c5a09163138a433c399864308b6092c85a80fd023623844f48d748cd31d143a38c48817f010435580bf0cd239d43598243108219b235ec3d921451ace35d866980821adc35f86bd1b8a02fc3558b41048619b423a8184817f01043558b4d017e39d47608abb048619b422d8ab915962f3c1808313117a1acc65b80411cea090c355866d08b62ae45658ac70e8e393c52f81dd01fa4c4433448bd808222f25e7c3d9179d2ae60208ac7063e051205fcb4d00821aac35e86bf0d6e371460d8dcf0e76458c12189c50cda18c4321845b017d05160838f42817f002c631831f0e8e35d44ef857712a21d9c2ae855f11c236546d788890bde162c07e8bf3017e05140488ab897e70aac14b90f519cd2f3e24282d50122) (ReplayFast.packedGroup 6 0x10467480e70b82330c66d87470ec61b8c65c83d9012e39142af860719a5039e0028747008233340738cdb03f205b40cac0a708824c420b6c005199a039c66d83d902da061639d945882db001475b40e7800a33a44e683d90e8e01043b186e3197217ec04b86b11986048402e80bf90ea11d4a1780ad849e005202ec985000b01742e280e7017e00143a380ad00821d94475885b11c2210c0b6891f0dbe1b6455c8b3304a22dea0b6c0e7000a01742e086d90dbe15dc58f40e780ba171402e85c1000a02b42cc84290db2008c0c4874700821d9446f883d11c21b7c0738b32817f2604002c00500ba040c0c2816d008201740568185000a0a6405f85c10206065436c826b0792303454d8e6f17590f263a3876511d6216c4708843106a20b489a822b1dca235a135c7470eca23ac42d826b15ca094464641958db206543a3876511d222bc56087470eca238441a882d259a08ac1df860715ed0efe2af8f5306a3397c22d87ec832b170408186d90e8e1d94475885b11c21fec6b48ae517de0784416913b1c0608ac1ee830105aa020c04a8195025b05949f6812d077d0a660c2805d0206001414c834b823e040214cc0ad000a01740c285c10206181c020886f0e8e1d94475885b11c220d467a8a2b0db20a6217ad39f017603f456e4299981a398c6024185800a017408180ad05320bd40c2873f0d320f9a0c2c2f5053202b4020805d0b8a061217ac2f5171e0a643a380410eca238441a8925259a23d217ac05d0b8223fa14cc005015a1fdc02087470eca23ac42d88e1106a33d447a425183c2274a073c84307be24fc73681bf10861d1c192893f04a20d64073855f23c509ae3a3876511d6216c470884317d232141f2882c847b5094063418582061d1c3b288eb10b6238442187610b821b6c43c83df1dca484c115882d11dd02b659e805d000a02b4081894d02db1f6c0808123022a0d8c2388536820309341a58101025b1ccc05e411b81fa048c4a24101849a1f6c1a5826b0e66299a07dd39f017603f422d82f4815b2cf402e80410b82196402e8005129a02b405fc10310dd02b602e80050b8201046ed86070db233747318cd4800b01742e28f7b025a42d4475885b11c22224421805d0e8e040c05680bf08ba09340318ee50db21b7407d810103c22aec07e80051901040669286d118f503ee55486d115a102fe0568ad70b820172056c7f71756010402e80ad0b8242d4470888911be20b4115870f0dba02fc320866b08b602ec3038fa6817f1b640c286371e66181c2af8d38815b01742e08103025a42d4475885b11c2210c41a80411de21b7436d8d3d17ba0c7c41691350456011407e81011dca1b6c4f889f3031242d447488af11c2227c46f8747047a2f3c69a855f0f5e18f431f86cf0f4a4aec3fa913f02d9029e0fc8afc80c7049c031405d93d202b41a884b5014e03ec39f8747017e01043b288e11112210c7bd85f30dbe1b64214938b16d62a14882915108b603f43148b3307920ca436882990f02440402e81652646130c334811b09ae2e6a4f4c0ad1301092e3149150815b12d405380fb017e02b43a380410eca238442183d511d6216c1268ee51112092c437870e8497093412586d10db2324a056c0fb06a212d439f80bf091217cc36d86d9015919a63a380410eca238444f842925762dc211ec6db047912d605380fb017e01041a884b50cd227a43a3876511d222bc47086df149a29cc8a386df16ce29445964a738dbe29cc53d8a518aba0942526cb2b14f239bc5ac49e9817e03ec1a884b5123f091c55e46d1a5ea001407e8123022a162c6078e2a8cd31d1c3b288eb10b62384444884307aa09347728b8f0db23234649824b849a092a25ac981171e0f9e36d86d9124a247c7378ca687cb08ac77242518e8e09421a8c0fb053a03ec3fb89808497092c8824251a2521b4425a423d8dba31f2053c5c901f6049c1a880a7182651742fb8475047a094400a40a7817e03ec1a880a7024e018c1f286df0dba263c53b8e6f16510f9689980fa814f049c0318fb9014d0d4607d8a03130103ee07d8a7f07ce03ec33480130e8e01043b288e711720d4436c8bb086a32f945f78bed149a2f1207dca5107ce27a41f28669017e0104416822b01f610a46398efb06a103ee07d8efb00260d4636c87470eca237c89188e711722bbc5678351161103ee009864d01f62aae1e5886e81f71d1c3b288e1106a44d447388b9108603ec31488db191231d45268c8294a327a41f283e715562cd436c8a1514a12ec63a3876511be448c47388b917f22f4c1a88c1a966b0f9c1f289e916230f644374aab87ca0f9c4f48669017e1d1c020876511c220d4475885b19ea2c4450ac3cd10dd27a65d589e90cd2285207dc0fb155527a61f283e70cc73dec2fa873b07b239fa1f2c0bf0082198c1f289e894ff1b6475a49e98db21d1c3b288e9115e2b021f2c6630cd20f9c05f804107ca15de36c89e887cb1d1c3b288e111be1fec36c8d0d05561d1c41e831f06b6004c2bb86371e660f9477d8a7e87cb2b946b483e519fd198e331866900822cd45d880230db229425d8c6d9181a2fe45f7855d1cc12cd633186690e8e02fc020876511d6216c470883519ea008c588c74700821d9447088430db21b7c2148c5f1666157489486d11cbd198e334866315af2eac50ac6d90dba)) (q (ReplayFast.packedGroup 6 0x39e43eb8ce080cf17bc9684063a8ba11d40be405d916e1d92022c87528ba11d42fb914b1d02013400a942f013202cc06684df22190016022800501f630dc031805d00ce2c92031c005008a018c55180a7004a172477d8c40814f00140228c5700c62a8c6158041021d018e002804500c6319c093812d014e3e8a096c005008a018c63385c91882049c0fc80251f463c149884127808a00149064063800a01146338fa300ba01140028063189603ec61b81030696011400280fb186e315c0318c4b0b8231046158041004a1da47308e3111d61c8407e885b19ee3882031c005008a315c02087450ec603ec61b8c6700ba3e8c1ec809700c61ac462040fb800a481c022c0fb0089019e1cb80ac808b011402e8067000a3e941ea886f084901160028127008a1b645528c43189a327c5ce404580ce011402e800516223e92093c5c900cd040617e879081f7171403340e7a8ba21d49708117024a303a056c3d502021f6c1268111068a048c2c34067800a0104022806700ba3e9409383d5020203f408a812306c6116c3b488e10db222242c58c4280cf001446580e7000a1b645ce8041000a011403386d9185a242c3b488eb10b6238441a8c43015a2e72073c0051f4902b67308e310e4203f467b833c80cf0014022805d28ba11d42fb80410dbe039c5ca8b23285e02b407e8117024a3a1c607806681cf001402e86d91f4a0104002804528ba11d42e085f7285e018c07380ad01fa045c09280fb181e2e4494b92e0815b02b494040fb8e8a517407e8117024a303c970822b1d162a1c0f092e481cf0014616406388ea17dc09088d90fde452c5068f7080bb00144614045884a0016002805d00c6039c022814101f604b40b6891f024e17143a380410eca238444488430dca10a45858cad049636620b6c1270e8e01043b288eb10b62384444884315062d7c48f8b3107be24fc206816903162dc48a885fd16d104b6096804580c6017400287470082009418f804501f620b43b291550456238407e8875106a059c3728429259a2c2a0b3ca83020e2d7a022c005004a017407380630c9a010407d8f87008a285408d40fb80ba3dea073c05d000a059c07d80630e8e01040a0876511c223ac421885b123e05b464e80e716f105b63a380410eca23ac42d816d0dca2c2c0f08e6d195905b659882511505049ea2e8126828301740028f86824f049c0a0416781f604b614e806281f703ec002805d004a0104031864d1f0e011408dcb310dca32b2022c7470eca238441a8f0b11d6216c42189e1008903ee002805d00c600943a380410eca0c7c8aa80fd11c220d4785822b004603ec47488af02361bac15b86e5025a21d458592cd1c06359a096c041131e380c56a411b96f22a0c77d81e116be21d45a8894081f72cec55f8efb198621d48a240e787be0e9c158840a80c7260402ec0050e8e010407d812d07aa0174126806302022e3c07e811502460d8c22d80e70eca238447588431112216c772858b1915039e03180411986207c08d405d81f604b402e83d50e7e1a6202ec12d01ce0aac002805d02da280c0c2874700821d94475885b11be20f44708889108606546b38c9d064a0f7c49f83a725060d64206913f02ce084c0c5882722a212fa0cac04103c2484c1ef8d16830b1d1c020876511be20f4470884316062b8c558832507be24fc1d392830c9e0d6489f80e10426214c09d416d971e04b607d80e7055600143a38041004a0c7c0c2864d032a05b48aa812d008a2aac46440458e8e1d94475885b11c2210c416831f22aa01141ef83a7117e102a096c747000a01040b6876511d6216c47087fb004a20b4115831f22aa03ec0c2819504d6041c6b3913b1c060f741ef830119160f2c16a8083012a04b495f426b800a039c07d8025030a065457180410e8e1d944708889105a08ac14c83bf15da181c57a416d800a03ec01280e7030a065418f8747008205b455f4195863e1d1c02091551a3a3ac20c2c005004a0c7c0738747008226148aa818511f6041c340418591f617243a380410eca23a44578025030a36e40f08e030c361c446e4418580820c7c3a3876511be20f41ad88e10ff60aac3708e7512e236fa0b6cddd198503ee0028747008205b43b288e111d6210c444885b01f60f545018489049a3b940c28d290da231fa0c2c0050e8e05b4020876511c203ec244884307aa23ac42d824d1dca1b8c6568b8f01f71d1c020876511c220d40028025030a065400280e7030a1d1c020876511c220d407d8024830b17240c24195a59a1c3a07dc0fb0dc62c2a0c2c16d000a039c3a380410eca23a4457818515aa34fc0f08e030c361c446a641858dc62c2c6df874700821d9447488af03c2422c68f40fb95aa4b3469440e7800a1d1c02083d901ce1d9447088eb106a210c42d826b01f617ec04b8cf5037200940b28101127e345c9888161224103ee07d83d9030a122207dc0050e8e01043b288e1111206542e0848906a234a407d8025105a08ac1df86071a6d03ee2e08d2907b2093430380fb1a6d0d463fb86e3091206540028041004a20b41158351077e181c6d843518b821c3a14cc55d06a24412135c0fd023e37920cac0050082065469f8d2f1a9a33bc2a0910a832b010437188411b7e3eb488540e7800a1d1c02080e703f206540b6c00519721b8c67440e7800a) (ReplayFast.packedGroup 6 0xb4c04585cf071a33ec200826920e5102e19783fd071a4b742e743f984a21a1a1f3c66306c900a6014807b05a50f3e1ec866b0c8a303c04882d280430a14010436586ca01043b488e9115e074c1e786e30dba20cc6df8ce903c20f0c30d43cf91d222bc1e786d910661f8465d43e587fa0f2c5638b8087ab11ec23985b51c450f3e47488af1a7e32e48a38ad4879320bc50643658b920d920b5c3cb07fa2d340b54365814e01041b243c58ac64a521d2c58125290d96387875b06fe0d94419435f83ee10da08cc73102324fa219dc5f91be909f6833881683a72b2c0e940218cd619b413d80208293058c0a485ce84df0cc413741d38e76074c13e85f921ea3dea13ec1d3069a3dec1e882cd06760f4416a83f1070e10d4216870906be4a020e9c1d30ec2173c1a6827d1ef60f44166833b931a0e1c143427d865e0fc47b441d3869a0e941e2834d0e7619b433587330e5619140e98f7b07a20b344c690b72811074e3ce83c707e209fc0e9833b068a09f421743c5869a0f141d2c3d307490f163ce834d078a3dea1d2c38912c1074e19783c7074a3c1c0e993d2878b0e1c1e882d50e1210da1b1c3f70eb2123208ac36302290f0e7d68dbe87330cd42fc8b990066164c35e4397814e2c521c1c12319f50dfe083939b1c5e1d8a1b2c6d90dc62b521b1c6e50dc62c821a8cb61259a2a121a6c0051ef616e40098313215a28fa1a5d38124a50d266ba8d57092233fa1a2c37f27d90cee3ce85e886573e94592421f843e2ca43718b3281831d6406084031a8d097e2018be684a302bc7ef4245a1f2060211bc2371a561bac5b042378dca1b8c5a4421f8dd61b946404141a6ea0bda091c79707f2309208acb270dd630e2088c11115b2158c56d41118abe157457340fb81f6313c3a48c6481f71d2c3a68d96808b29b402240f9a73e10a2056c5fb0bad029e05380ad0f2603ea056c0a7022a050400989ce814f02b42e380ad014e0ca41b28110814f094405386550159029e05680a7043e0442053c0ad0fae094405387930e9e0cac4fc881d12a61824305823701f2097c2a38123048e02c486a8df2846f02b43eb873f046e09142bc864b17a21cda12fc0ad07320cac053825f13f10cae05687d704a21e4c6eb8980864f150430a88cf0e2908fe5e590de815b02b45c781150b7e247c056c0ad0fee0502056c39704a20454053873f0282087c1ea9233078a0c7407e93870d3208fc05683510a6e207419386e11ba635f46358db5065618cc3a58722864f33946548b071b5a36f419392c914e10cb61e1866a828304540a085be86572c3c658883f18d613446da4327995231842648dac82830e5c08a814085f70c0475d429d803a0262128c29d06760942138cd591aee12446804251872e3dec24483d504a108fe1ea823f267d097e0538363078a0d241a6872f06560cb43bc8101068a0a1c0a781630c1207ec5e1410184e20bec080425b8faa45d43c84247880a351a08ac0a7022a087c00241159302091c7bd834b1d061dfc1c192e304b619ac80291cd0c86097c08a803284b72604123834b07064b8c7bd90ed064e1d643d5811508e2014c6098e830efe1cfc12d83c92716303a1e4c7590e6e15f42ff89f7230a00ca12dc24707064b8c08a8e830efe096c13380330c0227da0e3c03b038d0f0e8f98716877f1d64200826906ed0ef659786e5194d074e06082a503a50e9e3708cde83a70ef40e983c2872b031413843938926348a177cf6105dd0e06574849116010d8e9bd837302c50d6e53086e90dc22dea1acce051c510ac6747850c853b1fdc14e82b084a30d4411f80ad06b248cc195872f0e6a2d041284359a8620b321a8c24526d50bbe14882ef0519049e6a181268697029c0024345818202bc1a243478dce1b8461c414b818a052a1a2c31b283d0cee48f8b8f05610c5e3bb842b27850ac615886e50dc61b845a742b193ba1b9c3748b52852f134c22c40a7814e087c14b429980f602044b34297814e0f3c7418980814f25ac0538393079e2ad2135c47d04d5047e0178482814f029c14b879b023d0a5e05382970f3a047a14bc6b70b9d0a2e2908556824f348c679853f1a1d047e0fb811f024d029e35b80a6849b0934735426b825a39d2130c5f70a19093681e84b12081049e1ca83cf049a10c2088c7d71301029e05383930222173454689df04c20e0487e828d0656049c17d4261814e091c1454127852e3ea2088c5cf014e1f5c14540a787260f3c053838112d6098429b812713be04441588f7a822309ac14c40a7880e0cec088824704d6029a14cc33b0222101c053417d8d1a119a088c39502fa0f3c14c8a2524f60cac088829705220a341888270856311c4a02411182fa09ac1ca83cf05361e744b08a8902223dea14dc7610b9d0a66123817d051609ae3b082970d9509461a6812321da1cfc0568a8b059a026c058948a849b0d1c43481628497141416842138a4e10ba0c2c41d030904b637c812d12ea3a6a0cad095211a1b5482e41859d3a424c258908882fb049c36c85cd0db637343ce83cf072a258408886df171904461ca83cf02220934056831725a20a6c6f090ed0f85049e09385ce82db14ec6a8412da82a12a474a40a7804a029c1ca8127025a05067d480ad23b104b647c81278fae0e543cd8ac91301029e0538cea81f71d441cc8f92814f))) (q (q (ReplayFast.packedGroup 6 0xc4c18c83110a5a302c0ed81d503b210c42058777062e170c82a40658b5e019209bc09d104e0e6c74c409d903e027418985af0f7e01960a792630036019204ec1f70736058c40f882703120c648f687bb0f7a21943e488411036027403e819f18162e94419852d1ffa04dc9a78ffe826f3be421f86ad026e3bcc13d8efc813b206c42091ed0f7a1f243dd882703ee06241898311013a1e3c16582e5054e20fa172cfb7269e3baa153c8330fe2016c0e2934b256a0e8c17282a71fe64d3c77a42cb83ee0e6c7fe409d903621048f687c5110a1eec3f887e503ee0e6c0b1811d103e209c0c48313063201ec04e8c0b174a1384288852d109a404c7da8f7d201a150c0e280e10df605bc2cd82ca909b0c4c1cd81f702c6047418c809d23da1eec42e88651ff6400c270843f26fa133437780bc903747b43e088090736062420381e3103606fc7b991ed0f8220240c48407103621043de87c90f7621940fb839b02c6207c413831900fa067c6058ba50a5a3e5c4268ee91dc610fc35681371dc209ec773484d806e021c2728f9890830e6c02c483f9efe4d3c76f4833a02a3bfc01b934d20311c1e3838544903f0e6c40f4827873602042948c0b103f076c02c455580fa02e45d785548fef00cc2da90528faf1b2c0038f5a83a70f4c39d8797218502f605e87db0082348a05ec7db1a46029c5e980bd18ee0c8471387db014e074c65b8bd31cea1f5c5678d2313ca008435d812b19fe38c43b480fd1bbe23aa3fac2b7082102f60e98e750fae2b3c3ed8d2313ca1fd40108005079a21bc1fe8f8f1f1a09940ba9027017a0a8401147f58fae2b3c3ed80a717a6348c115882d1866099468483cd1f1a08647c7817502ca0cbc73a89e5208e1f0c124873b155d074e73a873b0fb6029c5e987d7159e348c3cb83d32186074c11587f70fae2b3c4f28cf8817b303c05e87cc8faf1f5c3ed8d230fea10d467886e70dd634541218b468feb1f6c691881f19fe0dfc3ed8d23103e002c3fa8c32903f1f6c691804103122e0c68a87db1a46011407e8e87102b08ac07347f7905a30ca3faccff020e1f6c52f8d228fc31d4435e47dba05239d23ebc0a717a51106444883508811f0e4268d028af7180c302857b018d1ebe127823b00651eae6718b0503c236ea3d2c023054d1e761cd930c8ee7439c79e90510a0d1d7e659849e8d131a249af475b8a26138c90744f589ea1e0208fc01b023d1cfe05892708e470bc43d647179c863f5c2588fd48e2b1e4c1d94711902a3022387ce5506963bda37cc1c922d90cce199911e8dab0084368c4750cd91b3e43a80208d7f1ddc9bc402d805a006c12946bd8d861dca01ac0350a9d09be150826e87ab0f542e746b98a824fea330cc0f0cc22fc235bd1630066093c5e4429789360a5a346c73114ca2e62340c5ed1ced19a63f7893305610fc64e182ce877f1d7c1f84203848619ac39982030c0a0efc6a5466389222f521eac7590e76197c1ea46598e72196232dc9d51ab919663c990c4809b026400d804d1791195636291aa8c9f039c01046498d8a19045fb91a88233197c08c463f967a3e1a31ec47108f216d2315c3cb1f1d18a658681071af518569b991388bfb180c0fe45e9811e03521b1c3d106c50ac6158854e8baf05a495043f18666471a0b8c32f07e20f1c0b84597904a18420a6c14d183d162e23285808b0f11945eb458189221d248924579865e0f2c3c183fd1a8d15de2ae874912a105b687382150a19049e0938dc302da348a2a3c26d1e5514de1fb88250c0a302c5564527831644e2101c54d011e0c5410144d3803200ac24191cc824b1934370897c80af0254092847700ad1346201814680ff01fc5e644c980d200121bdc23504820dec4e144bf9d3a0d2c78f4069808201a212cc1f70bf6025c9e1807d07a61e5c02c8fdd07f610dc12c8609061d09662fd83d304b24f0c089910e883339ec8b44339a1d21c0419c8f0880d30d1c03483538f2e0c4c1af4069868e07dc25f8347096a13241fd83530a2210641f9944d0f2e17ec1e9840703121e047008df71bd2096c13d82811be237bc6ec8ded00ee0b8401d88dd1bc601a40df8de7084a4c8a264c79706be0d1a25fc34707a61e5c7f0435f87a60e6c1af44b58c9a1222255c6db0c550d1e00280a70db60d1c7b184ab0bee1cf487a44ab804a19343708493933a3bec6bc448195060dfc5af447b96c20dfc542445d8dc21ba458f43478c9a029c1a3402f805e06021a3c42f0dce10d411583470d723ac461c4347885e10d4115882d068d116619086be88870f742214441820e0d0c32d8eb8886b0084244442f833a30543718bdc86a70c641888f37018d072e1ec81ca85cf0d4c173426f8c9209ba215cc791a2501961cd806483db14c40f6442587362ad220ec79709550de61e88378881700642cb43e7814e48f21e7cdc71e0d0d960e288b485cf0b9c24042ad837e0ab21a6c3d127121aba0cec6e7126d0246a1d8f0880531cac32b8c0e80430d341b28f7b00420f648b58c6f08f611cc01485b50eb21cec2c687370c8a303c169858d0b2643041c6819c80530f647c682a1073100861b28f7b07b20d341f3866b200a1cc4399802100520b4c1e7838d0226067486040218cd6190c802866d07b20ff4a2587cd0122008416a43e786ca3dec1ec83e7069a1d846f0840b0052) (ReplayFast.packedGroup 6 0x4be32f801305fe1c0c061852b0a4a4ac40aa40fb859604bc07d8749028e19ea024c12b004e191439582f70486039c00986c900fe0b2c05680a70f220f740ed81550efe040c1c9804902b635ec3778d7c82b703eca0b855d112a226c444885b0b0a331c382811282ab1914395824327221984166828504f6195c9a44049804e190c009872b209204ac32282f70486039c03f86c90596197c31886ab05561cec326878102060e4c09790a1205a41a4024820f046220348c481470cf619fc3a587df04b9051e45d889901f6505c72d412f8596124407d412b8486039c364802707961a1449985cf07961ccc89b872b0f0633ea07dca1f1b3503a632285b9216e356a03fc07f0206009c3958733002603a43c18d4707e60ff400240e9848601fc0819391004e1914395866105ee16e41668005050a09ec1df407f8486039c013865f0d92173c2f989df239a00141c68202804f1b24121873b14ce4b843358471004e01fc08883d1025604bc16280e9000a16d48c6803302220f44002808f020601fc2e780fb02860e340b1875920cd03ee1c681f11a320a1a074c2430cd61cec013811125c2040c36480e90c4a173a074c73b048619ac01381110d92004c165812f0a0213ec16292e1020641442388a67015a029c07d946512f203a40af85690796040c22d839314161c5c03a814d092241b482c908720423e5416c878511ba3a5a07dc73b048619ac01381110d9215a400982cb025e023c27d92e102560f2c081877f00fe116c05380ad028e05540b0828702c604cc0ec80c704d203ec0ad88950b4205320b0c77f020605542b482cb0796029c1c680fb0726056c44a914f0299056e44485831af631146858c8e82ab156c2f38d86829b05546ac41478b9e17fc17c412f848619ac009873b004e0444081905107a21dfc23892e10d92029c270812f028e05340af8161000a056c31083610a15055664a815517f5056e08182ab059615a4709892d069609c400081070cc62fea0a6c0130486009c1678147215a0a1a0a3c243004e0b3c335873b02220f2c1c68bf2825f090c335873b004e044408192e1061504ae121866b0e76009c08892e102061b2430185ce8227291c61041118f02141416a4027848619ac23892e114ce1b2405380ad0e760c4c1868285062a044c01380b9018604441048a350b9e04bc09585a902c616b413e412b866a21da088c73b047e0b2485e402782b609ec14282430cd611c405392e1015a004c27082ab0942044468d80272722205c3bf945713ee01ec03e862f082a255449541118026090c3358471094204440ad827b050a0c4c9708a670d921384155873b0256173c08187810a0a051c00284150595051e05a814c82571cec85e82c90222056c13d828506261b2400984e1055610541658147000904460ed812b02260c54142831304864b8436486ab015a004c053873b1782346c03e802700f64e4440b812f0efe0f2c28589f726921d642ff87dd065a255418e893b12620444510892a8257030c05c811304860c3497086c90e7604ac30685ce82b70c3400993d8825717cc73f82c9047d044e121866b0102088c294860b1a3502b639d90c520c6056c056931107b206dc075807d012e1cec08987af08e2165446c8f09077638fc99d4113815a4c441ec81b701d601f40959027181e044a095c48505da0f6405681b700fa4c440758bc90256056c04b873b02f205cca4585730bca08fc185415b815a0f640db807d20c6090c24282ed02b605cc0ba84d51a3505d65cf907482b7418c1ec80ad036e01f498880eb0e56299c12181138cd611c401982a122d202bc0618e3f20ea18b419d40ad83d607d40568a3d02ba090c1ec85fb012e06e44a58ac5090a1f3c26a8a9d05a605d45ed40ad884a02b404b85fb07b2090c364939122c61adc16981131d1102b621280ad03f217ec0fa809707b2056c0dc85fb13ee391c04b8243071a2b1424282b126320bb41428479044e458c3e640ad83f217ec4fb842503ea025c2c680ad0aaa121413d82b10c7a41dc1ea458d83f217ec4fb809707b2458c35b8113037205d412182d28aab391c00281f90bf627dc21281eb012e138415580ad158a121417688d504f6004c1658c03082b105474f834b1e411056946834b082902b604b85fb07b219943d7915f0159109623886431421105678c86791e05102e0028ceb18d20f7c657433b8aae41d218bc55f020e38e217dc1e110b6200420882fb1c2d0c463fe87ff223621643fa834285cb08ac42d8cc08597374436c8dd2854f14ac28442638cca11f20fbc6d9185d078e0538024826f178c98540a398221b8460d409d8b1a120a032c07724e5016618c831310821e3c02c852d14b901661cd8311063207dc0328059030a04b4189872701461c7419d809d003200ac23f40a380ca0e6c188831903ee01640c28727108217ec20a409d87a611f43648e91084a173a032c1f707360c64188806500b301640ed8ba127461552032c065013a07dc1cd8e5480cb02741cd80651d2e0a9c3df944e80cb04dc04e839b0312101c16580a326fa0194435880903c6070c74940a39d3e19c433c8e9d04f639aa032c1db073604dc04e81890626101c9be886b10da20248bc80a303c607040328e328147078c1a780a30382098c719836d1cd50b2e3c78058854f209c0fb839b07a6)) (q (ReplayFast.packedGroup 6 0x40f43dd851502aa032c0019033207e01e4a46405180a240ec05580b301622f0c81980af17663c0c7358085208205cc27084e5207e11247fc4173828e1f643de87c9006e03543978735016202ac6f793831102021c15582af02e6406c0c490311f7a086c02a83e70546063c19a847306522c747a34051815602cc0588bc3206602bc5d98f031cd603543978735028e02148208def09da061c7de92772706063c15582b51e8e406c07680510e020f9c21c864d2831061e05780b101662ecc7818085208213b40558bc3206639ac0648173118e1f1c42e862504a205fc0bac5d102e905ce06a87330e5e1cd40588def05560abc0b9417583d240fa064c599019240ec04290411cd616ac81e803d070903260429041019214542e1903c82e7224c8184161828e47b2064c59901aa021482080c90b5616bc81e8f851cd605848cc8fe921de1bec7de81f5076d032681c80ab016602c40b98fe9178640cc16e80c91e0639ac01b8073028e16bc37c8f8482e739ac0428161208103260429041019239ac7f481618b56061c81e40eb81d63d1a09acb8308d5035609a8f03010a410406a903d0a2a051c05980b1015639ac0aa8fe9178640cc0b081b902e606f40ba903a837b02148208515028e10ec3ec80370f7a1f14431888508d61b842a24173a066406c0b991db110105d63328e7482c304d47358f03028e058409a8085208202ac05980b101aa40f40aa8fe9178640cc0a3888302ea05f629f80bc82eb138409a8f03010a4104272903f114e051c6f78831208a4e943c4873682ab3c0c7358037010a410428a814702ea061c3e5880710f6220c0be903b02aa150c41184e109ca06ee7de93b1207d055604290410c2609442e884ef015e202c043881902a905f628a84ed25261b942a24135828e39ac8f687bb026a05f20c3c5990b5e12747c2417d828e02f209ac0d501923fa40659033010a410481e851500c2051c385904502560f74204948d085a2702094c0cb206639ac0429041207a14540a380b3016200f43f5806b0cde1eec3e291bb110a04a43858703208904a6042904110ca204c2cc80c91fd2032c819851500c2051c99a8549207e184c0bf8fbd00ea06fca4683eb20721e3c82240d5816637bc0be80d51e06032c14740d59bde02cc0be90430b8640ec2d58147010a410427680d52066033c7f48e6b030e06ec82281350f1204a20ddc5170e0d04d681d8085208213b40419043028e02bc6f786910d2e06ec81f85090a26150c3098251220e1e3c2e885e100820ddc7de8d3301ea30ec15681351f0906ee2ef88a721b2094206ac5c32076021482084ed010637bc059817d208616ac18087131cd603540dc862521b609cc28b903f208a4d4c2ef869082fb16ac0be931e8373051c042904120861f643899346836f058443d4187910605d60a3816082e739ac0e3901a82c346ec3ec415b828e4ada0aacf4701d640fa0a3c0852082051c2e1903b029b12dc7354147849a02160668f031cd6021492940eb831206347de80eb12250216042904501a23fa4069814d028e16ac344828e829b070c0954147a07a1f0440487bb0fca02148228e6b00b603447f480cd1e06034c81981470a3240fc0a685990b5e3e1437d813b1f7a035c408878f0312486c81c414d8c421e3c0bf90391f7a102493c41478f7601cca46812b8f1e40e2044c1531f09021673580cd1e0600dc0958089270a01ac044903d0a3a034c81982df1cd6016c0668f0300e603447f487bb010a22c40df8fbc811304ac81d80d320660b7c735805b019a3c0c01b80d11fd216ac873903f0a36139c4ff8fbd24a602163de87c90f7604ac81d80d320660b7c735805b019a3c0c01b807301a23fa40a3948d116240e40e08f8501e20224273903f0bc6108c0c38189010a0ee481840898112021c157818926ce40c20a3c51d0a3640f437b903e8257170c81e851d01a640cc16f8e6b019a3c0c01b80730256479c0688fe9019a034c0578def038606fc0e090391f7a3e148d893230bb6178492e815307fa471489781bb043a0a1a095c0d11fd204ac0e0812f8b5e3e12095c5c3207a1474069903305be39ac0668f03006e01cc8f341118e721e4c9eb40fb8e76430a074c1b90526399a03fc3210ed24eac71082e511d50126121802080532fdc7298bc8804f03a412180270cda004c03f810320a20f2c39d804908f2116c4e2872b0c621b4405680a71e5a03ec0208005071a1da484488e1111200a405e834902222bbc2488b088223441494d8bf8805300143b488e71172238444488df0c6200a43a29105022232245f692950ac617fc6af411189224092014c6310222246c5768aeb00521bbc3a18bc6822322246aa929b16ed03ee08183cb08b60aac1658569072603ec0a6845b0b0238f207dd0e31afa30846ce83210aed03a6121802700fe040c4e2872b0da23cb42e7407f8486009c336873b0f0214148b182d302220c04342804908f2271439586d117ee02b405384e1055601fc79683e501d206f436c80251b8231a46bd8e09161903a66be8ced184231ac5878e091b8501fe0208005071a12fa024c3d106260442013c2430026009c395864500920f444da8313272202540748c0f04fe0e6c10940498256009c322872b05ee090c073807f0c621b24355801300921bb40978d47061a0b341c9810301f5) (q (ReplayFast.packedGroup 6 0x6cc09b8ba505e21384822921d20650326299824c811300447a38fbd031e39ac001903b24ee410428f841e810f147c00187a88097202c781403d807a111c301849e808700447a381d9039e07547c28fe91f7a062c24b403da076184c8208e6b01aa00de93691f70eb5004601b80111bde010c025803d2076014c2c98447025247e491f80ed0be605b4a1e86411c1500f60088087008639ac01e8513280640fa025c0110096021e3109040809700440018037061217cc0218533009616f42c985f0809714cc0088003006e0c242f980430096500c283404b810e00dc0258043088e04a424180ff01d6234a043c011000600dc7b58def010d010e0088e6b0c2640f40709041049a145401e903b0b26010c27085430112220a043c61d0c464932021c03d207600dc008861300064aa491f8f0308921f6481f87c509ca52aa01ec0370022184c01e926d23ee483a01bc0110c26062401b8f03034e067c7f48fbd037e010c81d80872082079440391bb015f49b47354087806e3c0c0d6812a808700dc78181ad002203bc01b8f03034e3fa40cf8fbd037e0624008861303ca201c8dd80431cd609348f640439cd600dc78181a71fd2067c7de81bf0022184c0c481e5100e46ec8f680371e06069c7f4819f1f7a06fc0088613031241040f288090976410c2c98a2f019100de00885f50312184c0418043207639ac01b8fe9010e4104057824d088e164c91f85c50429021e0438fbd034204ae00880ef9bde187a043c0371fd239ac021903b0022184c411880723761f6404380e18c420042043c5c3049900de021903b00a60624008819b03de07fc7de803702a23e1201bc62f01c20714735805b00e6410401b87e501c604ec28a85130b32035481e4037a08239ac01b87c70f764d3c04387d9207e13841268449262e439a071c1c50fca1fc4458918b26960b5c1f4834f0746101481c40438022054c7c2804308b6062430980031cd649dc820862f1fd2125c403880523761f243ec8087270a13849ae40af806e1f643de87c10f922024043934f104613840dd408b80060fac16e9045174a40e2044d2031cd500f600184e109da0c24781401181c600f404480af00210226044903b000613841848f0309da022c82040118022171c735808920761d3c73a87930c9a1af4a0c931f087640f2072d08f09c204d201ece6b0022022481d818901ca410401e92771e0500f60a68189035a067c0d78fbd00ea06fc05e8def1cd6016c01e926d237a1eec3e084071012079429c88b105ae0c0c81982c709b20a32072c00321a9022e00184e109ce40dc39f8c6d207d0046044903b011639ac01e815d1fd2054c7c285cf0b3203f4057806b0f761ef43f288631042233400880e51cea1934a0c846d09c216142a7888f208223a485a8126815f022481d8003029a4e1414590408113000c86a808b0112170c12687db0b9d02262e1903d0b3239ac044815d02a63fa47c2849d0a9e4102044c5990b8640f473580892082054c7c280af01c705747f440af9cd6140478184f3207e02bc2598519087e103c27080ef0932494c0e087bb091e1f9442e88cd027e133407180e50e9618dc37a92aa81df39ac01b8638811316642e1903d02ba3fa424e808881d703bc07684471bde197c34180eb20cd04a6053946481d716c425140c98f8247ac80d408b81164104064808b2082164c81d814d0afe1704735803d24da1ef44318a9308d240f421e80d5a1ce40fa064c59309d640ea045c08b0a9d02be90b87d8811713840ae8fe90afe000c2c98e6b2076022c1459384811700f403587bb0f7a1f944318a9308d240f421c80110a42127c2cc85b3119a3e12042ce6b00ea37bc20b8427207240cc16e916c80a3055c7c2400381aa051c0429041019201447f4815b000640ec7359261007a1eec3de87c10fe21f2440480af1f7a022c79a91bd03ca3c0c30980cb04a240cc2e8840902de40e407081548117000c81d8147010a014473592610f8a22143e0880901aa03247f4815b208203ac78180cb2066022c12886131062079c82284090255022e0758f0300a23fa40578fbd03163d1c02580d501da000c81d8129028e021473592610f7621740459041015617440f4903f089e2f444289466815f000c81d8147010a39ac93087bb10ba022c06a9041015e03dc0c0881102e903ae001903b028e02140288e6b24c21eec42e808b1fd2035482080af031a03ac7de903f01ee06042e881e88117022c7de8189000640ec06a80c900a23fa40ad8147010a41047359261007a49dc3dd87c1237a3c0c3f888090196079481986130812094481c85d110d205bc0708f8481170624001903b01aa03240288fe902b61ccc3978735028e021482080b11bde39ac02d926124ee46ec78180cb0252022c046903311264f34818903f0a261c32001c0031cd5056e0e181c1207205564348f8481d70644075400380a23fa40b98f850382016c06a80852082170c81e851502aa032c819816123761c34818822502b601e403a903f1f7a03dc001415b81aa01447f485c3207a0554065903300b605cc7c281c1010a410428a816123761c34818815b129240e20adc0511fd2170c81e8155019640cc04290410a2a016ca4687bb02b505ce02d80511fd2032406a8147010a4104057886901e6053c81c833102a63d1c01c85c300d6) (ReplayFast.packedGroup 6 0x1da4470889f17de0144602855f098a174a02ec05d00c301045df8c0d1756012c0878a9a80bb29fc1e588f50e761a645d5405191ea0174028802080bb010401285ed11ea1cec0258a9b14fe17fc60690f5021e2efa028c2431629010e0218b1500a23054021804880a30674021c04b0b92009454d8043181a01042fb873d0e8a1d8c47486df115e2c7c8a390f5177d012e01288f5015a29fa023c00b021d010e2e08bf8807f0ff41978216807b1b8428186e1130200fc0538043001600f437086d91b1a029c36c80250dc2260401f80a7008603f436c8c9f1606002c3a287650db21b841ec80970d624c440fc8db880872e5c61f8c47193e305c54f90b901fa0f6404b86b1262207e462a403d9c6200f201fc03f069e001201fc9810db21b840538043007e21f401240438736096201fc6e104f100f62538bf4806f157c17a40118bf60f6404b80e91589003e3a1805d0cf90036018801f04a5000e006800320810036006903f001e40ec21e8e6b096e138c5c19418801f170c0078fe902ae40f4006903f00223d1c7358039006e00f41be4037808639ac01b800f1fd2166401f90d7049900fe0078fe90c4a073c0088f470072003481f903d087e146401f904100d61eec3e2886510ba22149be8819099a011c2a2403fa07a003c7f4800d207e437401f85d10a0220640db8f02808700447a38e6b007200dc006903f207a14640078fe920764e1402185990c4a012c82090dd0ba2206491d887a8097003c7f481cf001a40fc28c926d0f761f143f5885d110a1b040f49335008f1bbc2e890352089010e023929924c900de7c280372082138401fc00f25123fa201bc4e1001a40fc0078fe909ca138c781903b009e1c24082818903563ef40e2853300223d1c006903f207a1464030800f1fd201e40e78e6b049a00e4035808501c61eea007c00f006e00f61268003800650fa01bc0111e8e000c01b8e6b007201ac3de87c9007a148c310855109c21404025403d80223d1c735803900d61f1444287bb0fe21f948dd8037001a40fc007903d0a32018403c9041007e3c0c027803d1f0a03640e081391162010c0ea81db1f7a40e41f49214807b00dc01f8f03009e01ec820803d0f86003c81e800d207e146421f80111e8e39ac01c806b0f76219424a87490f8a22148dd806100f2000c6f781d9008606fc0ad81c31f7a40e40789323174a0dc482291f30cee00cc105879f01ba037c9148566808701ec006903f0a3210fc432849500c201e400188b105ae022c06390330a62411403286f3206202bc2a2403f80223d1c0c8803e806f003481f800f207a10fc81d803700861ef49308e6a806f40ec006903f0c26188482080371cd5010e43180111e8e011c006903f0006010c07290408087218c2718134807b003c81e800d207e00447a385990b5e4c140378f84801f0774001800f0b5600f499085910b5600442e185cf141a43dc0b1400f8a5a4922006d403001a3c0c0288fe900223d1c0c8803f001e40ec023808709c239ac9c29274801b0034a01903c801b01447f4804309ee410427080111e8e003c81d800d1f7a01d40df8089013614a4040800305ae031c0ed903905c60b7481982c1053a0a9204dc0111e8e01447f4800d1f7a06fc03a8529008613dc82084fd09c2003c81d808100061fbc0da83cd01120b5c06381db20720bac17187d52089022625485150876018402388b123fe21844ad400d8a52010c27b9041001e40ec254851500a23fa427e8081000637bc0ea80c705ae02240d187810c4605fc2cc85af1f0a070400640898a52000c04081d5018e178c40882f9003602641ff817a808714a4043904100a23fa4007903b00223d1c02185990b5616bc81e8f850a2a12a4932806fa1e249ba021c087208201447f480111e8e01bc021903d0c4e4f342e88fbd0fe639aa021ce6b010e410428a800f207610ec030806f00a23fa40088f47008e130c93687eb0f7621943f888130e92010c309817f1f7a01d406d81bf0316042c0b792150f3e42ac2b183210c76449a021c0872082003c81d926d0f82202428a806100a23fa404080111e8e000c02180c705ae02247de85e309b9022603a81bf0316460a037c00f207612a404d4051800601bc78180510a3e13dc20f4051a082022404d80a500a102be2709368814b1454044800f207639ac93691bb00b6000c312817f03663ef416b8075038a46b2044c00f207602243dd80ae81131664007903b10ca204c2d5903c80df01bc04185ab1cd61664007903b00223d1c81e93850fce1eec43287e524ca029485f812e80df003c03790e7270901be008800f1e8e01bc7de818f1cd640ec023927509c2022204dd0e72079003e0088f47001e3c0c06480d5007e06440c78fe900de3ef2007c04f000613ec04d871d089211fc229800f2082147c3168550801f000c27d871d009e026c224847f084219342bf80111e8e39ac01c81890dfa439c81e82ab010212c403587bd22f6203c08680d7001e1ebc118901a807f41040088f47007e39ac070903f240a4d3a070ce6b01d641040088f47007e0324873824d01c103b629d817c81d7410481d92771cd5038627792748193500c064904101ab13cc04340c99cd6032481e80111e8e00fc224859900d61f14442812f233243bc28a808100223d1c001849d0df650747f48fbd2072))))) (q (q (q (ReplayFast.packedGroup 6 0x260a033c067035903c6078802480cf029c36c802511c2210c353806681e31a9c4dc4067937201c41e386ae8013019c0788009035d03c60788009035606444ac92c1100222cc0f089651ce2251a078c6e5014e26440c88a45035603c496087fd223604ec1a18107030d04ee0d592c10ffe21640f087f4801303c42e58191014e0624004806700ea01e4039813b130625bc48280d9034a157c0f08d828277066c0c880f10312019c0cf85c70276063c0838ea5033226ca0cfc19b0322062403381a1033e063e5039009138e063c44e92c0833f01d40398a5b1d4a1ff44cd911b2599066e0c881890012019c03a80791212247448a92bb114a200449786d91a1904ee3c985c70275062e51986d9146d06260c4800900ce029c2ff890512de068c06c4189833e03c4033807500e6062c0d987930312269c1e5928b138e296c08388c48313062c0d180f10bfe06cc0c5807500e6062441c87ff033506262ff92cd031106ce0cf80f10e7217fc3c981b5013e267c1e581b3259d06d607885cb01e2062c0cf8067036a269c4d792c1020e1ff444591510b8e26c20dac0f10f261ce41e592cf0bda06cc4cb86e31349062e0cf80f10012241c3c983cb2516062a0d9c5db1f1d062e00485ff124203c43c9819f120e1ce403c8073122a4b3c2f68911034224644868fed08c214ec0c5419f833e06ae0048eab125d067e07885cb033e01d403980a70bfe03647549008833f068c0cf41a5814e25ea0d1d2c1100222cc8a3419f81e20024033807500e62424053819f12dd06862e380f0833f1a9c42387ff14b6172c4e3419b94b60622004c0f100ce1734004819b004500260d0819f0a52066c3c9874f0e7201d403b81a300121eb47e381a5035506be4a186e513a106ae053809100ea01dc0e880710356182c7fc9291011a3ebc06382f31f8610240d6c9d10db2272a0d5c775287643920d2c38f1f8900260d0819b033e068c0e885290e9e029c39c807103b600243038ff11c3a43940468be72875002603a80770342066c0cf81a303a200247e6878f1f9e076c294874f014e01c430885ef034a115c04680c705e23f0c38581a792ca1b7c53141a588aa1ce403a80770e6e06941ae8fc4834b01dc03a8fcf287611147dd878714ae4d4c33c8fc883471e4c3a7825a8343067c29485e303aa10620cfc19b0f261d3c03a807900ee067c12d8fca833f066c0cf87930e72068c0d28780833f1e4c3a7807900e601dc12d8f0c833719640cd419d8dc627d20cdc19b0dc61b74531419b93f61b644fa41918b9a03c2033c06701e2029c0c84199a5be1a9a0c8c07100ea01cc2e3839f0b9606444c18a1d13b2281c2ae8ca113661a9c422884711161ffc7a68fed14b628c44f581d3123906462e5839f0b8e1e6c038818f114a21240c886a7194206620c8c18f1142225c445897f12e625ec2b18f4d282e06444c44199831e228444b888b135e26c44d5855f1e9a505c4db81918fc2295a0c7c07500f24aec8558a04831721fc27841898b9640220c3c5cb142d03c653786d914d1019e03a8073014e061c4ca80f1137e1a9c42387ff00ce24e452d8197143603f450681890e7a17ac87a896883131ba452a86eb08ea2802033c06714aa1b6c534406787a61e5c03340f18f2e029c1e383f30c0e28b40c4893902f24b0c30583c10f221a1c07886728313265403a807325163a8450d4187814e061c0c4893d0d0225dc37189908313029c3728990830f0624328818b0e9e01d4039818f0b96064435389af020e296c8988186832301d403988470ffe1ba452d8e3b141d063e3a78d6a83171d3c3748e3b124d062639c8797257a0624480868112221b8c49a41898b9601d4039818b032e06243fe418b820e253c34089e70dc6285a0c4c88b223601c489a833f0e4216144cc80df129d061e3a785c7073e133c4d79151136105fe370810482fb025c15887ee8207090c47140898eae040c3cb83f30c0e183c3068fe50fa20c3c67d8201011100be54c802f078105ee1a1817482ab0554019417596ee04120b9c9a115f63dba0b7d06d20f210247fd416187ee0e1c352415b939e47640568fa882ab086c10c82452205054605891e0829b120c02782d4828f19949ab4031894612940188394827f215c243413b8eb20f2c7c783fd1f1a07541fc879082730bcc391413780aa0f9a09ad1cb013d04be36c8db28257149c30b412987a21c6a087c1e1020e043c8a8889110b6200441d8411081a385c0cc8342823b13a489a410f9c4a118489e409d88960272086c647052d02bea2e80ae82175174491410580a2308207fc85505f103c60ff81ec81df041c2af8a4e81d70bec44840e980161da2072c22b01fa1b3a071c243004e0082070c37f2011037e1c58362806f222444f803681bb1e4c3a7857881b70fdc79f40d996ee303206bc73b21e903563d9940081932ddc02840bf8ee23d62057c5f7017d02962e48b1c813704740a987f681174b8401040898f2e502a043c3a9257d02163a6831680df0cbc1a2406b8c8619aa032c77d0e6d01861e582d5154e0254150803280bb081c0f981231a950146020802500ba2eb40218bef00a230142af8bab00962a6c0b480610eca238444f85d480c329fc4c987450e8e28a45fc8b9d00c2040c3574049815a012202ec02500ba23d40328a7f0f2e009a032c0430082) (ReplayFast.packedGroup 6 0x1c0eb813b07a239d4053878b083637dc0a687e283db26043cb879c829b4d6c7a5814c83cf4e34a2b4161930201743b0800707a2035c3cb80a70da6155c9ca8433019a1abc1ee82d500d208ac35981ed0eca454c0f341238a6e02dc6a3405d9302058430181230eaa075c06b879707a207d430086050d46294c02e81f1018e10dc13a843503e616ea0faca5307a20584301879700ba07c43c7843283e3181418741618246075c0b081f107ba0fcc1fd898107a207d437f8a530912031c187932b011e27220fac1230eaa1d840538a530912230c0ba8747063e1d9c46f883d06ae095435086a30aa64cac67d41f18f2e356c4c0416183ae035c1fb869521ee05820f7c06903d3029c0f441d783e21aac0eb8a5309122604034839b0f2e0f441bc930d0e3622f40ee803d0ab236ea0ebc1ef073634840f8875501ae029c4ef8603040a1714481841d0efa1dfc04881f5086a1724140802d155a075c245816283eb1d540f985c90a0e029c9ad85b683e7048c3028bca83e307bc06b83f70ac20e2434583f520e6165c5568537050201ec21a862120bd07be3b086ca83db2e5c5ff8a95174e0c940b491c28123029c04884de83d310d411581e883cf472c7588c2281af035c0f3938f1301079e30481e707361e5c1e88d5b09961e344d4405980b20d7a0f5cbfd0f2107a62178eb1186a31720f3c0d71301079611581e2835f06bc58a40d781ae17fc3b086070b9d078e053811682371d8419b876311c2237c41a81db08b6045c21481751342078c11587ed0235078e36f86d906a23e9208dc11b039a3e720edc76311c222240e8c761085205d40e8929b0dbe3e0a0e8c761085205d494d84810db22a1208bc76102ea3ac419540d78bd64e4c2b6873b0f2e029c32781d103b6035c3328a0d02be057408b886703c60fdc3c6833883c70a0421641db8bd61cec98040d78bd6035c0858f7a83a31cec95e41cd8e9237e209ac13501b1071e07385ce838b4fa48a58398837b364c6ca41198daa046404541bb8722195a035c47300d506e69c983c8836f117458c86e500a106ae0d5832f0e761d74362826d0caa11449ff41b58d1a08ec13741ab8c9206aa0d6c6df195906ae0d580e911c220d40d680210456472c64086d918fd06b60d580e911c220d4010822b239606b444486e3191a324c7f680bc836717cc26341ad835619040458013036617dc0d641b381d2238441a822b035f472c10f41ad835603a447088350c82022c115834301fa19048a586c5235106ae05386490d1d006e3cb8757078e1dbc1f9860700461f4430781811e8a006a0d4c73b04f9002600488b0834f00248d641a5801245ba0d1d083199642220d0cff720c9067e08384e9068106761f684630b0d02a60548c0883370a549664197821e40a46d5410f8dc2043c2e68da2821f1b840538c050322172c6b1818f0c9a1ba45b981a90cb22bdc08785c71b09064637081910dd22dca0c8c6e119aa029c6028a3901be314c18f818f0b96358c23289db1b5e18cc3a585c7209e25420c7c1cd0179062e77d8d6283132dcc3748daa830f1b6c6d841838f2a038a0bfc0b1016607f203cc6e100f105e61f9813b8f2e356a078c71b007901e636c8da880ef1b945ba40758486193a031c021204e018c04540738f364c32038ceb1022900be9ce83428037060c0c0801b005d004607e801080cf1d840bf400980121b6c53186e1001300240338407000a01d403b80a703362384421807107ba0ff407886d9075626ea038c13b00e2295c0cd88e11182210c3fd80a70012019c203800500e603c436c80790dda1b7c36e93dd12ca27ec3ca817880e704ec39d819b11c2227c42187fb00ce01cc37286d912be0f2c0c88e7f14824b043718189125d01ce053806714c61b7c039896507961b7451d89fb02f302b4686407980f201dc0cb413b9d4e2922038c19b11c2210c053800900ce101c0028071031605e41fe818f01e206744eb813b0c9e15c42b787af030e068a09dc00900ce101c00283fd014e04ec2ff829b001106760cd88e1014e00240338407000a05e41fe818b0ec2068409d85ff0b9d05e6004819b11c2210c0538067080e00140cf819d065e063c362838d0d4901ce0048067080e001403a807900e6285c53189910dbe4aec52d86a712ca28dc49a89bb02f24fba0d1c6df12c9067e0048067080e00140cf8f13034300240cd88e11086029c0208067080e001403a8077063a0cbc0c7864f045638841d6896c833f00240c5819b11c21d842e7800900ce101c0028759014e17fc504813b0d360cbc8e7419d8012019c2038f130009062e0cd88e10b82181c44f807500f2062c95d8eac80cf019c0cdc0090ed201040044199814e05d2033c1ad00ce0664751418f8f42262209dc89f108601d403c813b03361a9c0c7419b913e210c4d786a702750666053819911c220d43fd819b132226940d3800900ea01cc7859135045603f401080ad10ea24d452d8a168337298c36f834d12c906664dd80a711c2210c35380510011065e31b86d6831f4aec4d9413b80ea01e409d4067835a019c0c74191913e064451985ed0339064603a8079257617642b18a130b82288a0c7c6d9001201a452481870db2078c47087fb00ea01cc3718189125e296c0cb80fd142602bc4fa4189815a27d20c3c6d90dca257a09dc97b2576)) (q (ReplayFast.packedGroup 6 0x39d401b86e113c622244b18186806f029c014802d007e099407488e100961b6447f80371b55012e6b780371b5100fe0058761091200fc0ba804b0db2329403f8ce08097002c671807f194d00fe244800b0ec205d409286db0dc201fc656402d9302003c011876101d223840cc88e9115e20d47b784291c6203f401691cb045600fc639804b071a1aec01ac541006a186a025cb89064203a446f800b134218dc51081cd0abe2dac3038b72807f03a447088350ec200a40078023033200b48e5863f085238c407e88eb10b60adc208838d006b07740a4402d805a1b940d6402d96661b64598400f801e00b4060800b0bea1e540bb87611cea0e341ec937f0bea17143ca8177010a00d46fb90c508fa00fc1fe832f01e2188423387e2807f171430285ff02fe15ec98f81a2806b18142fa879502ee17fc365845f0b3a17f2016c0c1001e1e542ff80e911c2222444f802d0c020f347c78165006a1b9401f85d52272157c6ab403f805a180400783cd1f1e1e542ff80e911c2222444f8165006a1b940c781891ac636147f68f9f1a7100d601a818f16ae2d947f68d45169603ec5b7403596aa1752016c0a7001e00b40258b14805b260407488df224600b401a86d90dca10a42af85c503562da45a2914f170900d62ff8b70805b180401681ad166500b64c085ff145203a44708835239608ac470888911be10a401a904f08b61fb494a400f801e030404780a70b8a06ac07488df2246002c01686e5007e01945898b1b282e2c5a032c37f150229eca0b8a74807f00b437286d9011e2d7a016c08f014e1714028802d0dbe35e4060800f0b8a06ac07488df224600f45848aef282e02f201ec0a71df60142016cb6116d6327c542400f8b8a030407488e1001e029c047803d036e00b479486e908822d82016c7610141003e007808f072d003e21a822b011e1e542ff8085011601c407486050c020ff44708791106a0d0c016800f020e08da016c32f010a029c016800d007e06042be911700ca3e3a007c08f086a08ac03880e911c220d419e871f010a1e5404583fd0f221bb41978601001606ac569800f04aa473a038c08f00e210d2045c08f086a022c0058070811710d411580a701622384074808a816310d41158835035d023e3ca80e3091218840588605011e180c2ff85bb018d023e06080b1011e1d843658795010a18842f985ff0bba100482f82fd239e1ca4926838d051902c62f984d2811f180c3ca845f0c0a17fc2bd8bcb011e4a9c11f40a1807a22a2038c22b00e1022e416811480ef01dc6da40858e9e1d6406087550596035c05080bb0bfe1d5c6c3808b0e821c9405880f901fe1a642b48107010a38e4255408598c236440428dac81ff1d3c3ac80c101ae16fa07cc0c1014e23da058c759018202c206bc74f0eaa0b2c06b8dd50c6e1d3c05d85ff0eae3674053810501161d541658d870eb231ac799888711a2226418f87410e5602f4248857722a2168c22d80fd022604cc333866b03f23f9a06bc0bb0dca02c436c87950e9e009c5c5408b8e9e035c6be808b0dca2d8a045c0bb01f21e54071874f01761e5407c8d7d004e022a07cc74f01ae50346b940d78eb20306014800481771d3c3ab85ce81631d3c8ec40a18c6618dc6e5409998d2366c3148e2c8123017401491d881171b8c696405d8e9e38ec244404da4ae1a2c2b0402980ba1e5c07180c1005220941fb85610d3a16bc4f6402981821804014403596e202ec2144029805201747bd80d701f21cec07f80350166024488681d3014e1e5c09d808b08b64ac42654035805201747bd80c101fe240c06b81d3014e03e439d836f009a443401a845b0706022e02081db0e86268201acf7b00ba074c01480d70e7603e407f890301820dbc02680350a12026400f81df073604b435d404d8a56024201acbf7009a0a9c1d74029818203fc48180290ad60dba014c0ff1206030407c805d1ef6074c05380d10236022c0d480350d8a00a41cd9098806b048c08d80d701f2017439d80ff0166024406883191ef602c40e987971a8e028401a8413050613fc333403584920a3c35f86650069048e02e80f91ef6046c18c80b101821e5c39d8c730cd6351c27f8413050e04042d2916682370174320853302e5030607f805d1ef6074c06081e501ce046a060c0f900ba1e5c1fb81ab02460302045c73b014e022c022823920ce163c835411b8082029c08d813ba8b6078a060c0d70f2e03042cb40ff80ba3dec0e980fe822f0dfc05d8af681ff03e43cb83f30f221cec1e380d701fe1dba07cc0a701ae1d6402087410ec62384444872b00ba045c5b8813b045603f404580f88277238444480410eb21cac02e80a7022e3dec11581d310ea19ac22d81d080bb01744c040f18a621e4202ec35300b901a62818d7080bb01740bc898080bb26040a6813b0ac201a4053879707a201743b0800703d21c6c0b081d703ce03c4307860d06de0c3c2f44161829a04ec3cb898107a21c6c0f5829b0c1a05820f5c7970a960b0c2a6938f03d5053686b80a7130205340f3879707a21c6c09d856100d201743b0800703ae08041b780f083af2c14028837f1ae1053609d856103dd04ee4c0813b0fd207ba09dc981062607b486b89810fd20174053813b26be14bc97e93e521961d5c283877b0a7904ee02e89810f2e0f4438d81ed0ec2) (q (ReplayFast.packedGroup 6 0x1dcc06e8dcd0d96001c3d386cd0c56178c85240af8912172c057412783ba50dc3d540af8b82363c6e680af000a411c0b2862a815f0cbc2b680e5019e06e423b83fd158d004e057810500260372082c00f1af902be121806b02ce17042e584a30096193c07385c9071a367416581270a9e416a010cdc91af2008415091968043008405786f101fa029c6ea8105102a05ca010c1670b820f2c01084db1b9e36640258491065e1d4c0968d4d0a9e0f0c1c79086804317046cc93891baa029c082802101d208ac12788e111d2227c457817301fa05dc58585c91b7e04ac00285eb1cfa452c01941778d1a17e40e241739c1a03a20b3d389065e06d44eb40eb845603aa09dc74f014e4c7c1d9813a82c3333c36c8ccc8023472c8e8822b002105662ff80048143028434f4137814204da0a6c0a11bf5051e05081468293028451a4141814213d209dc0a10ebd04ce0508332825f02840a0412d81420c1a091c0a1079d046e0508700822f0284a45411581420f5a087c0a118b103fe050935a81f7028486240f98142497a072c0a10e59038e05092ce81c3028430f40d78142095a06ac0a122cd033e050932e8193028492640bd814247ca05dc0a121e902c60508780815b028439b401f803a007c325408f8bda001203cc16928d901de58c86e5182901be3e4808e80a304b4025403f8f360f4c07d4005815a00fc2e58004807f00140cb818f000a40a42e6941b0b8e367c6ae86c71b021ae46d340358d6a012a002c159000a2dc4024807910950016002803f0b9a00d403b403f806a001401f879902b100fe01a803f109e00d46da86e3004e34ea01fc5cd000900f6232804a806b0ec401f803d006900fe2e48004806b39046b04005807e029c808800519aa301457b81e1032e36d477d8d630b824b946c24005807e035c80880a7006a2a440f080051746063c3db8541180e043c3c98bff00a20f7c3fc8b9280a3029c54881e1154100d6002901101620784370818f0a821edc01a861b115620d48148c97248e172c03440359b5a326c3728b750dc634ec028854103c247441598838800b001401a806f2052367a037c82b006b029c05e8025076201bc002803f032e03240f080bb106a4b342e59029006902f605e8004819306448148cd0817722ac05d40bd8db2065a05dc18f1ce2065a037c06f18a61b6462840878796228c1e0831d02ca021c19e4005807e01bc002815880df02ec03781971b6901be05d806f1b4a1e4c08787f91b3d01be05d80bd0192078409780a1031e15043ac83fd065e1e4c08787ad0c3222cc42d8355019e18ac451806f01ba1a4c06a40cf8ff22dba064caf90f26043c3fc8af2817b00fc66b8793021e1fe466840bb807e03a447088e9115e003c0c780bb0c56059405e80cf0192035e36c8cd2819f03a447088e9115e003c0c780bb0c56059480780bc8193063c07488e9115e150436c861b03c22bd205ec7fb007e33546d18af71b62268c71286db01fa34e40578daa81773eac0c780e911d222bc01f86e5166e2db47398a7c81631b6457a4041814219d201fc03f0052056201fc041014e0e2c92b86ab0b9a171c025803f01b202c4602403f808205c42e680bb0b8e00fc6c28c9925ce041c57b40bb8b9a171c0208171007e02ec578809f167e35fa05dc5cd0096171c02092570d560e2c058c8250ac20fdc86d86ed085a0c041934085810a133a028c0fd020e02bc6b24041808202c4014812e808302c40208db5068e36aa020c0b11b6a02ec6298af7008201440c540bb814e3012058c5cd080e029c058819120522ffa058c5c7007e02c46c28c5303362bda058c0b10db240a46d4403f8b9600fc6b140b18b963e4402584650dc22bdc0a2831f18a502b636d8e50805b1b6c01640a18e761ce439e800f139d023e270880a8117033c104407181fa072a025c7db0726012c73a81830d75014641680e50c69012e35d8e750726029c05e86d900a230c407488e1106a07dc0568acd009633f42e080af01fa05ec11581c680a3029c0128041105a18d40fb822b01fa02b443a8acd009633f201fc79b0e72159437286e30dc200fc6938b5b218a2b7a01fc5c70e9e0e7c26790090aca39d437085410dca1b8c6438d5316b6349c340865a806b1b84281402d805a26b43268e75006a1b844ed8dcf0b16171c6cc4035801e1b846ea402d935a1b8405380250c9a26744be8dbf088222ac8a3400f818203a447488af007e00b40078029006a40243da80510db22b8c0f08e7119f901468048d7515ca078494f80bc806b1d8400780c1008200fc01680a7007a00d40288b0b161238c431b85cf16121d0c053805101d2238444488df0646181c55983a5022d00d601e800f005a1b6457f80c10ec2003c053802d01d200f406486d9071a23a44578e3101fa00d4566403d814e00f4025cefb16ed00fe3b080a702ea003c01480c1007e03a447488af008200b402580e11df6451c3da404b8082012c5858ae31c621b94009816680971b6436f801308f500fe0168e750182010407488e9115e00fc03882790052003c053802d0ec2038477d804b0f6901c605380c880cf1b844f1403f805a029c01f4065814e019a025c1e10c361504454403f8ec21b8436d849302e900b601680c0806f2d843748d70805b00dc024802c806f12240538029005a00fc13280e911c2) (ReplayFast.packedGroup 6 0xa46e081e11baa00443718d4f008a012c07e940f1ce1011e00380a7004a004c1e5800b161a37040f08a6b009615041178aa10c360c041ee88ab0ff620d4121808700d60b5415083c9009e2b1a021c0071eed00a6003879500264764003801580823ea2009c0070022004c6e087951f52009c8ec4013800e32bc053802500162c340f080131af618a447292e7000a181c6cd4013800e00440058b0d195e101c05380250026102c00380a7004a002c5868caf0022004c1ee80150047001c8ec4015808a039c085815304ee057c1ba4013800e07841908837102a4762008c007139d003e00386012272366a005c15b000f03040038011001e193c00540118016003c23a900501d2238441a80a70ec208ac124801501fa05ea003c0071ef5002e4c08007800e10d41218488800f004412082350486003c060800b0b8217dc3b08013173200a41978043000e05940118593019d010e00780c100520cbc00985c9071a0044121822b01d2238441a85c10096029c02380d91b120d0c19e80fd0e42200c03089c31b6e050c2a34007808600a40088243001e001c0608235071a090411580e911c220d43fd804901fa200c0b540438052004c0078011048608ac06080e911c2227c41a80070b82029c0238a9515d20d0c89c80fd000a200c73e89c28053004c00785c9000e03042e08011048608d41c68241045603a4470883500960aac05381350086200c00a80230b6a116c8e28547008e029c07488e1106a04d4475885b11d222bc4738873001600a48e5833d1922328c3908060805300a40238007014e261c5dd88ef174e2fd46088411278a186c2d382dd07c614d40d240498052029c023834313462eea021c00f018203a447088350ff6001c01480a7008e03f44178343103a2eec54a8ba714e20012011c011048208d400780131732030440181091385004e00785c901820e340088243045603a44708835000e00a4053804700fa01ec494898b06860dcc1824011801e015c00785f701821704021877300ce0aac008826700920054009827b0045012600780c1071a002c02587610b26049a009c0c100ce0e3402187610d960a42008c0c1071a010c033876100221b2c1444011801e03041c685f7000e170402187730026019c005804b008e1d843658011211245dc2c98149070223c43eb4043801e019c06080e911c220d40058029014e011c1368a5300860c7402485b510060e3407e8153050e0cfc1ba830108862eea024c057001d010e0078057001e03042fb801304da1d741c685c91e56195c4fb81530466200c1438c1904520afc38d401380ce003c0609455002611dc23785b500861d74136809d01ae0e3432b4043801e17dc2e087730026019c15587610d96008e060800b00961384003838d030a1f4c25f4013800e1de406e800f0b8217dc053801321ce141c9288521100602942ab401380261de406e8023001e0304072822d04da51541c6882f09a20a1c0868d1a8047003c060826d0eba1cc439a86a90856149407085568027019c00785c10bee1d843b986cb00230304005804b071a068a003c00f0b92004c36f80630092030407488e1108620d401480a7008e001c0118bbb00222ce2011c063000e26040098049001e030400580a700fe1b64021400780c6011c032801300c6011c6fe800f018215fc0238006802700a403180470092003c011846f08ee030400580a719c20094525806d16fe01fc6528be1046a004a036c063008e3122011c02300924f9c007806d0ade15b4872402380e2008c024800f0bf2473403a806d0182025c049808d1732099c9f88557018a1e9204bc00f00da17e4024856f0ada3a0203ac3d9012e19a2011c0710092003c2fc91cd00460dec2b7806c804708ac0318047018203a44708835014e008c03a4063801e01240318249047211d40908014809312240248f7a812b0cbc0564075877a472c78840718b92003a033c075001d01960118b2e80c7018c9c9811880c303a446f9123229d011e25a800f008e3d8c26493890796002c07488e100ca019c22d865d045601c4237871b00c215c43268ab70eb204ca038c3011ec6011c2649389001603a4470806500ce116c32e822b00261b6c2e0864d0dc226746cc87e90e8a04942e48e031b7d004e2fb80130909019e2fb8f63008e1324033804700ca132407488e11ec6025424293a904560a7c0388a26812b17dc7b18047079613249c4806501d22384095822b144e03f44018a0d045a3a042b8809502a904ae7b18047079617dc26485c1065e4e24005864d0ec20b54166809505422e6400a80cf905e012c067815f0ee6049e36581a280cf0f2c03382c11f19019e130850f0a3e0384369401387962b1415080130fde0384069817c802711bc0094047808e132407488e100ca210c41a8f630c9a1b6c68880110421011e36d84c90dc2019c01481250bfe011c6df406780ca132407488e1106a237c00288ed2396019c329812680cf019c37085c10f61019e26480e911c20014444804b12c6019a00ac5f7239a0052093c745078903764998434815f03bc002402185720c4470b40078db2001a009c4770731001e01080131ae217046c7804b0b9236ec24480af1b8a18dc2488007000a04f42b18a590f72225c6e688ad02e2049c30b40078b82363c02580af1b8a124431b84890bee)))) (q (q (ReplayFast.packedGroup 6 0x441c3648025004201740058036804b001c02e802500ae441c3558021010a041c9cd80270e3e1c8418e832108b216142b080db111a1bb412a804d117219f46554027800e009402b810700ba441c0a2833f007a20e4447939f22a21b240308d8e801700b400580ed00b1002e035805d00ae00840428025004e01ec04080b5016e02e450c89fd137a0374005832101ad009e003803f000e1d3c1e8848d07ba01cc02e80250042021406f8459004e1622039c02700ba015c0108085004a32346958079015d009e00383d100ba009402b8021010a1d3c01380a711b6041c2e38a191aae34ac06f848d015e310c1ee81691485016600383d100ba015c0168021010a1d3c0138025014e01dc46d8107143212341ee805900e6001a03bc00700d60f4402b8021010a441c013879b00ee2b0c21883fb017e3ffc9818fd7031a3c7403d890f02920c3c29680c080ef01ac0ae8f5880bb001c0128057005a00843a7879b1c76025c03b930d03ba017430d80af1156222437083e100d101de003874f1c762602035c0070b9a153c73b84ff0532001c3a783d1091a0fec2e6879b0152148c7148ac280b3001c01281dd00ba186c05788ab1086175a02bc047004e255a023cf81000d00b600385cd004e011c0168afe808f00b4023404b8e961bbc31b809310bd011e00385cd0e9e009c71d8916805b001c01685cd0042021404f8025201203bc01fc0af00b900b600385cd004e441c01686c914c100b600380210b9a00b201ac6c9000d009e003879b00b100960128043014e009c5ec86e317f1009e00380a70b9a036401281a113b60084013803f17c62f5c01a8bde807f001c05385cd01b203b401389db00421b8c5f78c1b220a024c44688730aea012a013c007205200940538021033a0fba012c0a7004a1b6400380a7004e009401f8e0e804f001c4ed800700ae011c053879b00d6009c60a406b800e008402185cd073e021405380d900ae02bc0358047012e01dc54b81bd13aa2ea203bc0070086173405380d90f3601dc0138bf480ef025c3a4809327f2167a035c00700ae011c02180a700422a3c5f28beb03662fbc73b80d9011e025c1cf8e69010a50aa02bc007008e1d3c71d80a700ed01262e68006808f1b84003839f008a1b1c053802117de00f40218bf918361d240499124808b441c00340438b8e001a020cf29160900be38880068053435498f80508047028474b80158142005484440218b96001a00dc0070ea21b0c5a18e10800b023c0024015814a421a009cd890dc2362a008c071246e20a2007c6c7000f004401080070b82003c0118243038d003e2e4800680170f449c8830f0479001e011819900d6002c021810500ae001c2af800f149e0052007c06b020a001c010800f0016015c02280430082006c01481650c560474009402993460aec3fe400780c2001a007c021014e05d4035800b0086041400380af011203bc00a40078176003c36f806b020a011c014800b0036010c067804901c201140538175000e4544075802e81c301ac0058105001e1b7c01487e90026029c0ba80071c59033e035800b008e01ac08280a702ea001c97340bb801e1b7c03580290016010c020801502b201ac08280a701de05d2020c795008100d68828871012600d402540af811e02ea038c0f1105101b6a24866500aa1d4c03687330b9603e2036d4490cca09dc03680af066230f43a983910e6a04dc19785cd0f2619642688071025e171c168850b01aa0012057d4490cca01543a9809d0159028605780a1019e3a6a057c0af1d390376047850a81af08ac0cf40c1a1023a6c06090868123024405640af815e424a06ac5231051012e25e804a819f12bc02540c1895a012a057c4b10095029625d804a814312cc02540998972012a04bc5410095024e248804a812317442be408d8ba245a2002c5e70009021e2ef80048107135c002407f8c12001203ec5e3000901d62f0800480e303dc9b7406d8ea606ea035c6d9001d0196053806480cf192c056406581fe120a031c0d5020101863038004800f001c0894057800e291a024c00721c5011e0038d9c808b001c6764043800e2c3a014c0071719006e0038dc2802b001c6584013800e31aa007c007014e0094005801319d6003c00a8caf005235ec021801b02460262021c007002633ac00a8caf005235ec1e380a7004a002c53580890d5e0262014c007002a32bc0098ceb0f2e0f1c38d8090802b00542e08007014e00940058b0d1af602bc0038021002633ac05091d88043001c7d44015800e37540038015002633ac3cb86e50dc62e2c0948d4e802b001c00a80a7004a002c04c8d7a802b001c0098ceb14d61abc1e88fa8801f001c0058b0d0bfe00140538025002a32bc0b485c51b3617246bd862922a2221c895800e802b001c00a4013800e273c00380a7004a004c01083fd065e010c9f6816500162c340148dc103c201146bd862903261ff488d888b11f90116003801300420ff4197804327da05940058b0d005237040f085c11b36011430a8004808b001c0218dd50052011a010c007002600846e080158f2a375437180151a9d0086003800b161a029c01280450c52078402480211715012600380a7004a002c5868045139e18a46348d7b259a20e43ff8e170106382418081030131011600380a7004a31a418f800b161a) (ReplayFast.packedGroup 6 0x30f49e78287027e058a009c00b001e100c04e8003000e00847b2847d009201bc1b380f9017a045402780431052058c04790d70026021c2854013801601bc033400f8016000c03c869d06e9000e005809d0042012430685230a62001c2e1808507fa144406180b30022047c7b2847d00e601bc17b801906ce21a400180150026017407d800f00360a1a00cc07f0c1a001c010811f001601bc07c80bd003e024200ac05f00160d3c00c8015037e07047b9401980160d3c7c58fc520c20ba41b2401585c246fa009c00b069e3de47f792311f610046003802108fa047c00980750021004e0ea808d014a4eba008c011016a0084003844d1eca192a000c007008a00040098e93006e3c52009c0150982004c7324015800e011474280371e1d004e26088f31c0d00067aa8f4100023cec4798f5080230084003847d023e01cc005806f012a4dbc07d8980801b001c00c802b008e008424140078092001c03d8081015602e414c85570012341c4f7809713f9001e0218073001600441fe800d263e496424d8006801b002c00884030086012402880d5001a002c0288013019a0344024802f0a9e00441fe808f002a1434039800b00de029c0a0808300fa01dc38c809b03610056047800b08020ff4037850d059e021c08b400d8016014400980cd01660124017854f002210041fe84030086011403782770cae20a40479187001a0fc4041850c801b002c022801104ee014400980cd0092010c1fe80b3080620a401f806f0cae03442a780a7001a023c039800b00de029c058850d00ee021c03e811b0361004e05a8043009200a2008c043008a01e434480b500a20124039800b00de05446a3400f814e014401182630cca01547b28bdb04a5002e022800f001601b40ec80110086053c07a80f3223202b2008c011048631cc01a82ee8023011401a89808017011c01080150092002c021801100121e8c06a40118022004a00ac07300da02d4024801500121e8c0a8809f00920054004854f011e054405a807300da029c05280e3015201640b1814d0262122c00e8024802b0184024800b0026002c0248043002303b404b80a7057a31346ab8d8f1a620c7c374803d16d605140508aee801702d42cc931f004e024c039806d002a01240538021001600b42a787a302a2058c0088299005e05bc02b80d5011e014a016c0b50b324c7c005802100da029c0b1801100a1002e01080b50b324c7c024800b0a9e09aa005c5990042002c05a931f004e024c74b81cf00e601b402480a709c2029405480890132022c0288bb31eca3c64080834b050e0aac999400b839e02d498f807300da012400590d700fe01447b280650202006402a813f050d009e00a80b5009200c402181bd005a009c6314031814e028a016c02100e600b46db8d6d1b8a38b40838097160200242a780a116f900b6018803d1aea1b940164031863e1ba40168f4301fa00c2016d0091aea2d7404b80090a9e03ec01640318dd20c7c88281451122216c41d8f0b04561b845848b87197a4ee200ac015008601a200ac031016a00cc00a80388067008402286ab014e018c2ae803300b600ec18f804b00d500ce2ae80a70c6600f43709105009a3ccc443403180661b84018405981a6016205ac00f0089014e0718980805b00b4570401180a6047c098847d014a0192005c00b0021022e005808a800f04ec00340af8272001a054c00b06b10296088800681431964003409f8016091a04ec715000d02660058e048113002c0fd408592ba001a03cc7ad000d01de00583da80e71e4c003406f8ea6001a036c74f000d01ae0058ce080d3002c0b0406380161ed202ec00b0411016e0058ce280b3002c18d405780161012026c00b177d00ee0058bba8073002c6734033801630a2018c00b1859006e005814a802f0e84003401580160e9a004c007014e172c00b800900360054a2480c10eda1b241318f65266601b428280c88037001c00494490d8e4c82004c007002a002401880170b8e172c0538e9b051e1db43b586c70d9212940288263028e3d947a5933309c250ec15580e30696141478e4015800e00c400b85c70b960a0474d9093002a02648409051088e006c7a540098016001c28880c3018a005c2e385cb014e41bc004907b080a1d3c3c9910720521b1c98f805104c63d949cc814701c60ed412540098062000c16d805f006600240d387bb05ce3e640a98e9b266e3d62019c1c903863e640ab8ffe8063001c00b82772835005e00385c7220e1b1c98f90230062083412a8e9b050e00ec09c8e9b210e47f43dd9189002e4f6484a40318006001c81185cb1d36016c01c876d0ed609ec36386c920de47ac3dd87bd10ba1f24018908700a2047c23e8f6509c2220478e807b009e1084019809d211a10e42268519099a018c134809505524f640ca4031800e171c9af90e7006204b484a908d04d208841b382df256a3e640e4907a8073001c74d85c70b9651248498015013200c4840875126b211f48fc8f2d009e1ddc0b64037800e00e436491fd08fa01bc3de402d8016001c3da8049201207840168599007e01a4370941b07421b1c01b403fa052001a01bd31f06921ba47fd86e703f638140e78bb31d2e0d2c78c402d800e00b481480070b8e354a016c043284d002e003839d0015009e3708c5a804b0404143400b800e)) (q (ReplayFast.packedGroup 2 0x47c7b2847d001a01240878c3d0e6a0da400285af00e1000e039800b00de003c0ec8153000600440068049027e02bc0178d1b018e002406581b112aa010404b835a801f010c005801309f2003c201800700060044010847d009200544148004802b003400180130016003c12f80070042047c7b2807300de) (q (ReplayFast.packedGroup 1 0x1c00781530022008423e84e1001601bc001828706d60db407c804f02ae25540008fe31dee1c3c15a8ff4800b01cc005806f001e076400880070042) (ReplayFast.packedGroup 0 0x5c0228035000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33635 : (runProg 6 (evenMask 217) (s33635,get4 s33635 0) p33635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h64 h68 h76 h84 h100 h108 h111 h117 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33635 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R Z7451 u28 28),(R u1 Z4 1)⟩,⟨(R u76 Z801 76),Z4547,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u127 Z1597 127),Z5392,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 (R u111 Z2433 111) 127),(R Z6716 u68 68),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3689,(R Z7743 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1009 84),Z4932,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1761 u100 100),(R Z5539 u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2637,(R Z6824 u68 68),Z2637,Z2637⟩⟩,⟨⟨Z450,Z4055,Z450,Z450⟩,⟨Z1182,Z5042,Z1182,Z1182⟩,⟨Z1963,(R Z5670 u100 100),Z1963,Z1963⟩,⟨(R u127 Z2869 127),Z6954,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z647,Z4282,Z647,Z647⟩,⟨Z1421,(R Z5300 u120 120),Z1421,Z1421⟩,⟨Z2145,Z5790,Z2145,Z2145⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7208,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3506,(R Z7524 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z4602,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1641,(R Z5415 u120 120),Z1641,Z1641⟩,⟨(R u111 (R u108 Z2485 108) 111),(R Z6743 u68 68),(R u111 (R u108 Z2485 108) 111),(R u111 (R u108 Z2485 108) 111)⟩⟩,⟨⟨(R u7 Z309 7),Z3737,Z7802,(R u7 Z309 7)⟩,⟨Z1054,Z4961,Z1054,Z1054⟩,⟨(R Z1814 u100 100),Z5570,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2661,(R Z6848 u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u76 Z479 76),Z4095,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1242 57),Z5211,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2010 71),(R (R Z5703 u100 100) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),(R Z7000 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z684,Z4350,Z684,Z684⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5330,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5819 u117 117),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3318,Z7265,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R Z7592 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z902 84),(R Z4659 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1674 1),(R Z5469 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),(R Z6766 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3803,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,(R Z4988 u120 120),Z1105,Z1105⟩,⟨(R Z1844 u44 44),Z5611,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2689 u20 20),Z6884,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z519,Z4200,Z519,Z519⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5247 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2047,(R Z5735 u120 120),Z2047,Z2047⟩,⟨Z3018,(R Z7085 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z710 7),(R Z4423 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1497 u125 125),Z5350,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5848 u117 117),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3355,Z7327,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3632,(R Z7651 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z941 u20 20),(R (R Z4710 u117 117) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1723,Z5497,Z1723,Z1723⟩,⟨Z2590,(R Z6791 u68 68),Z2590,Z2590⟩⟩,⟨⟨(R u1 Z398 1),Z3859,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z5016,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1924,(R Z5639 u117 117),Z1924,Z1924⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6904,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4240 u117 117),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1372,(R Z5274 u120 120),Z1372,Z1372⟩,⟨(R u57 Z2091 57),(R Z5764 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3071,Z7145,Z3071,Z3071⟩⟩,⟨⟨Z774,(R (R Z4498 u100 100) u117 117),Z774,Z774⟩,⟨Z1555,(R Z5369 u117 117),Z1555,Z1555⟩,⟨(R u111 Z2334 111),Z6142,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3417,Z7390,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3472,Z7461,(R u1 Z12 1)⟩,⟨Z808,Z4561,Z808,Z808⟩,⟨Z1614,Z5397,Z1614,Z1614⟩,⟨(R u127 (R u111 Z2441 111) 127),(R Z6723 u68 68),(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩⟩,⟨⟨(R Z270 u8 8),Z3708,(R Z7752 u28 28),(R Z270 u8 8)⟩,⟨(R u84 Z1018 84),Z4938,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1767,Z5546,Z1767,Z1767⟩,⟨Z2645,(R Z6832 u68 68),Z2645,Z2645⟩⟩,⟨⟨Z460,Z4071,Z460,Z460⟩,⟨(R (R Z1205 u8 8) u20 20),(R Z5048 u120 120),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R Z1973 u118 118),(R (R Z5684 u100 100) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2885,Z6966,Z2885,Z2885⟩⟩,⟨⟨Z652,Z4291,Z652,Z652⟩,⟨(R u76 Z1426 76),(R (R Z5307 u117 117) u120 120),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5796,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7222,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,Z7547,(R u65 Z29 65)⟩,⟨Z859,(R Z4612 u120 120),Z859,Z859⟩,⟨Z1650,Z5437,Z1650,Z1650⟩,⟨(R u111 Z2489 111),(R Z6749 u68 68),(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z3758,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R Z1075 u117 117),Z4968,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1819,Z5575,Z1819,Z1819⟩,⟨Z2665,(R Z6856 u68 68),Z2665,Z2665⟩⟩,⟨⟨Z483,Z4100,Z483,Z483⟩,⟨(R u121 Z1268 121),Z5224,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5713 u117 117),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z2953 121),Z7017,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z692,Z4372,Z692,Z692⟩,⟨(R (R Z1470 u30 30) u61 61),Z5335,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2219 108),(R Z5824 u117 117),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3323,Z7276,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,Z7605,(R u1 Z45 1)⟩,⟨(R u84 Z906 84),(R Z4679 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1692 65),Z5476,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z6773 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3824,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1116,(R Z4996 u100 100),Z1116,Z1116⟩,⟨Z1885,Z5618,Z1885,Z1885⟩,⟨(R u84 Z2707 84),Z6888,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u76 Z529 76),Z4210,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1338,Z5258,Z1338,Z1338⟩,⟨(R Z2055 u8 8),(R Z5743 u117 117),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u57 Z3032 57),Z7100,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4442,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1533 126),(R Z5355 u100 100),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z5857 u117 117) u120 120),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3373,Z7336,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3645,Z7672,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z948 84),(R Z4715 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1734,(R Z5504 u117 117),Z1734,Z1734⟩,⟨(R Z2608 u118 118),(R Z6807 u68 68),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u65 Z415 65),Z3863,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),Z5023,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u54 Z1934 54),(R (R Z5647 u117 117) u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6916,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z609,Z4247,Z609,Z609⟩,⟨Z1379,(R Z5281 u117 117),Z1379,Z1379⟩,⟨(R u57 Z2100 57),(R Z5771 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7156,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z4518,(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1564,Z5375,Z1564,Z1564⟩,⟨(R u126 Z2377 126),(R Z6310 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,(R Z7413 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,Z7472,(R u1 Z16 1)⟩,⟨(R u1 Z821 1),Z4570,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5403,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u111 Z2449 111),(R Z6731 u68 68),(R u111 Z2449 111),(R u111 Z2449 111)⟩⟩,⟨⟨Z290,Z3715,(R Z7758 u28 28),Z290⟩,⟨(R u84 (R Z1022 u68 68) 84),Z4944,(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1773,Z5553,Z1773,Z1773⟩,⟨Z2651,(R Z6838 u68 68),Z2651,Z2651⟩⟩,⟨⟨(R Z464 u12 12),Z4079,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u84 Z1213 84),Z5195,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1977,(R Z5693 u100 100),Z1977,Z1977⟩,⟨(R u54 Z2894 54),Z6985,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z663,(R Z4303 u120 120),Z663,Z663⟩,⟨(R u76 Z1430 76),Z5318,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 Z2173 108),Z5805,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7241,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,(R Z7568 u28 28),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),Z4627,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1655,(R (R Z5450 u100 100) u117 117),Z1655,Z1655⟩,⟨Z2507,(R Z6753 u68 68),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z321 71),Z3763,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u54 Z1080 54),(R Z4975 u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1825,(R Z5584 u120 120),Z1825,Z1825⟩,⟨Z2669,(R Z6864 u68 68),Z2669,Z2669⟩⟩,⟨⟨Z491,(R Z4108 u117 117),Z491,Z491⟩,⟨(R u121 Z1276 121),(R Z5231 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5722 u120 120),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z2961 121),Z7046,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z699,Z4387,Z699,Z699⟩,⟨Z1476,(R Z5340 u100 100),Z1476,Z1476⟩,⟨(R u108 Z2223 108),(R (R Z5832 u117 117) u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3328,(R Z7297 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,Z7616,(R u65 Z69 65)⟩,⟨Z910,(R Z4683 u120 120),Z910,Z910⟩,⟨(R u65 Z1700 65),(R Z5484 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u54 Z2566 54),(R Z6780 u68 68),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u71 Z369 71),Z3833,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1126 u118 118),Z5002,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1897,Z5626,Z1897,Z1897⟩,⟨(R u54 Z2726 54),Z6892,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u76 Z573 76),Z4216,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1355,(R Z5264 u117 117),Z1355,Z1355⟩,⟨(R Z2078 u100 100),(R Z5750 u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3046 121),(R Z7118 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4459 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1541 126),(R (R Z5359 u100 100) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2295,(R Z5864 u117 117),Z2295,Z2295⟩,⟨Z3384,(R Z7343 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z194,Z3653,Z7698,Z194⟩,⟨Z969,(R Z4724 u120 120),Z969,Z969⟩,⟨Z1744,Z5514,Z1744,Z1744⟩,⟨Z2619,(R Z6811 u68 68),Z2619,Z2619⟩⟩,⟨⟨(R u65 Z424 65),Z3875,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),Z5029,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1946 u46 46),(R (R Z5660 u100 100) u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2828,Z6925,Z2828,Z2828⟩⟩,⟨⟨Z625,Z4264,Z625,Z625⟩,⟨Z1386,(R Z5288 u117 117),Z1386,Z1386⟩,⟨(R u121 Z2119 121),(R Z5776 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u108 Z3117 108),Z7166,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u76 Z791 76),Z4529,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1580,Z5380,Z1580,Z1580⟩,⟨(R u126 Z2386 126),(R Z6454 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,Z7427,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7482,(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z4580 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1637,(R Z5408 u117 117),Z1637,Z1637⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6738 u28 28) u68 68),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩⟩,⟨⟨Z294,Z3722,Z7777,Z294⟩,⟨Z1044,(R Z4948 u117 117),Z1044,Z1044⟩,⟨Z1791,(R Z5563 u120 120),Z1791,Z1791⟩,⟨Z2657,(R (R Z6842 u28 28) u68 68),Z2657,Z2657⟩⟩,⟨⟨Z473,Z4087,Z473,Z473⟩,⟨(R u84 Z1225 84),Z5202,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1990 7),(R (R Z5698 u100 100) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R Z6994 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4331,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1435 84),Z5322,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2189,(R (R Z5811 u117 117) u120 120),Z2189,Z2189⟩,⟨(R u126 Z3302 126),(R Z7252 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,(R Z7588 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),(R Z4640 u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1659,(R Z5461 u120 120),Z1659,Z1659⟩,⟨(R u57 Z2521 57),(R Z6758 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3789,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u54 Z1092 54),Z4983,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1834,(R Z5604 u117 117),Z1834,Z1834⟩,⟨Z2677,(R Z6872 u68 68),Z2677,Z2677⟩⟩,⟨⟨(R Z514 u12 12),Z4115,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1282,Z5241,Z1282,Z1282⟩,⟨Z2038,(R Z5729 u120 120),Z2038,Z2038⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7063,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z703,(R Z4407 u117 117),Z703,Z703⟩,⟨Z1487,Z5345,Z1487,Z1487⟩,⟨(R u111 Z2232 111),(R Z5839 u117 117),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3341,Z7313,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R Z7645 u28 28),Z88⟩,⟨Z932,(R Z4698 u120 120),Z932,Z932⟩,⟨Z1706,(R Z5491 u120 120),Z1706,Z1706⟩,⟨Z2576,(R Z6785 u68 68),Z2576,Z2576⟩⟩,⟨⟨(R u1 Z389 1),Z3840,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),Z5012,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1919,Z5633,Z1919,Z1919⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6896,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4227,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1364 u28 28),Z5270,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2082 u100 100) u120 120),Z5759,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7132 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4483 u100 100),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u126 Z1546 126),Z5364,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5990 u28 28) u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3390,Z7370,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3663,(R Z7734 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1001 84),Z4927,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1757,(R Z5530 u100 100),Z1757,Z1757⟩,⟨Z2632,(R Z6817 u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z431 65),Z3939,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),Z5034,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1955,(R Z5666 u100 100),Z1955,Z1955⟩,⟨Z2848,Z6939,Z2848,Z2848⟩⟩,⟨⟨Z635,Z4274,Z635,Z635⟩,⟨Z1390,(R Z5294 u117 117),Z1390,Z1390⟩,⟨(R u121 Z2126 121),(R (R Z5783 u117 117) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3203 126),(R Z7192 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z797 76),(R Z4542 u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u127 Z1588 127),(R Z5387 u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2393 126),Z6682,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3451,Z7439,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,(R Z7452 u28 28),(R u1 Z5 1)⟩,⟨(R u76 Z802 76),Z4554,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u127 Z1598 127),(R Z5393 u117 117),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 (R u111 Z2435 111) 127),(R Z6718 u68 68),(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩⟩,⟨⟨Z247,Z3691,(R Z7746 u28 28),Z247⟩,⟨(R u84 Z1011 84),(R Z4933 u117 117),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1762 u100 100),Z5542,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2642,(R Z6827 u68 68),Z2642,Z2642⟩⟩,⟨⟨Z457,Z4056,Z457,Z457⟩,⟨Z1191,(R Z5043 u117 117),Z1191,Z1191⟩,⟨Z1965,(R (R Z5676 u100 100) u117 117),Z1965,Z1965⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6961 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z649,Z4283,Z649,Z649⟩,⟨(R u84 Z1422 84),Z5301,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5792 u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u127 (R u111 Z3243 111) 127),Z7210,(R u127 (R u111 Z3243 111) 127),(R u127 (R u111 Z3243 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3517,(R Z7526 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R Z4607 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1642,Z5425,Z1642,Z1642⟩,⟨(R u111 (R u108 Z2486 108) 111),(R Z6746 u68 68),(R u111 (R u108 Z2486 108) 111),(R u111 (R u108 Z2486 108) 111)⟩⟩,⟨⟨(R u7 Z314 7),Z3739,Z7810,(R u7 Z314 7)⟩,⟨Z1070,(R Z4962 u117 117),Z1070,Z1070⟩,⟨(R Z1815 u100 100),Z5572,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2662,(R Z6849 u68 68),Z2662,Z2662⟩⟩,⟨⟨(R u76 Z480 76),Z4097,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1244 57),Z5215,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z5705 u100 100) u120 120),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7002,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z686,(R Z4358 u120 120),Z686,Z686⟩,⟨Z1447,Z5332,Z1447,Z1447⟩,⟨(R Z2213 u44 44),(R Z5820 u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3319,Z7267,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R Z7595 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z903 84),(R Z4662 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1675 1),(R Z5470 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2541 121),(R (R Z6769 u28 28) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3818,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1108,Z4989,Z1108,Z1108⟩,⟨Z1871,(R Z5613 u117 117),Z1871,Z1871⟩,⟨Z2694,Z6885,Z2694,Z2694⟩⟩,⟨⟨(R u76 Z522 76),Z4203,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5253 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2052 u8 8),Z5736,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u57 Z3020 57),Z7088,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4426,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1498 u125 125),(R Z5352 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 Z2274 108),(R Z5850 u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3357,Z7332,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3633,Z7667,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z4711 u117 117) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1724,(R Z5500 u120 120),Z1724,Z1724⟩,⟨Z2596,(R Z6792 u68 68),Z2596,Z2596⟩⟩,⟨⟨(R u1 Z401 1),Z3860,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1143 7),(R Z5017 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1925,(R Z5640 u120 120),Z1925,Z1925⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6910,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4242 u120 120),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1375,Z5275,Z1375,Z1375⟩,⟨(R u57 Z2095 57),(R Z5765 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7147,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R (R Z4502 u100 100) u120 120),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1556,(R Z5370 u120 120),Z1556,Z1556⟩,⟨(R u111 Z2336 111),(R Z6194 u28 28),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3418,(R Z7401 u28 28),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3475,Z7463,(R u1 Z13 1)⟩,⟨Z811,Z4562,Z811,Z811⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5399 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u111 Z2443 111) 127),(R Z6724 u68 68),(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩⟩,⟨⟨Z287,Z3710,(R Z7753 u28 28),Z287⟩,⟨(R u84 (R Z1019 u68 68) 84),Z4939,(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1768,(R Z5547 u117 117),Z1768,Z1768⟩,⟨Z2646,(R Z6833 u68 68),Z2646,Z2646⟩⟩,⟨⟨(R Z461 u12 12),(R Z4074 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1207 u8 8) u20 20),(R (R Z5051 u117 117) u120 120),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨(R Z1974 u118 118),(R Z5687 u100 100),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2888,Z6975,Z2888,Z2888⟩⟩,⟨⟨Z653,Z4292,Z653,Z653⟩,⟨Z1427,(R Z5308 u117 117),Z1427,Z1427⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5799 u120 120),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u127 Z3255 127),(R Z7228 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,Z7550,(R u65 Z30 65)⟩,⟨Z864,Z4614,Z864,Z864⟩,⟨Z1652,(R Z5439 u117 117),Z1652,Z1652⟩,⟨(R u108 Z2491 108),(R Z6750 u68 68),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u71 Z318 71),Z3759,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,Z4969,Z1076,Z1076⟩,⟨Z1821,(R Z5578 u120 120),Z1821,Z1821⟩,⟨Z2666,(R Z6858 u68 68),Z2666,Z2666⟩⟩,⟨⟨Z484,Z4104,Z484,Z484⟩,⟨(R u121 Z1270 121),Z5225,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2019 71),(R Z5714 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z7020,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z693,(R Z4375 u100 100),Z693,Z693⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5336 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u111 (R u108 Z2220 108) 111),(R Z5825 u120 120),(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,⟨Z3325,Z7278,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3606,Z7607,(R u65 Z66 65)⟩,⟨Z907,(R Z4680 u117 117),Z907,Z907⟩,⟨(R u65 Z1694 65),(R Z5477 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u117 117),(R Z6774 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z363 71),Z3825,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1119,(R Z4997 u100 100),Z1119,Z1119⟩,⟨Z1893,Z5619,Z1893,Z1893⟩,⟨(R (R Z2713 u100 100) u120 120),Z6889,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z535,Z4212,Z535,Z535⟩,⟨Z1339,Z5260,Z1339,Z1339⟩,⟨Z2058,(R Z5744 u120 120),Z2058,Z2058⟩,⟨(R u57 Z3033 57),Z7102,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4455 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1535 126),(R Z5356 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5858 u117 117),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3375,Z7337,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3647,Z7680,(R (R Z163 u8 8) u12 12)⟩,⟨(R u84 Z950 84),(R Z4716 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1735,(R Z5506 u120 120),Z1735,Z1735⟩,⟨(R Z2611 u118 118),(R (R Z6808 u28 28) u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u65 Z418 65),Z3864,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),Z5024,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u54 Z1936 54),(R Z5648 u117 117),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6917,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z615,Z4248,Z615,Z615⟩,⟨Z1381,(R Z5282 u120 120),Z1381,Z1381⟩,⟨(R u121 Z2112 121),Z5772,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u108 Z3105 108),Z7157,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u76 Z785 76),Z4523,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1574,Z5376,Z1574,Z1574⟩,⟨(R u126 Z2380 126),Z6322,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,Z7416,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3493,Z7474,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z4575 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1633,(R Z5404 u117 117),Z1633,Z1633⟩,⟨Z2454,(R Z6732 u68 68),Z2454,Z2454⟩⟩,⟨⟨Z291,Z3716,(R Z7761 u28 28),Z291⟩,⟨Z1023,Z4945,Z1023,Z1023⟩,⟨Z1787,(R Z5556 u120 120),Z1787,Z1787⟩,⟨Z2652,(R (R Z6839 u28 28) u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u76 Z467 76),Z4082,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1219 84),(R Z5196 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1981 7),(R (R Z5694 u100 100) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2897,Z6987,Z2897,Z2897⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4304 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1431 84),Z5319,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2177 108),(R Z5807 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7243,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R Z7578 u28 28),(R u65 Z34 65)⟩,⟨(R Z888 u20 20),(R Z4635 u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1656,(R (R Z5451 u100 100) u120 120),Z1656,Z1656⟩,⟨(R u57 Z2509 57),(R (R Z6754 u28 28) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3764,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,(R Z4976 u120 120),Z1082,Z1082⟩,⟨Z1828,(R Z5590 u100 100),Z1828,Z1828⟩,⟨Z2671,(R Z6867 u68 68),Z2671,Z2671⟩⟩,⟨⟨Z493,(R Z4110 u120 120),Z493,Z493⟩,⟨(R u121 Z1277 121),(R Z5232 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2030,Z5723,Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z7048,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z700,Z4391,Z700,Z700⟩,⟨Z1481,Z5342,Z1481,Z1481⟩,⟨(R u108 Z2224 108),(R Z5833 u117 117),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3333,Z7300,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,Z7618,(R u65 Z70 65)⟩,⟨Z915,(R Z4684 u120 120),Z915,Z915⟩,⟨(R u65 Z1701 65),(R Z5485 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u54 Z2567 54),(R Z6782 u68 68),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z370 71),Z3835,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1127 u118 118),Z5007,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1898,(R Z5628 u117 117),Z1898,Z1898⟩,⟨(R u54 Z2729 54),Z6893,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4220,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1358,(R Z5265 u120 120),Z1358,Z1358⟩,⟨(R (R Z2079 u100 100) u120 120),Z5755,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z3048 121),Z7123,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4473 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1542 126),(R (R Z5360 u100 100) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z5866 u120 120),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3385,Z7346,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3656,Z7707,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),Z4923,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1746,Z5519,Z1746,Z1746⟩,⟨Z2620,(R Z6812 u68 68),Z2620,Z2620⟩⟩,⟨⟨(R u65 Z427 65),Z3881,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),Z5030,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1951,(R Z5661 u100 100),Z1951,Z1951⟩,⟨Z2832,Z6933,Z2832,Z2832⟩⟩,⟨⟨Z629,(R Z4267 u100 100),Z629,Z629⟩,⟨Z1387,(R Z5289 u120 120),Z1387,Z1387⟩,⟨(R u121 Z2121 121),Z5777,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3119,(R Z7178 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z794,Z4531,Z794,Z794⟩,⟨(R u127 Z1583 127),Z5383,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2388 126),(R Z6542 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,Z7429,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R Z7491 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z4583,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1638,(R Z5409 u120 120),Z1638,Z1638⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6739 u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z295,Z3724,Z7789,Z295⟩,⟨Z1046,(R Z4949 u120 120),Z1046,Z1046⟩,⟨Z1803,Z5564,Z1803,Z1803⟩,⟨Z2658,(R (R Z6843 u28 28) u68 68),Z2658,Z2658⟩⟩,⟨⟨Z476,Z4088,Z476,Z476⟩,⟨(R Z1232 u120 120),Z5203,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1993 7),(R (R Z5699 u100 100) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z6995 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z679,Z4339,Z679,Z679⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5323 u117 117),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2204,(R Z5812 u117 117),Z2204,Z2204⟩,⟨(R u126 Z3303 126),(R Z7255 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,(R Z7589 u28 28),(R u1 Z38 1)⟩,⟨Z897,Z4650,Z897,Z897⟩,⟨(R u1 Z1663 1),Z5462,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),(R Z6759 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z327 71),Z3791,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u54 Z1095 54),Z4985,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1837,(R Z5605 u120 120),Z1837,Z1837⟩,⟨Z2678,(R Z6876 u68 68),Z2678,Z2678⟩⟩,⟨⟨(R Z515 u12 12),Z4116,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1288,(R Z5243 u117 117),Z1288,Z1288⟩,⟨Z2041,Z5730,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7072 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z704,(R Z4411 u120 120),Z704,Z704⟩,⟨Z1490,Z5346,Z1490,Z1490⟩,⟨(R u111 Z2233 111),(R Z5840 u120 120),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3351,Z7320,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3619,(R Z7646 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,(R Z4699 u120 120),Z935,Z935⟩,⟨Z1712,Z5494,Z1712,Z1712⟩,⟨(R u54 Z2579 54),(R Z6786 u68 68),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u1 Z392 1),Z3841,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),Z5013,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1920 u117 117),(R Z5634 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6899,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u76 Z584 76),Z4230,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1365 u28 28),Z5271,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2083,Z5761,Z2083,Z2083⟩,⟨(R u121 Z3058 121),(R Z7135 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z4490 u100 100),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1547,Z5366,Z1547,Z1547⟩,⟨(R u111 Z2325 111),(R Z6002 u68 68),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3412,Z7377,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3665,(R Z7736 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1003 84),Z4928,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1758,Z5535,Z1758,Z1758⟩,⟨Z2634,(R (R Z6819 u28 28) u68 68),Z2634,Z2634⟩⟩,⟨⟨Z436,Z3947,Z436,Z436⟩,⟨(R u71 Z1172 71),Z5036,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1957,(R Z5667 u100 100),Z1957,Z1957⟩,⟨(R Z2849 u63 63),Z6941,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z637,Z4275,Z637,Z637⟩,⟨Z1391,(R Z5295 u120 120),Z1391,Z1391⟩,⟨(R u121 Z2128 121),(R Z5784 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),Z7195,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z798,(R Z4543 u120 120),Z798,Z798⟩,⟨(R u127 Z1589 127),Z5388,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2394 126),(R Z6713 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3452,(R Z7446 u28 28),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3470,Z7454,(R u1 Z6 1)⟩,⟨(R u76 Z803 76),Z4555,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1600,(R Z5394 u120 120),Z1600,Z1600⟩,⟨(R u127 (R u111 Z2437 111) 127),(R Z6720 u68 68),(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩⟩,⟨⟨(R Z268 u8 8),Z3696,(R Z7748 u28 28),(R Z268 u8 8)⟩,⟨(R u84 Z1014 84),(R Z4934 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1764 u100 100),Z5544,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2643,(R (R Z6829 u28 28) u68 68),Z2643,Z2643⟩⟩,⟨⟨Z458,Z4059,Z458,Z458⟩,⟨Z1197,(R Z5044 u120 120),Z1197,Z1197⟩,⟨Z1968,(R (R Z5677 u100 100) u120 120),Z1968,Z1968⟩,⟨(R u54 Z2882 54),Z6964,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z650,Z4286,Z650,Z650⟩,⟨(R u76 Z1423 76),(R Z5303 u117 117),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5793 u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u127 (R u111 Z3245 111) 127),(R Z7217 u28 28),(R u127 (R u111 Z3245 111) 127),(R u127 (R u111 Z3245 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3519,Z7534,(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R Z4608 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1643,(R Z5427 u117 117),Z1643,Z1643⟩,⟨(R u111 (R u108 Z2487 108) 111),(R Z6747 u68 68),(R u111 (R u108 Z2487 108) 111),(R u111 (R u108 Z2487 108) 111)⟩⟩,⟨⟨(R u7 Z315 7),Z3741,Z7821,(R u7 Z315 7)⟩,⟨(R Z1072 u117 117),(R Z4963 u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1816 u100 100),(R Z5573 u117 117),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2663,(R Z6851 u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u76 Z481 76),Z4098,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1248 57),(R Z5218 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2013 71),Z5710,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2949 121),Z7004,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z687,(R Z4359 u120 120),Z687,Z687⟩,⟨Z1461,Z5333,Z1461,Z1461⟩,⟨(R u111 (R u108 Z2216 108) 111),Z5821,(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,⟨Z3321,Z7272,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R Z7596 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z904 84),(R Z4663 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1680,Z5471,Z1680,Z1680⟩,⟨(R u121 Z2542 121),(R Z6771 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3821,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1110,(R Z4992 u100 100),Z1110,Z1110⟩,⟨Z1879,(R Z5614 u120 120),Z1879,Z1879⟩,⟨(R u84 Z2696 84),Z6886,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u76 Z523 76),Z4204,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1336,(R (R Z5254 u100 100) u117 117),Z1336,Z1336⟩,⟨(R Z2053 u8 8),(R Z5739 u117 117),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u57 Z3021 57),Z7090,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4430,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1499 u125 125),(R Z5353 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5854 u120 120),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3359,(R Z7333 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3642,Z7668,(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R (R Z4712 u117 117) u120 120),Z943,Z943⟩,⟨Z1726,Z5501,Z1726,Z1726⟩,⟨Z2602,(R (R Z6796 u28 28) u68 68),Z2602,Z2602⟩⟩,⟨⟨(R u1 Z402 1),Z3861,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1145 7),(R Z5018 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1928,Z5641,Z1928,Z1928⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6912,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z599,(R Z4243 u120 120),Z599,Z599⟩,⟨Z1376,Z5277,Z1376,Z1376⟩,⟨(R u57 Z2097 57),Z5766,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7152,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R (R Z4504 u100 100) u120 120),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1558,Z5373,Z1558,Z1558⟩,⟨Z2339,Z6202,Z2339,Z2339⟩,⟨Z3422,Z7404,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3488,Z7468,(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z4563,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5400 u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u111 Z2444 111) 127),(R Z6726 u68 68),(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩⟩,⟨⟨Z288,Z3712,(R Z7754 u28 28),Z288⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z4940 u100 100),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1770,(R Z5548 u120 120),Z1770,Z1770⟩,⟨Z2647,(R Z6834 u68 68),Z2647,Z2647⟩⟩,⟨⟨(R Z462 u12 12),(R Z4075 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1209 84),(R Z5052 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1975 u118 118),(R (R Z5689 u100 100) u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u54 Z2890 54),Z6976,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z654,Z4294,Z654,Z654⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5310 u120 120),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u108 Z2164 108),(R Z5803 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7231,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,Z7551,(R u65 Z31 65)⟩,⟨Z869,Z4615,Z869,Z869⟩,⟨Z1653,(R Z5440 u120 120),Z1653,Z1653⟩,⟨(R u108 Z2497 108),(R Z6751 u68 68),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u71 Z319 71),Z3760,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,Z4971,Z1077,Z1077⟩,⟨Z1822,(R (R Z5581 u117 117) u120 120),Z1822,Z1822⟩,⟨Z2667,(R Z6861 u68 68),Z2667,Z2667⟩⟩,⟨⟨Z485,(R Z4106 u117 117),Z485,Z485⟩,⟨(R u121 Z1271 121),Z5228,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5715,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z2956 121),Z7029,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z695,Z4378,Z695,Z695⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5337 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 (R u108 Z2221 108) 111),Z5826,(R u111 (R u108 Z2221 108) 111),(R u111 (R u108 Z2221 108) 111)⟩,⟨Z3326,Z7285,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3609,Z7612,(R u65 Z67 65)⟩,⟨Z908,(R Z4681 u120 120),Z908,Z908⟩,⟨(R u65 Z1695 65),(R Z5478 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z6777 u68 68),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z364 71),Z3830,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1124 u118 118),(R (R Z4998 u100 100) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1894,(R Z5621 u117 117),Z1894,Z1894⟩,⟨(R u54 Z2722 54),Z6890,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z538,Z4214,Z538,Z538⟩,⟨Z1340,Z5261,Z1340,Z1340⟩,⟨Z2071,(R (R Z5747 u117 117) u120 120),Z2071,Z2071⟩,⟨(R u57 Z3034 57),Z7111,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4456 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1536 126),(R Z5357 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5860 u120 120),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3376,Z7338,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3649,(R Z7690 u28 28),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z952 84),(R Z4722 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1736,Z5511,Z1736,Z1736⟩,⟨(R Z2612 u118 118),(R Z6809 u68 68),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u65 Z421 65),Z3866,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),(R Z5025 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1937,(R Z5650 u120 120),Z1937,Z1937⟩,⟨Z2825,Z6920,Z2825,Z2825⟩⟩,⟨⟨Z620,Z4259,Z620,Z620⟩,⟨Z1384,Z5285,Z1384,Z1384⟩,⟨(R u121 Z2115 121),Z5774,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u108 Z3114 108),Z7158,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z787,Z4526,Z787,Z787⟩,⟨(R Z1577 u63 63),Z5377,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2382 126),(R Z6362 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,Z7418,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,Z7478,(R u1 Z18 1)⟩,⟨(R u1 Z827 1),(R Z4578 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1634,(R Z5405 u120 120),Z1634,Z1634⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R Z6733 u68 68),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩⟩,⟨⟨Z292,Z3718,(R Z7762 u28 28),Z292⟩,⟨Z1032,Z4946,Z1032,Z1032⟩,⟨Z1788,Z5557,Z1788,Z1788⟩,⟨Z2655,(R (R Z6840 u28 28) u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u76 Z469 76),Z4083,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1220 84),Z5197,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1984 7),(R (R Z5695 u100 100) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2903 u64 64),(R Z6992 u28 28),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4307,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u76 Z1432 76),Z5320,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2180,(R Z5808 u120 120),Z2180,Z2180⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7250 u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3564,Z7581,Z35⟩,⟨(R u84 Z891 84),(R Z4638 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1657,Z5458,Z1657,Z1657⟩,⟨(R u57 Z2512 57),(R Z6756 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z324 71),Z3776,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1088,(R Z4979 u100 100),Z1088,Z1088⟩,⟨Z1830,(R Z5591 u100 100),Z1830,Z1830⟩,⟨Z2672,(R Z6868 u68 68),Z2672,Z2672⟩⟩,⟨⟨Z509,(R Z4111 u120 120),Z509,Z509⟩,⟨(R u121 Z1279 121),Z5236,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2035,Z5726,Z2035,Z2035⟩,⟨(R u121 Z2963 121),(R Z7058 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z701,Z4394,Z701,Z701⟩,⟨Z1484,Z5343,Z1484,Z1484⟩,⟨(R u108 Z2225 108),(R Z5835 u120 120),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3337,Z7301,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,Z7625,(R u65 Z71 65)⟩,⟨Z917,Z4687,Z917,Z917⟩,⟨(R u65 Z1703 65),Z5488,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2572 54),(R (R Z6783 u28 28) u68 68),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R Z386 u68 68),Z3837,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1128 u118 118),(R Z5008 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1899,(R Z5629 u120 120),Z1899,Z1899⟩,⟨Z2735,Z6894,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z578 76),Z4224,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1361,Z5268,Z1361,Z1361⟩,⟨(R Z2080 u120 120),(R Z5757 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7128 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4475 u100 100),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u126 Z1544 126),(R Z5361 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z5869 u117 117) u120 120),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3386,(R Z7355 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3658,Z7718,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),(R Z4925 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1755,(R Z5522 u100 100),Z1755,Z1755⟩,⟨Z2623,(R Z6813 u68 68),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z428 65),Z3923,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),(R Z5032 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1952,(R Z5664 u100 100),Z1952,Z1952⟩,⟨Z2838,Z6934,Z2838,Z2838⟩⟩,⟨⟨Z631,Z4270,Z631,Z631⟩,⟨Z1388,Z5290,Z1388,Z1388⟩,⟨(R u121 Z2123 121),(R Z5780 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3200 126),Z7181,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z795 76),(R Z4539 u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1585,Z5384,Z1585,Z1585⟩,⟨(R u126 Z2390 126),(R Z6550 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,(R Z7434 u28 28),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,Z7494,(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z4591,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1639,(R (R Z5412 u117 117) u120 120),Z1639,Z1639⟩,⟨(R u111 (R u108 Z2481 108) 111),(R Z6740 u68 68),(R u111 (R u108 Z2481 108) 111),(R u111 (R u108 Z2481 108) 111)⟩⟩,⟨⟨Z296,Z3733,Z7797,Z296⟩,⟨Z1049,Z4950,Z1049,Z1049⟩,⟨Z1805,(R Z5568 u117 117),Z1805,Z1805⟩,⟨Z2659,(R (R Z6846 u28 28) u68 68),Z2659,Z2659⟩⟩,⟨⟨(R u76 Z477 76),Z4091,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1235,(R Z5204 u117 117),Z1235,Z1235⟩,⟨(R u7 Z1996 7),(R Z5700 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R Z6996 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z680,Z4342,Z680,Z680⟩,⟨(R u84 Z1438 84),(R Z5324 u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2209,(R Z5814 u120 120),Z2209,Z2209⟩,⟨(R u126 Z3306 126),Z7258,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R Z7590 u28 28),(R u1 Z39 1)⟩,⟨Z899,Z4654,Z899,Z899⟩,⟨(R u1 Z1666 1),Z5466,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2524 57),(R Z6762 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z328 71),Z3795,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,Z4986,Z1103,Z1103⟩,⟨(R Z1839 u44 44),Z5609,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2680,(R Z6877 u68 68),Z2680,Z2680⟩⟩,⟨⟨(R Z517 u12 12),Z4191,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5244 u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2042,Z5732,Z2042,Z2042⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7075,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z705,(R Z4412 u120 120),Z705,Z705⟩,⟨(R Z1495 u125 125),Z5347,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 Z2269 108),Z5841,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3352,(R Z7322 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3620,(R Z7647 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),(R Z4700 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1713,(R Z5495 u117 117),Z1713,Z1713⟩,⟨(R Z2584 u58 58),(R Z6787 u68 68),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u1 Z395 1),Z3854,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1137 7),Z5014,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1921 u117 117),(R Z5635 u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6900,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4238 u117 117),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1368,Z5272,Z1368,Z1368⟩,⟨(R u57 Z2086 57),Z5762,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),Z7138,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z758,(R Z4494 u100 100),Z758,Z758⟩,⟨Z1553,Z5367,Z1553,Z1553⟩,⟨Z2330,Z6030,Z2330,Z2330⟩,⟨Z3413,Z7378,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3670,(R Z7741 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1005 84),Z4929,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1759 u100 100),Z5536,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2635,(R Z6821 u68 68),Z2635,Z2635⟩⟩,⟨⟨Z440,Z3955,Z440,Z440⟩,⟨(R u71 Z1174 71),Z5037,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1959,(R (R Z5668 u100 100) u117 117),Z1959,Z1959⟩,⟨(R Z2850 u63 63),Z6944,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z644,Z4278,Z644,Z644⟩,⟨Z1392,Z5298,Z1392,Z1392⟩,⟨Z2131,(R Z5786 u120 120),Z2131,Z2131⟩,⟨(R u126 Z3206 126),Z7196,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z799,(R Z4544 u120 120),Z799,Z799⟩,⟨(R u127 Z1592 127),Z5390,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u111 Z2428 111),(R Z6714 u68 68),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3454,(R Z7447 u28 28),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3471,Z7456,(R u1 Z7 1)⟩,⟨Z804,Z4559,Z804,Z804⟩,⟨Z1606,Z5395,Z1606,Z1606⟩,⟨(R u127 (R u111 Z2439 111) 127),(R (R Z6721 u28 28) u68 68),(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩⟩,⟨⟨(R Z269 u8 8),Z3707,(R Z7749 u28 28),(R Z269 u8 8)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z4937,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1765,Z5545,Z1765,Z1765⟩,⟨Z2644,(R Z6831 u68 68),Z2644,Z2644⟩⟩,⟨⟨Z459,Z4067,Z459,Z459⟩,⟨(R (R Z1203 u8 8) u20 20),Z5045,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R Z1971 u118 118),(R (R Z5683 u100 100) u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2884,Z6965,Z2884,Z2884⟩⟩,⟨⟨Z651,Z4289,Z651,Z651⟩,⟨(R u84 Z1425 84),(R Z5304 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5794,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u127 (R u111 Z3247 111) 127),Z7220,(R u127 (R u111 Z3247 111) 127),(R u127 (R u111 Z3247 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3521,Z7541,(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R Z4610 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1646,(R Z5428 u120 120),Z1646,Z1646⟩,⟨(R u111 Z2488 111),(R Z6748 u68 68),(R u111 Z2488 111),(R u111 Z2488 111)⟩⟩,⟨⟨(R u7 Z316 7),Z3756,Z7835,(R u7 Z316 7)⟩,⟨(R Z1073 u117 117),Z4966,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1817,(R Z5574 u120 120),Z1817,Z1817⟩,⟨Z2664,(R Z6854 u68 68),Z2664,Z2664⟩⟩,⟨⟨(R u76 Z482 76),Z4099,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1265 121),(R Z5219 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2016 71),Z5711,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),Z7009,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z689,Z4371,Z689,Z689⟩,⟨(R (R Z1469 u30 30) u61 61),Z5334,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2217 108),Z5823,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3322,Z7273,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,Z7598,(R u1 Z44 1)⟩,⟨(R u84 Z905 84),Z4666,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1689 65),Z5475,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),(R Z6772 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3823,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1114,(R Z4995 u100 100),Z1114,Z1114⟩,⟨Z1883,Z5615,Z1883,Z1883⟩,⟨(R u84 Z2701 84),Z6887,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4207 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1337,(R (R Z5255 u100 100) u120 120),Z1337,Z1337⟩,⟨(R Z2054 u8 8),(R Z5740 u120 120),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u57 Z3022 57),(R Z7097 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4431,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1530 126),(R Z5354 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5855,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3372,Z7334,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3644,Z7671,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z945 84),(R Z4714 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1729,(R (R Z5503 u117 117) u120 120),Z1729,Z1729⟩,⟨(R Z2607 u118 118),(R Z6801 u68 68),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u1 Z405 1),Z3862,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1146 7),Z5021,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1931,(R Z5644 u120 120),Z1931,Z1931⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6915,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z605,(R Z4244 u120 120),Z605,Z605⟩,⟨Z1378,Z5278,Z1378,Z1378⟩,⟨(R u57 Z2099 57),(R Z5770 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7153,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z4515,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1559,Z5374,Z1559,Z1559⟩,⟨(R Z2346 u125 125),(R Z6254 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3424,Z7406,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,Z7469,(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z4567,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5401,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u127 (R u111 Z2446 111) 127),(R Z6729 u68 68),(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩⟩,⟨⟨Z289,Z3713,(R Z7757 u28 28),Z289⟩,⟨(R u84 (R Z1021 u68 68) 84),Z4942,(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1771,Z5549,Z1771,Z1771⟩,⟨Z2649,(R Z6837 u68 68),Z2649,Z2649⟩⟩,⟨⟨(R Z463 u12 12),Z4078,(R Z463 u12 12),(R Z463 u12 12)⟩,⟨Z1210,(R Z5054 u120 120),Z1210,Z1210⟩,⟨(R Z1976 u118 118),(R Z5691 u100 100),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u54 Z2891 54),(R Z6982 u28 28),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z657,(R Z4302 u120 120),Z657,Z657⟩,⟨(R u84 Z1429 84),Z5314,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2166 108),(R Z5804 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7233,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,Z7559,(R u65 Z32 65)⟩,⟨Z873,Z4622,Z873,Z873⟩,⟨Z1654,(R Z5449 u100 100),Z1654,Z1654⟩,⟨(R u108 Z2498 108),(R Z6752 u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 Z320 71),Z3762,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,Z4973,Z1079,Z1079⟩,⟨Z1824,(R Z5582 u117 117),Z1824,Z1824⟩,⟨Z2668,(R Z6863 u68 68),Z2668,Z2668⟩⟩,⟨⟨Z486,(R Z4107 u117 117),Z486,Z486⟩,⟨(R u121 Z1274 121),Z5229,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2022 71),(R Z5721 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z7030,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z696,Z4383,Z696,Z696⟩,⟨Z1474,Z5338,Z1474,Z1474⟩,⟨(R u111 (R u108 Z2222 108) 111),(R Z5829 u120 120),(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,⟨Z3327,Z7295,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3611,Z7613,(R u65 Z68 65)⟩,⟨Z909,(R Z4682 u120 120),Z909,Z909⟩,⟨(R u65 Z1698 65),Z5479,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2561 54),(R Z6779 u68 68),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 Z368 71),Z3831,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1125 u118 118),(R (R Z4999 u100 100) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1895,(R Z5622 u120 120),Z1895,Z1895⟩,⟨(R u54 Z2725 54),(R Z6891 u28 28),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨Z545,Z4215,Z545,Z545⟩,⟨Z1341,Z5262,Z1341,Z1341⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5748 u117 117),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7113,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4458 u120 120),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u126 Z1539 126),(R Z5358 u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z5863 u117 117) u120 120),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3382,Z7342,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3651,(R Z7692 u28 28),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z958,(R Z4723 u120 120),Z958,Z958⟩,⟨Z1743,Z5513,Z1743,Z1743⟩,⟨Z2613,(R Z6810 u68 68),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z422 65),Z3868,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),(R Z5026 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u54 Z1940 54),(R (R Z5659 u100 100) u117 117),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2826,(R Z6922 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z621,Z4263,Z621,Z621⟩,⟨Z1385,Z5286,Z1385,Z1385⟩,⟨(R u121 Z2117 121),(R Z5775 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3115,Z7165,Z3115,Z3115⟩⟩,⟨⟨Z788,Z4528,Z788,Z788⟩,⟨(R Z1578 u63 63),(R Z5379 u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2384 126),(R Z6410 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,(R Z7424 u28 28),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z7481,(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z4579 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1635,Z5406,Z1635,Z1635⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R Z6735 u68 68),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩⟩,⟨⟨Z293,Z3719,Z7776,Z293⟩,⟨Z1038,Z4947,Z1038,Z1038⟩,⟨Z1790,Z5560,Z1790,Z1790⟩,⟨Z2656,(R (R Z6841 u28 28) u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u76 Z470 76),Z4086,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1222,Z5199,Z1222,Z1222⟩,⟨(R u7 Z1987 7),(R Z5696 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),(R Z6993 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4327,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5321,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2187,Z5809,Z2187,Z2187⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7251 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,Z7583,(R u1 Z36 1)⟩,⟨(R u84 Z892 84),(R Z4639 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1658,(R Z5460 u117 117),Z1658,Z1658⟩,⟨(R u57 Z2518 57),(R Z6757 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3784,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u54 Z1089 54),Z4981,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1831,(R (R Z5595 u100 100) u120 120),Z1831,Z1831⟩,⟨Z2674,(R Z6869 u68 68),Z2674,Z2674⟩⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,⟨(R u121 Z1280 121),Z5239,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2036,(R Z5728 u117 117),Z2036,Z2036⟩,⟨(R (R u121 Z2964 121) u125 125),Z7061,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z702,Z4399,Z702,Z702⟩,⟨Z1485,Z5344,Z1485,Z1485⟩,⟨(R u111 Z2226 111),Z5838,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3339,Z7302,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3616,Z7636,(R Z87 u68 68)⟩,⟨Z928,(R Z4695 u117 117),Z928,Z928⟩,⟨(R u65 Z1704 65),(R Z5490 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2573 54),(R Z6784 u68 68),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z387,Z3839,Z387,Z387⟩,⟨Z1129,(R Z5009 u120 120),Z1129,Z1129⟩,⟨Z1902,Z5630,Z1902,Z1902⟩,⟨(R Z2745 u61 61),Z6895,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4226,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R Z1363 u28 28),Z5269,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5758 u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7130 u28 28),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4482 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1545 126),Z5363,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z5958 u68 68),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3388,(R Z7357 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3661,Z7725,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1000 84),Z4926,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1756,(R (R Z5529 u100 100) u120 120),Z1756,Z1756⟩,⟨Z2625,(R Z6816 u68 68),Z2625,Z2625⟩⟩,⟨⟨(R u65 Z430 65),Z3931,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),(R Z5033 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1954,(R Z5665 u100 100),Z1954,Z1954⟩,⟨(R Z2847 u63 63),(R Z6936 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z632,Z4271,Z632,Z632⟩,⟨Z1389,Z5292,Z1389,Z1389⟩,⟨(R u121 Z2125 121),Z5781,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3202 126),Z7183,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z796 76),(R Z4540 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u127 Z1586 127),(R Z5386 u117 117),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2391 126),(R Z6562 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,Z7437,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7517,(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z4594,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1640,(R Z5413 u117 117),Z1640,Z1640⟩,⟨(R u111 Z2482 111),(R Z6741 u68 68),(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R u7 Z308 7),Z3735,Z7801,(R u7 Z308 7)⟩,⟨Z1051,Z4960,Z1051,Z1051⟩,⟨(R Z1813 u100 100),(R Z5569 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2660,(R (R Z6847 u28 28) u68 68),Z2660,Z2660⟩⟩,⟨⟨(R u76 Z478 76),Z4094,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1239 57),(R Z5205 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2007 71),(R (R (R Z5702 u100 100) u117 117) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),(R Z6999 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z683,Z4343,Z683,Z683⟩,⟨(R u76 Z1439 76),Z5327,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2210 u44 44) u47 47),Z5817,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3317,Z7260,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,(R Z7591 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z901 84),(R Z4658 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1672 1),Z5467,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2525 57),(R Z6764 u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z329 71),Z3799,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1104,(R Z4987 u117 117),Z1104,Z1104⟩,⟨(R Z1842 u44 44),Z5610,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2683,(R Z6883 u68 68),Z2683,Z2683⟩⟩,⟨⟨(R Z518 u12 12),Z4196,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5245,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2044,(R Z5734 u117 117),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7077,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4415,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1496 u125 125),(R Z5349 u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 Z2271 108),(R (R Z5847 u117 117) u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3353,Z7325,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3627,(R Z7650 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),Z4702,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1714,(R Z5496 u120 120),Z1714,Z1714⟩,⟨Z2589,(R Z6788 u68 68),Z2589,Z2589⟩⟩,⟨⟨(R u1 Z396 1),Z3858,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1139 7),Z5015,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1923 u117 117),Z5638,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6902,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4239 u117 117),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1369,(R Z5273 u117 117),Z1369,Z1369⟩,⟨(R u57 Z2089 57),Z5763,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),Z7140,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z761,(R Z4496 u100 100),Z761,Z761⟩,⟨Z1554,Z5368,Z1554,Z1554⟩,⟨(R u111 Z2332 111),Z6138,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3415,Z7381,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3675,(R Z7742 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1007 84),Z4931,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1760 u100 100),(R Z5538 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2636,(R Z6822 u68 68),Z2636,Z2636⟩⟩,⟨⟨Z446,(R Z3963 u120 120),Z446,Z446⟩,⟨(R u71 Z1175 71),(R Z5038 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1961,(R (R Z5669 u100 100) u120 120),Z1961,Z1961⟩,⟨(R u127 Z2868 127),Z6945,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z646,Z4279,Z646,Z646⟩,⟨Z1393,(R Z5299 u117 117),Z1393,Z1393⟩,⟨Z2136,Z5789,Z2136,Z2136⟩,⟨(R u126 Z3209 126),Z7197,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z800,Z4546,Z800,Z800⟩,⟨(R u127 Z1594 127),Z5391,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 (R u111 Z2430 111) 127),(R Z6715 u68 68),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3456,(R Z7448 u28 28),Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33635 ok33635)
