import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s35909 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008889888475185176) (lf 882809992917844030) (lf 155653)) (node (lf 6644080675) (lf 128657893703776) (lf 6644080675) (lf 6644080675)) (node (lf 15235342531) (lf 8043744303011894837332) (lf 15235342531) (lf 15235342531)) (node (lf 17114718443) (lf 828750301493461000) (lf 17114718443) (lf 17114718443))) (node (node (lf 684626317392527492) (lf 105562176946240) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053937981860438154) (lf 94566053871660) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8634058124478226456714) (lf 138001058430984) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2105589) (lf 936849886958714892) (lf 2105589) (lf 2105589))) (node (node (lf 1543675923) (lf 9371720692151699734552) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 7896071254737473241142) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 138001058578458) (lf 14430150867) (lf 14430150867)) (node (lf 3162395) (lf 84672461881366) (lf 3162395) (lf 3162395))) (node (node (lf 101715094462613) (lf 128654940913716) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228210715) (lf 8634040102376557953088) (lf 4228210715) (lf 4228210715)) (node (lf 105785658228184424395685918) (lf 1130517867491098672) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178833) (lf 111061412429856) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335431) (lf 14362402902) (lf 114361558089808) (lf 1335431)) (node (lf 11611185315) (lf 810742497637990444) (lf 11611185315) (lf 11611185315)) (node (lf 116561454579844) (lf 1053958868151599188) (lf 116561454579844) (lf 116561454579844)) (node (lf 974931) (lf 936849886690279432) (lf 974931) (lf 974931))) (node (node (lf 774698310208405636) (lf 117656804704342) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460059301) (lf 7527136372163099492404) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 1130496974353940492) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153061709118554302) (lf 7453160227091591118868) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1220629) (lf 7822284261949826400280) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 918834387595395126) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 1130512368859136032) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260711) (lf 7674728322658879438870) (lf 3260711) (lf 3260711))) (node (node (lf 120407194820755) (lf 112163071557696) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956087) (lf 9371999937318829768768) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214430625952) (lf 1103496270666399806) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3244383) (lf 7305766427282834440228) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630618117) (lf 918828891312324652) (lf 130855037943876) (lf 4630618117)) (node (lf 819750800901554310) (lf 918828887084433452) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118211393151171) (lf 1008926170010091610) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056371) (lf 9127575560) (lf 2056371) (lf 2056371))) (node (node (lf 1433739) (lf 123153356161035) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 918833286875807796) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 1103473178103300116) (lf 6375989319) (lf 6375989319)) (node (lf 3318163) (lf 7453223277486374420500) (lf 3318163) (lf 3318163))) (node (node (lf 954862087250813074) (lf 1008889886126374936) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002857885867424645268) (lf 1008906380142968886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108003719927611542) (lf 137999715909668) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3506485) (lf 855785094605422618) (lf 3506485) (lf 3506485))) (node (node (lf 10805829787) (lf 15704342600) (lf 10805829787) (lf 10805829787)) (node (lf 1581121) (lf 117655797940296) (lf 1581121) (lf 1581121)) (node (lf 65428391780423) (lf 1130534361642156102) (lf 65428391780423) (lf 65428391780423)) (node (lf 3482023) (lf 107763280150566) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 864791188308672523) (lf 188423) (lf 188423)) (node (lf 1351817) (lf 954857685714108460) (lf 1351817) (lf 1351817)) (node (lf 58829979639883) (lf 1053965466160939104) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798647) (lf 7305631306099873546252) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957257) (lf 112160387203096) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 981883681659109428) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502259728) (lf 138001058545686) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3162383) (lf 8781442893991406600212) (lf 3162383) (lf 3162383))) (node (node (lf 118209782145171) (lf 123156845821996) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 105559827742784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305045) (lf 138001058709546) (lf 15101305045) (lf 15101305045)) (node (lf 3440961) (lf 7453250305681208459296) (lf 3440961) (lf 3440961))) (node (node (lf 106113677910169) (lf 14228062292) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602264933595545776) (lf 9371900864724097204300) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1126029114627145898) (lf 7453115184498247565320) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3359103) (lf 909820589526040618) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286731) (lf 12080701492) (lf 891820490707484740) (lf 286731)) (node (lf 12013838499) (lf 15704342628) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 9371909876321398472788) (lf 1613893) (lf 1613893)) (node (lf 17114718383) (lf 7674566185375712411656) (lf 17114718383) (lf 17114718383))) (node (node (lf 614411) (lf 117653516124171) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 1053936878858616876) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 1130514566271811592) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007229) (lf 104463000387596) (lf 2007229) (lf 2007229))) (node (node (lf 3422740499) (lf 7822230218754297856024) (lf 3422740499) (lf 3422740499)) (node (lf 1450129) (lf 864791190858891318) (lf 1450129) (lf 1450129)) (node (lf 14698602707) (lf 1103492969715548186) (lf 14698602707) (lf 14698602707)) (node (lf 3178785) (lf 87970996813846) (lf 3178785) (lf 3178785))) (node (node (lf 88520954912905) (lf 12214403126) (lf 88520954912905) (lf 88520954912905)) (node (lf 172627486654490) (lf 981890279936835648) (lf 172627486654490) (lf 172627486654490)) (node (lf 193520556818512) (lf 1130534360165761072) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391829) (lf 7305658340891777351716) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 14630871130) (lf 7305793463174249873470) (lf 1597579)) (node (lf 12148056197) (lf 7822239236948668891180) (lf 12148056197) (lf 12148056197)) (node (lf 43435608825923) (lf 981902373222563926) (lf 43435608825923) (lf 43435608825923)) (node (lf 1666396739890462770) (lf 7231979435594699227144) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 918828891447050372) (lf 1053962166686400519) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390243469) (lf 864790091213045812) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 1130511268005314572) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17249067201) (lf 7453178241490100633620) (lf 17249067201) (lf 17249067201))) (node (node (lf 10182836929063844724740) (lf 83569595187224) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 169328347742228) (lf 9371900852629469298742) (lf 169328347742228) (lf 169328347742228)) (node (lf 9003002017000365523092) (lf 16845635616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195179) (lf 111060741341206) (lf 3195179) (lf 3195179))) (node (node (lf 981871590588432522) (lf 123158187999296) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691372703) (lf 112156897542216) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181492323) (lf 138001460740158) (lf 7181492323) (lf 7181492323)) (node (lf 3408225) (lf 111061680865316) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 1053936880133685292) (lf 13556760650) (lf 10000343173)) (node (lf 1368229) (lf 7822338316140471222316) (lf 1368229) (lf 1368229)) (node (lf 117661570228358) (lf 1053962166686482522) (lf 117661570228358) (lf 117661570228358)) (node (lf 9224480056518695862450) (lf 6124985642184786214924) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695879) (lf 9060679780) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 8043735278220454035508) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1130500273425743892) (lf 14027448523) (lf 14027448523)) (node (lf 3383707) (lf 7305658332095684329492) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 1143997876692353048) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 100063612010550) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905947) (lf 138001058676774) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522871) (lf 855768597904474138) (lf 3522871) (lf 3522871))) (node (node (lf 12819095707) (lf 123158993305676) (lf 12819095707) (lf 12819095707)) (node (lf 175926222913568) (lf 1053962166686400584) (lf 175926222913568) (lf 175926222913568)) (node (lf 1925227) (lf 138002266046538) (lf 1925227) (lf 1925227)) (node (lf 3506547) (lf 111061815083046) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1237127) (lf 1008906378532012039) (lf 1237127) (lf 1237127)) (node (lf 1515657) (lf 963864885103083564) (lf 1515657) (lf 1515657)) (node (lf 99740291233317385855918090) (lf 139646433427558) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16577650871) (lf 7305658327697637818380) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940489) (lf 10201366552) (lf 9731940489) (lf 9731940489)) (node (lf 1369129474381430828) (lf 1008905279423381556) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14027432081) (lf 1130512368188047382) (lf 14027432081) (lf 14027432081)) (node (lf 3293455) (lf 7453367392674450538516) (lf 3293455) (lf 3293455))) (node (node (lf 7896026202252887867526) (lf 11543707692) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 918839885153534016) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690034775) (lf 1103492970789290026) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178821) (lf 855785095008075808) (lf 3178821) (lf 3178821))) (node (node (lf 123705863905425) (lf 14362116182) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602263833815416992) (lf 963882478497087564) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 827469) (lf 7305577260705321746440) (lf 827469) (lf 827469)) (node (lf 3506559) (lf 936849889374634032) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12886040640) (lf 107764488323140) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 983142) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 981901275053113428) (lf 55531042054213) (lf 55531042054213)) (node (lf 2105583) (lf 90169080578056) (lf 2105583) (lf 2105583))) (node (node (lf 1663115) (lf 963886877550231636) (lf 1663115) (lf 1663115)) (node (lf 3020251173) (lf 7527091336166825705524) (lf 3020251173) (lf 3020251173)) (node (lf 44535388872717) (lf 137997836861448) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438225983) (lf 114358605185036) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403094675) (lf 8633886957998994522136) (lf 10403094675) (lf 10403094675)) (node (lf 450611) (lf 918834384642572342) (lf 450611) (lf 450611)) (node (lf 14698569875) (lf 137999044821018) (lf 14698569875) (lf 14698569875)) (node (lf 3293473) (lf 7453250300183650320406) (lf 3293473) (lf 3293473))) (node (node (lf 720660063086346376) (lf 119858981978166) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12685058221) (lf 1008911877701107776) (lf 12685058221) (lf 12685058221)) (node (lf 193520556703776) (lf 138002669437008) (lf 193520556703776) (lf 193520556703776)) (node (lf 3539285) (lf 7453250307880231714852) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7158066364012550996100) (lf 1138788) (lf 108864402407486) (lf 7158066364012550996100)) (node (lf 56628540137507) (lf 9371765739143089799212) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630151028807) (lf 1008923970986836054) (lf 56630151028807) (lf 56630151028807)) (node (lf 2007251) (lf 7453367386077380771848) (lf 2007251) (lf 2007251))) (node (node (lf 385055) (lf 1144034161180262490) (lf 385055) (lf 385055)) (node (lf 792728653582860428) (lf 963869282075738164) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 1130517865075179532) (lf 1695823) (lf 1695823)) (node (lf 3162371) (lf 828750302298767380) (lf 3162371) (lf 3162371))) (node (node (lf 117108257235091) (lf 8633995044390051610648) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916265447589) (lf 963870383869182006) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641470487) (lf 1130496975964553252) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178801) (lf 6125039693076896153626) (lf 3178801) (lf 3178801))) (node (node (lf 4228128799) (lf 12885884992) (lf 4228128799) (lf 4228128799)) (node (lf 140200551833775) (lf 1144026463994478664) (lf 140200551833775) (lf 140200551833775)) (node (lf 128658095751330) (lf 16443277380) (lf 128658095751330) (lf 128658095751330)) (node (lf 3539297) (lf 130852890460196) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074117765) (lf 963869285364187188) (lf 11074117765) (lf 11074117765)) (node (lf 12416508041) (lf 918828888695078956) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453641) (lf 1144034160576086106) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523817079) (lf 7453151215494289850380) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842271574581133446) (lf 9060679782) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 9371900851529957670964) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 16442884116) (lf 16040714443) (lf 16040714443)) (node (lf 3260681) (lf 6494019607249497178132) (lf 3260681) (lf 3260681))) (node (node (lf 47832447049751) (lf 1143997876692516888) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091735) (lf 1144014369366786102) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126020867820241098) (lf 1130512369261789222) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3506491) (lf 111061009776666) (lf 3506491) (lf 3506491))) (node (node (lf 53330676293663) (lf 13691191372) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691389089) (lf 6845923400) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181262891) (lf 1130534362313244752) (lf 7181262891) (lf 7181262891)) (node (lf 3424633) (lf 828759099868315690) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40133852209157) (lf 1053942377691824182) (lf 40133852209157) (lf 40133852209157)) (node (lf 7181017131) (lf 981879283478380588) (lf 7181017131) (lf 7181017131)) (node (lf 120410282221763) (lf 1130484879457419272) (lf 120410282221763) (lf 120410282221763)) (node (lf 25233924214) (lf 93467883945996) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805715081) (lf 139648178307096) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 1053941275965554740) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 16845553686) (lf 5839167571) (lf 5839167571)) (node (lf 3277077) (lf 111060607123476) (lf 3277077) (lf 3277077))) (node (node (lf 18143619768341) (lf 12080185396) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719513) (lf 8265096213702441074752) (lf 106115288719513) (lf 106115288719513)) (node (lf 69825498701903) (lf 138000118562858) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293511) (lf 12349341728) (lf 3293511) (lf 3293511))) (node (node (lf 1008894837821472912) (lf 123159932829786) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5033746499) (lf 9371927886321861476428) (lf 5033746499) (lf 5033746499)) (node (lf 69826438324327) (lf 828744803935240200) (lf 69826438324327) (lf 69826438324327)) (node (lf 123154362793995) (lf 7305793455477668479024) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 1335429) (lf 14227767303) (lf 1071965575314260038) (lf 1335429)) (node (lf 55528894341157) (lf 7527082324569524437036) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 8634085149367948017748) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105553) (lf 855785093397463048) (lf 2105553) (lf 2105553))) (node (node (lf 81000834017446539126980612) (lf 116557293076564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020201997) (lf 8633895980591412068404) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082829) (lf 1130488178260787212) (lf 114912724082829) (lf 114912724082829)) (node (lf 140204310388927) (lf 6272568606372032331796) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013723795) (lf 819738701776470040) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 7896125297933001785398) (lf 12148170915) (lf 12148170915)) (node (lf 186922681647124) (lf 1130496975696117792) (lf 186922681647124) (lf 186922681647124)) (node (lf 3309861) (lf 12349259798) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 128655075131446) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 105561170149440) (lf 4362592303) (lf 4362592303)) (node (lf 123709823778976) (lf 138004682702958) (lf 123709823778976) (lf 123709823778976)) (node (lf 3391835) (lf 96768029491236) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 983047) (lf 108864805060676) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 864785693166534700) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98530627489893313900199942) (lf 1053959967663243350) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023635) (lf 7674755336560062316552) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 123154362843232) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 1144013269854912564) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 1130485979774369812) (lf 7449747535) (lf 7449747535)) (node (lf 3227907) (lf 87970862596116) (lf 3227907) (lf 3227907))) (node (node (lf 117110136316053) (lf 9371909843336049639448) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 981884782378696758) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1130511269615927332) (lf 135804116066455) (lf 135804116066455)) (node (lf 3309873) (lf 90170288537626) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 14362001480) (lf 6375596059) (lf 6375596059)) (node (lf 1144019871287656606) (lf 981902372551442504) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1603336999258325028) (lf 1130517868967493702) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162479) (lf 891813892429758502) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221798021) (lf 98965107032116) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 9371864818334892130348) (lf 11879620745) (lf 11879620745)) (node (lf 1477224663142137864) (lf 123152148234336) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8523800679) (lf 82472767504396) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473613) (lf 94568200896536) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 963869284357554228) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 1130493676490096662) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195149) (lf 7231916391796985692180) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279781031942) (lf 11543314476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 918839882200711232) (lf 135802505322663) (lf 135802505322663)) (node (lf 1126020317460381850) (lf 16845684774) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277119) (lf 7453223284083444187168) (lf 3277119) (lf 3277119))) (node (node (lf 10625612834976808763408) (lf 123159530176596) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115557171361) (lf 139646433280072) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407411765419) (lf 16846274670) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539321) (lf 104465013653546) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9740205143287027277830) (lf 981890277923356679) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 129204227498147) (lf 1008900881242652716) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314800843) (lf 1130493675550572552) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056411) (lf 96766418878476) (lf 2056411) (lf 2056411))) (node (node (lf 14027071633) (lf 8043555118842196099096) (lf 14027071633) (lf 14027071633)) (node (lf 12953460911) (lf 9371999930721760002100) (lf 12953460911) (lf 12953460911)) (node (lf 5839151171) (lf 1130493676758532122) (lf 5839151171) (lf 5839151171)) (node (lf 3277079) (lf 130851816718356) (lf 3277079) (lf 3277079))) (node (node (lf 1261025489527685140) (lf 119858847760436) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12416622745) (lf 954868682172563520) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451359) (lf 1130507971886301232) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162443) (lf 107762877497376) (lf 3162443) (lf 3162443))) (node (node (lf 1008911880453030032) (lf 14630715482) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 14161584323) (lf 1144026463994675276) (lf 14161584323) (lf 14161584323)) (node (lf 69826438291535) (lf 7674521149379438624776) (lf 69826438291535) (lf 69826438291535)) (node (lf 10200743947) (lf 111062486171696) (lf 10200743947) (lf 10200743947)))))) (node (node (node (node (node (lf 286725) (lf 83571944390680) (lf 909831590682116158) (lf 286725)) (node (lf 2886000675) (lf 15033368672) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 8265105231896812109908) (lf 14161633475) (lf 14161633475)) (node (lf 16040943823) (lf 7231844327605877866504) (lf 16040943823) (lf 16040943823))) (node (node (lf 106507) (lf 1144019866924613643) (lf 106507) (lf 106507)) (node (lf 1053936882281627786) (lf 1144008871808630828) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8634058123378647646346) (lf 1130507969201946632) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105565) (lf 12349177868) (lf 2105565) (lf 2105565))) (node (node (lf 1812111379) (lf 7084360455804573614104) (lf 1812111379) (lf 1812111379)) (node (lf 11879686289) (lf 8043645207327418089526) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 1130507970409906202) (lf 14698586323) (lf 14698586323)) (node (lf 3195163) (lf 693636812295585814) (lf 3195163) (lf 3195163))) (node (node (lf 88520954929289) (lf 12080578612) (lf 88520954929289) (lf 88520954929289)) (node (lf 3422904347) (lf 9371909865326282195008) (lf 3422904347) (lf 3422904347)) (node (lf 105785658223678075989245982) (lf 16443113520) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244369) (lf 114359947362336) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597575) (lf 14362001419) (lf 1071971072872398928) (lf 1597575)) (node (lf 12148056227) (lf 8633886968994110799916) (lf 12148056227) (lf 12148056227)) (node (lf 954875284410613892) (lf 116556286427220) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 974899) (lf 12349145096) (lf 974899) (lf 974899))) (node (node (lf 918813498284261508) (lf 117656804851798) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 95119232770189) (lf 7822284277342989189172) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 1130500272888872972) (lf 121510062301325) (lf 121510062301325)) (node (lf 1148555360443678910) (lf 82473304375316) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 46732801122323) (lf 9371810764144247308312) (lf 46732801122323) (lf 46732801122323)) (node (lf 29140480991253) (lf 9371864823832450269238) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364932) (lf 1130514567882424352) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3309863) (lf 107762206408726) (lf 3309863) (lf 3309863))) (node (node (lf 86871821664394) (lf 116561118134336) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341879) (lf 1144019866925072448) (lf 8523341879) (lf 8523341879)) (node (lf 1859683) (lf 1130517868430622782) (lf 1859683) (lf 1859683)) (node (lf 3277151) (lf 104464611000356) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483200005) (lf 94567328940076) (lf 114362497499206) (lf 2483200005)) (node (lf 11879637157) (lf 963864884029227052) (lf 11879637157) (lf 11879637157)) (node (lf 963883583311200390) (lf 8634085152666482901082) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1859795) (lf 130851011411976) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 1144037459715145824) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 918833288083767348) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 1130494775867523092) (lf 7449731143) (lf 7449731143)) (node (lf 3449251) (lf 6272640663966070390804) (lf 3449251) (lf 3449251))) (node (node (lf 7822230218758660702340) (lf 1008889887468552216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499191) (lf 9371954895824997842998) (lf 1499191) (lf 1499191)) (node (lf 135254360244374) (lf 1130534359360454692) (lf 135254360244374) (lf 135254360244374)) (node (lf 3522869) (lf 909828290133966874) (lf 3522869) (lf 3522869))) (node (node (lf 10805829783) (lf 983112) (lf 10805829783) (lf 10805829783)) (node (lf 35738356162593) (lf 1144031961552699464) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 1130517869235929162) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359091) (lf 7453376409769309945894) (lf 3359091) (lf 3359091)))) (node (node (node (lf 319495) (lf 864791193341919286) (lf 319495) (lf 319495)) (node (lf 12416589961) (lf 8634031084182186917932) (lf 12416589961) (lf 12416589961)) (node (lf 58829979607107) (lf 1144037459111116896) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986667575) (lf 7453205258689818394636) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288604689) (lf 117657945423896) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 981883682867068980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448525) (lf 1130507970141470742) (lf 14027448525) (lf 14027448525)) (node (lf 3211535) (lf 855785094202769428) (lf 3211535) (lf 3211535))) (node (node (lf 118209782210711) (lf 11543543852) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 1144019866924679232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305037) (lf 1130507971483648042) (lf 15101305037) (lf 15101305037)) (node (lf 3506497) (lf 828759099197227040) (lf 3506497) (lf 3506497))) (node (node (lf 123705863954585) (lf 139652204838996) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933595545760) (lf 8043744298613848326220) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 876645) (lf 76974940848136) (lf 876645) (lf 876645)) (node (lf 3383707) (lf 8781559999676346351658) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 12080021515) (lf 909834889216999492) (lf 286739)) (node (lf 15235063971) (lf 983140) (lf 15235063971) (lf 15235063971)) (node (lf 46734143692867) (lf 8265123246295321624660) (lf 46734143692867) (lf 46734143692867)) (node (lf 140203773485263) (lf 87970057289736) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1155211) (lf 123154362794056) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 9371999926323713490988) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448843) (lf 1130517864806744072) (lf 5436448843) (lf 5436448843)) (node (lf 1810621) (lf 7305793435686459179020) (lf 1810621) (lf 1810621))) (node (node (lf 5570224147) (lf 8043591147639215128600) (lf 5570224147) (lf 5570224147)) (node (lf 12953460881) (lf 8633941017687197483062) (lf 12953460881) (lf 12953460881)) (node (lf 14430134467) (lf 1130514567479771162) (lf 14430134467) (lf 14430134467)) (node (lf 3211553) (lf 7305649325995941199894) (lf 3211553) (lf 3211553))) (node (node (lf 101715631349909) (lf 112162400469046) (lf 101715631349909) (lf 101715631349909)) (node (lf 172626681348122) (lf 9371927879724791709760) (lf 172626681348122) (lf 172626681348122)) (node (lf 193520556818464) (lf 138001461477438) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424597) (lf 91270471270436) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 819207) (lf 7674728344649111994430) (lf 1335443)) (node (lf 810742502000967812) (lf 8043600165833586163756) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 47833655337027) (lf 8634058128869695373398) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023669) (lf 7305766411889671651336) (lf 2023669) (lf 2023669))) (node (node (lf 139271) (lf 1053962168901124186) (lf 139271) (lf 139271)) (node (lf 103915728511117) (lf 864790091347263540) (lf 103915728511117) (lf 103915728511117)) (node (lf 990906280989769868) (lf 1103490769752735756) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2105569) (lf 84672327663636) (lf 2105569) (lf 2105569))) (node (node (lf 10182981044251920580612) (lf 83570937364504) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973740181) (lf 8043744286519220420662) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653250196) (lf 137999447474208) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3244331) (lf 114359276273686) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 12885721152) (lf 1302559) (lf 1302559)) (node (lf 140200686117047) (lf 112157031759944) (lf 140200686117047) (lf 140200686117047)) (node (lf 6913024067) (lf 1130534361105285182) (lf 6913024067) (lf 6913024067)) (node (lf 3440993) (lf 909817290991157284) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 94567329103916) (lf 130855440597066) (lf 11074084997)) (node (lf 12416589991) (lf 7896125292435443646508) (lf 12416589991) (lf 12416589991)) (node (lf 963883583311200390) (lf 119854821310554) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007253) (lf 6272559594774731063308) (lf 2007253) (lf 2007253))) (node (node (lf 1433759) (lf 9329115236) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 8265096207105371308084) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 134702523645972) (lf 14027448519) (lf 14027448519)) (node (lf 3178761) (lf 7453232284685629177876) (lf 3178761) (lf 3178761))) (node (node (lf 30238247673875) (lf 1053925882802782232) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512780695877238806) (lf 1144014369366769718) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 1130507971215212582) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359035) (lf 7305793443383040573466) (lf 3359035) (lf 3359035))) (node (node (lf 12819095703) (lf 13691027532) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421881) (lf 1144034160575987784) (lf 106115691421881) (lf 106115691421881)) (node (lf 7449960523) (lf 1130534361910591562) (lf 7449960523) (lf 7449960523)) (node (lf 3252619) (lf 114360350015526) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 100064887078966) (lf 1368199) (lf 1368199)) (node (lf 828759099600830600) (lf 8634040091381441675308) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291233317385788735498) (lf 1144042956669255786) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139654554370230) (lf 91268860657676) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 10805715085) (lf 10201382936) (lf 10805715085) (lf 10805715085)) (node (lf 1369121227842879504) (lf 1008905280631341108) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101206673) (lf 1130514567211335702) (lf 15101206673) (lf 15101206673)) (node (lf 3178773) (lf 107762072190996) (lf 3178773) (lf 3178773))) (node (node (lf 7896026205551489900678) (lf 139649520484396) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 9371864829330008408128) (lf 12416639157) (lf 12416639157)) (node (lf 53332690034767) (lf 1130514568553513002) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162439) (lf 882806692772347936) (lf 3162439) (lf 3162439))) (node (node (lf 123708011454617) (lf 128657222615126) (lf 123708011454617) (lf 123708011454617)) (node (lf 1597507) (lf 981896875664425036) (lf 1597507) (lf 1597507)) (node (lf 827437) (lf 7453151213295266594824) (lf 827437) (lf 827437)) (node (lf 3539327) (lf 12349472816) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1106053) (lf 589831) (lf 936857586492899398) (lf 1106053)) (node (lf 8338730055520019054755) (lf 15704457322) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 9371927890719907987540) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958097) (lf 91268592222216) (lf 1958097) (lf 1958097))) (node (node (lf 1155085) (lf 1008922871206674439) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 7822239241346715402292) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167947789) (lf 1130534357481406472) (lf 5167947789) (lf 5167947789)) (node (lf 1720444884563640414) (lf 9396011020) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013707411) (lf 810731503863889944) (lf 12013707411) (lf 12013707411)) (node (lf 417827) (lf 100062269603894) (lf 417827) (lf 417827)) (node (lf 8043744303020015894674) (lf 1130534358689366042) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3178789) (lf 93468555034646) (lf 3178789) (lf 3178789))) (node (node (lf 828746454143238280) (lf 123157516910646) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565801316524) (lf 9371954901322555981888) (lf 105565801316524) (lf 105565801316524)) (node (lf 123709890896033) (lf 2007224) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359063) (lf 93469494558756) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 835595) (lf 111063425695806) (lf 1089541)) (node (lf 56628540203047) (lf 7527136367765052981292) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 1008923972329013334) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007219) (lf 107761266884616) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723245044590002182) (lf 1144034161448697946) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846773498580123788) (lf 981883680853655604) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465227) (lf 16442818572) (lf 5436465227) (lf 5436465227)) (node (lf 3187075) (lf 7231844334202947633172) (lf 3187075) (lf 3187075))) (node (node (lf 117110136283283) (lf 918817894920978456) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447573) (lf 9371909859828724056118) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 1130500274499485732) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211569) (lf 7453205266386399789082) (lf 3211569) (lf 3211569))) (node (node (lf 6375612447) (lf 139650862661696) (lf 6375612447) (lf 6375612447)) (node (lf 140200551833759) (lf 116554944118856) (lf 140200551833759) (lf 140200551833759)) (node (lf 6778806341) (lf 138001863393348) (lf 6778806341) (lf 6778806341)) (node (lf 3391845) (lf 7453250308979743342630) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221601413) (lf 1008905279020367879) (lf 13221601413) (lf 13221601413)) (node (lf 1515687) (lf 918828888829296684) (lf 1515687) (lf 1515687)) (node (lf 44535120437257) (lf 1053962167626055770) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147495) (lf 81373255860236) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 1144042957273284714) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 8043744285419708792884) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 16845537300) (lf 16040714439) (lf 16040714439)) (node (lf 3293449) (lf 7231889370199221420052) (lf 3293449) (lf 3293449))) (node (node (lf 84022336846697872777953286) (lf 98967589650476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 1053942376416755766) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820241050) (lf 1130514568285077542) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3522875) (lf 114359544709146) (lf 3522875) (lf 3522875))) (node (node (lf 35736342700049) (lf 139651667968076) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197744825) (lf 128649974808648) (lf 141300197744825) (lf 141300197744825)) (node (lf 61030076801067) (lf 2007134) (lf 61030076801067) (lf 61030076801067)) (node (lf 3449251) (lf 96768432144426) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9739988966106397196292) (lf 100064618807350) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7181033515) (lf 981879283612598316) (lf 7181033515) (lf 7181033515)) (node (lf 129206375243971) (lf 1130485978969063432) (lf 129206375243971) (lf 129206375243971)) (node (lf 3080313) (lf 828759097855049740) (lf 3080313) (lf 3080313))) (node (node (lf 11879456905) (lf 6641602569237720039448) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 98964100382772) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 137998776385558) (lf 6107603027) (lf 6107603027)) (node (lf 3162391) (lf 8781559987581718446100) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 112162266251316) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 954868680830386240) (lf 12416639129) (lf 12416639129)) (node (lf 52232909938767) (lf 1130534359763107882) (lf 52232909938767) (lf 52232909938767)) (node (lf 3342663) (lf 104464342564896) (lf 3342663) (lf 3342663))) (node (node (lf 1008911880453079192) (lf 14630551642) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5570617411) (lf 1008918473428697164) (lf 5570617411) (lf 5570617411)) (node (lf 61030076833871) (lf 7231799291609604079624) (lf 61030076833871) (lf 61030076833871)) (node (lf 9060679691) (lf 107763951239216) (lf 9060679691) (lf 9060679691))))) (node (node (node (node (lf 1597573) (lf 14228185172) (lf 936859785516154954) (lf 1597573)) (node (lf 55528894275589) (lf 7822230229749414133804) (lf 55528894275589) (lf 55528894275589)) (node (lf 116561924366530) (lf 1008922872817385556) (lf 116561924366530) (lf 116561924366530)) (node (lf 2105521) (lf 882806691161735176) (lf 2105521) (lf 2105521))) (node (node (lf 9887797121270329483274) (lf 1008923973335646294) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 97318390292645) (lf 819754096281436212) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 1130491476795719692) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153061709118619886) (lf 828744804740546580) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 14161207443) (lf 8633895965198249279512) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 8043699250522946633782) (lf 12148170899) (lf 12148170899)) (node (lf 1531270608053633044) (lf 1130500274231050272) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162407) (lf 104463671476246) (lf 3162407) (lf 3162407))) (node (node (lf 6107160603) (lf 12214796342) (lf 6107160603) (lf 6107160603)) (node (lf 4362592287) (lf 1144019866924908608) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652128) (lf 1130511271360757822) (lf 140752589652128) (lf 140752589652128)) (node (lf 3440987) (lf 891813892295540772) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630585349) (lf 1106040) (lf 8781541999571487998020) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 8633941012189639344172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 1144031961552830550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023603) (lf 111059801817096) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 1053965467167572064) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 8043699249423435006004) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 1130488178797658132) (lf 5302214727) (lf 5302214727)) (node (lf 3252619) (lf 8781370836397368541204) (lf 3252619) (lf 3252619))) (node (node (lf 117110136283269) (lf 8265123213309972791320) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 9371927874227233570870) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135254360342726) (lf 1130512369127571492) (lf 135254360342726) (lf 135254360342726)) (node (lf 3375413) (lf 7453250302382673575962) (lf 3375413) (lf 3375413))) (node (node (lf 4228112407) (lf 14630469704) (lf 4228112407) (lf 4228112407)) (node (lf 1144019871287591070) (lf 1008923970718318664) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 61029808365639) (lf 16443293766) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244399) (lf 12349390886) (lf 3244399) (lf 3244399)))) (node (node (node (lf 7231862348606289805445) (lf 98965107179572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1450149) (lf 7896161321232462676012) (lf 1450149) (lf 1450149)) (node (lf 1663051) (lf 1053965465221365856) (lf 1663051) (lf 1663051)) (node (lf 8523800663) (lf 6272586616372495335436) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957261) (lf 98966247473176) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 9371909858729212428340) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 1130494776001740822) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244301) (lf 7305703368091958116372) (lf 3244301) (lf 3244301))) (node (node (lf 100615582834835) (lf 112161729380396) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968320663) (lf 954868679756546112) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305051) (lf 137999850127398) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 90170691190816) (lf 3350935) (lf 3350935))) (node (node (lf 10625756950164884619280) (lf 14227898452) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 106115288670369) (lf 139646433427528) (lf 106115288670369) (lf 106115288670369)) (node (lf 1126030764498763978) (lf 138004682096734) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3187075) (lf 7453376411968333201450) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9731907717) (lf 1053947873035026439) (lf 9731907717) (lf 9731907717)) (node (lf 129204361715875) (lf 8634085127377715462188) (lf 129204361715875) (lf 129204361715875)) (node (lf 129207314768067) (lf 1130494775062216712) (lf 129207314768067) (lf 129207314768067)) (node (lf 2105595) (lf 882806691430170636) (lf 2105595) (lf 2105595))) (node (node (lf 14027202705) (lf 774702705502683160) (lf 14027202705) (lf 14027202705)) (node (lf 12953460909) (lf 864791188845625398) (lf 12953460909) (lf 12953460909)) (node (lf 5839151123) (lf 1130494776270176282) (lf 5839151123) (lf 5839151123)) (node (lf 3293463) (lf 7010456384819777716246) (lf 3293463) (lf 3293463))) (node (node (lf 1261025489527685128) (lf 123157382692916) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953526425) (lf 9371900858127027437632) (lf 12953526425) (lf 12953526425)) (node (lf 69825364418639) (lf 1103490772168654896) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195211) (lf 7453376406470775062560) (lf 3195211) (lf 3195211))) (node (node (lf 1335331) (lf 139652607492186) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 1053954470105104460) (lf 15235326147) (lf 15235326147)) (node (lf 69826438291503) (lf 82472499068936) (lf 69826438291503) (lf 69826438291503)) (node (lf 10201686040) (lf 114361021104176) (lf 10201686040) (lf 10201686040)))))) (node (node (node (node (node (lf 548869) (lf 11543085063) (lf 12752191550) (lf 548869)) (node (lf 11208532131) (lf 139653010145376) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 963886875201421396) (lf 15235375299) (lf 15235375299)) (node (lf 16040943791) (lf 7305631303900850290696) (lf 16040943791) (lf 16040943791))) (node (node (lf 221195) (lf 1144019867797536832) (lf 221195) (lf 221195)) (node (lf 1053937981793255562) (lf 1053936877919060012) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058124478159274122) (lf 1130511267736879112) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105533) (lf 101164465766412) (lf 2105533) (lf 2105533))) (node (node (lf 5570207763) (lf 810731500642664472) (lf 5570207763) (lf 5570207763)) (node (lf 12953460881) (lf 8265006136212335362102) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 1130511268944838682) (lf 14295916739) (lf 14295916739)) (node (lf 3244315) (lf 828750302432985110) (lf 3244315) (lf 3244315))) (node (node (lf 101715631349911) (lf 139650057355316) (lf 101715631349911) (lf 101715631349911)) (node (lf 172627486720042) (lf 8265123235300205346880) (lf 172627486720042) (lf 172627486720042)) (node (lf 1843297) (lf 16845766704) (lf 1843297) (lf 1843297)) (node (lf 3342673) (lf 10738188320) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204363) (lf 14630469639) (lf 1507422) (lf 1204363)) (node (lf 12148121765) (lf 7084369473998944649260) (lf 12148121765) (lf 12148121765)) (node (lf 116561924366468) (lf 9371999948313946046548) (lf 116561924366468) (lf 116561924366468)) (node (lf 811059) (lf 101164197330952) (lf 811059) (lf 811059))) (node (node (lf 7527046280383705464964) (lf 1008926172627337306) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 8043645206227906461748) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 138001058463756) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105599) (lf 8781325800401094754324) (lf 2105599) (lf 2105599))) (node (node (lf 46732801155093) (lf 918817891968155672) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347856932) (lf 954863183272247350) (lf 169328347856932) (lf 169328347856932)) (node (lf 1098999269653364884) (lf 1130517866417356832) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3326247) (lf 7674737329858134196246) (lf 3326247) (lf 3326247))) (node (node (lf 119857371897994) (lf 117660629778496) (lf 119857371897994) (lf 119857371897994)) (node (lf 96114251527134608588390430) (lf 954875276826345544) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6913040483) (lf 16443228222) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 108862657576996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 94567328956460) (lf 13288325190) (lf 4630683653)) (node (lf 12416508069) (lf 94564711465004) (lf 12416508069) (lf 12416508069)) (node (lf 113263053914246) (lf 1008926171352268890) (lf 113263053914246) (lf 113263053914246)) (node (lf 1859763) (lf 5534689831825006821388) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 9328967780) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 9371864822732938641460) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 1130496974890811412) (lf 7449862223) (lf 7449862223)) (node (lf 3514795) (lf 6494001592850987663380) (lf 3514795) (lf 3514795))) (node (node (lf 954862087049461892) (lf 9371954879332323426328) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307581975) (lf 100062404050998) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108003719927611542) (lf 1130496976098770982) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3359031) (lf 12349292570) (lf 3359031) (lf 3359031))) (node (node (lf 12819112095) (lf 17046683720) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028272) (lf 1008926169741606984) (lf 175926223028272) (lf 175926223028272)) (node (lf 65427854647335) (lf 16443326538) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391859) (lf 108862791794726) (lf 3391859) (lf 3391859)))) (node (node (node (lf 581639) (lf 918834388870463542) (lf 581639) (lf 581639)) (node (lf 1515697) (lf 8043744281021662281772) (lf 1515697) (lf 1515697)) (node (lf 99739700883462732043010058) (lf 128650914381924) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114783959) (lf 7453223273088327909388) (lf 17114783959) (lf 17114783959))) (node (node (lf 5436088337) (lf 119856968712216) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 9371927873127721943092) (lf 1450033) (lf 1450033)) (node (lf 15101206735) (lf 1130511268676403222) (lf 15101206735) (lf 15101206735)) (node (lf 3244303) (lf 12349243412) (lf 3244303) (lf 3244303))) (node (node (lf 6715326495144419672198) (lf 11543560236) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 7896125303430559924288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804045) (lf 1130511270018580522) (lf 14832804045) (lf 14832804045)) (node (lf 3522881) (lf 7305703374689027883040) (lf 3522881) (lf 3522881))) (node (node (lf 123708011454623) (lf 119861129461846) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595480224) (lf 963882477154910284) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 876621) (lf 828743704423596040) (lf 876621) (lf 876621)) (node (lf 3408255) (lf 11409276970) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548883) (lf 12080734260) (lf 936856486981271620) (lf 548883)) (node (lf 11476983971) (lf 17046683748) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 981901273710936148) (lf 46734412161093) (lf 46734412161093)) (node (lf 140203773485231) (lf 828752500516749320) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269899) (lf 9328951368) (lf 1269899) (lf 1269899)) (node (lf 3288703019) (lf 1144008871808794668) (lf 3288703019) (lf 3288703019)) (node (lf 44535388921869) (lf 16442785800) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153058959936684220) (lf 108861046964236) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 5570256915) (lf 8264952076524132401176) (lf 5570256915) (lf 5570256915)) (node (lf 3691421747) (lf 864791192066850870) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1130517866014703642) (lf 14430134419) (lf 14430134419)) (node (lf 3244321) (lf 90170020102166) (lf 3244321) (lf 3244321))) (node (node (lf 101715631349897) (lf 116560447045686) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559221) (lf 1008911876358930496) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457250336) (lf 138001998348358) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473749) (lf 828755800930730020) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597587) (lf 1106020) (lf 107764890763326) (lf 1597587)) (node (lf 1368103) (lf 819749696892747820) (lf 1368103) (lf 1368103)) (node (lf 56629748359235) (lf 981902374564741206) (lf 56629748359235) (lf 56629748359235)) (node (lf 2056437) (lf 7674701293364533772296) (lf 2056437) (lf 2056437))) (node (node (lf 647185) (lf 119856096542810) (lf 647185) (lf 647185)) (node (lf 103915460010125) (lf 8633941016587685855284) (lf 103915460010125) (lf 103915460010125)) (node (lf 990904631520952460) (lf 1130512367516958732) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105537) (lf 6272613642368306118676) (lf 2105537) (lf 2105537))) (node (node (lf 10182981059645284720658) (lf 7822338305145354944536) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 103915996995733) (lf 963870382527004726) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 1130534359092019232) (lf 1761367) (lf 1761367)) (node (lf 3260715) (lf 10067099670) (lf 3260715) (lf 3260715))) (node (node (lf 2214846491) (lf 12885737536) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117039) (lf 1053954470104891464) (lf 140200686117039) (lf 140200686117039)) (node (lf 15772442819) (lf 1103490773510832196) (lf 15772442819) (lf 15772442819)) (node (lf 3490145) (lf 114360215797796) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 1144008872681259052) (lf 13959413840) (lf 13221568645)) (node (lf 11879637129) (lf 8043699245025388494892) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453701) (lf 1144034160576069722) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007221) (lf 6493920523659648335884) (lf 2007221) (lf 2007221))) (node (node (lf 1695903) (lf 139647305891940) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 954862083760619572) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 1130507970007253012) (lf 16040730831) (lf 16040730831)) (node (lf 3211529) (lf 91269397528596) (lf 3211529) (lf 3211529))) (node (node (lf 30238650343447) (lf 1053925883742339096) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 1053942375477198902) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275530) (lf 1130511269750145062) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391803) (lf 107762474844186) (lf 3391803) (lf 3391803))) (node (node (lf 855771900802187414) (lf 13691043916) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115691421857) (lf 123152013983816) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449960491) (lf 16443375696) (lf 7449960491) (lf 7449960491)) (node (lf 3375481) (lf 11140841510) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1630343) (lf 1053942377423388726) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 9371909854331165917228) (lf 1400875) (lf 1400875)) (node (lf 113813212455107) (lf 1130480481410842632) (lf 113813212455107) (lf 113813212455107)) (node (lf 25233924214) (lf 828755799320117260) (lf 25233924214) (lf 25233924214))) (node (node (lf 11879456909) (lf 128653061865496) (lf 11879456909) (lf 11879456909)) (node (lf 1369129474381430800) (lf 9371954894725486215220) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1008921229322190992) (lf 1130517865746268182) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195157) (lf 8781532965983954173972) (lf 3195157) (lf 3195157))) (node (node (lf 7896026205551422750854) (lf 100067638165556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974297) (lf 7896161332227578953792) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825498701915) (lf 1130517867088445482) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211591) (lf 891813892027105312) (lf 3211591) (lf 3211591))) (node (node (lf 123708011454609) (lf 14362280022) (lf 123708011454609) (lf 123708011454609)) (node (lf 4765294659) (lf 8634058123372137234508) (lf 4765294659) (lf 4765294659)) (node (lf 630829) (lf 7674512142180183867400) (lf 630829) (lf 630829)) (node (lf 112159246352395) (lf 101166881685552) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 1138821) (lf 1105992) (lf 13289062470) (lf 1138821)) (node (lf 1351717) (lf 139653681234026) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1008922871475208276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958065) (lf 7453250292487068925960) (lf 1958065) (lf 1958065))) (node (node (lf 9887652990688889487364) (lf 1008922873824018516) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288703013) (lf 8043600170231632674868) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082885) (lf 1130484879725854732) (lf 114912724082885) (lf 114912724082885)) (node (lf 1720444884563640382) (lf 130851279847436) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161191059) (lf 9371756720948718764056) (lf 14161191059) (lf 14161191059)) (node (lf 417811) (lf 1144014369366540342) (lf 417811) (lf 417811)) (node (lf 1744981) (lf 1130493677161185312) (lf 1744981) (lf 1744981)) (node (lf 3195173) (lf 7305703369191469744150) (lf 3195173) (lf 3195173))) (node (node (lf 828750302635278472) (lf 12214632502) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564735) (lf 105559962189888) (lf 1564735) (lf 1564735)) (node (lf 141302345375905) (lf 2056376) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424599) (lf 828759099465662500) (lf 3424599) (lf 3424599)))) (node (node (node (lf 872488965) (lf 15704342535) (lf 114361960628286) (lf 872488965)) (node (lf 10846928735012479320070) (lf 7822284272944942678060) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687883331) (lf 117655798054998) (lf 56630687883331) (lf 56630687883331)) (node (lf 2056439) (lf 7453376393276635529224) (lf 2056439) (lf 2056439))) (node (node (lf 1187979) (lf 123152013983751) (lf 1187979) (lf 1187979)) (node (lf 846771849111306380) (lf 1008905279020531764) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465223) (lf 137998105296908) (lf 5436465223) (lf 5436465223)) (node (lf 3195139) (lf 7305631310497920057364) (lf 3195139) (lf 3195139))) (node (node (lf 99516071190661) (lf 8043744270026546003992) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 8265123229802647207990) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672326) (lf 138001058660388) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244337) (lf 87971265249306) (lf 3244337) (lf 3244337))) (node (node (lf 2080595991) (lf 13690830920) (lf 2080595991) (lf 2080595991)) (node (lf 864796144030826654) (lf 116556286296136) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778806309) (lf 1130534361507938372) (lf 6778806309) (lf 6778806309)) (node (lf 3408231) (lf 7305703377987562766374) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074183301) (lf 1008905279020367883) (lf 11074183301) (lf 11074183301)) (node (lf 1368201) (lf 8633995055385167888428) (lf 1368201) (lf 1368201)) (node (lf 1477224663142154308) (lf 9371999951612480929882) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8121147479) (lf 8781316788803793485836) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140957193) (lf 1144042957541720170) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 8265105214304626065460) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 1130488178931875862) (lf 1712209) (lf 1712209)) (node (lf 3326217) (lf 7453250299084138692628) (lf 3326217) (lf 3326217))) (node (node (lf 84023517438318590189256710) (lf 100067101294636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841255) (lf 9371999931821271629878) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126020867820175514) (lf 1130517866820010022) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3162431) (lf 10335535130) (lf 3162431) (lf 3162431))) (node (node (lf 53330676293657) (lf 117661971955796) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691323553) (lf 8053882952) (lf 106115691323553) (lf 106115691323553)) (node (lf 61030076604459) (lf 2056286) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473785) (lf 909828291207708714) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760533807327459983364) (lf 1144014370239397942) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 8634058105779951190060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 1130488177992351752) (lf 129207314784459) (lf 129207314784459)) (node (lf 2089211) (lf 7305703363693911605260) (lf 2089211) (lf 2089211))) (node (node (lf 14026940553) (lf 7527046284777389129752) (lf 14026940553) (lf 14026940553)) (node (lf 12953460911) (lf 1144013269855141940) (lf 12953460911) (lf 12953460911)) (node (lf 5704933443) (lf 1130534358420930582) (lf 5704933443) (lf 5704933443)) (node (lf 3211543) (lf 114359142055956) (lf 3211543) (lf 3211543))) (node (node (lf 18143619768329) (lf 116560312827956) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526453) (lf 954868680964603968) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451415) (lf 138001058758704) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424585) (lf 7305793446681575456800) (lf 3424585) (lf 3424585))) (node (node (lf 1008911880453079184) (lf 14630568026) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13356277955) (lf 1053954470105088076) (lf 13356277955) (lf 13356277955)) (node (lf 69826438324303) (lf 7305586267904576503816) (lf 69826438324303) (lf 69826438324303)) (node (lf 10200743943) (lf 7453376415266868084784) (lf 10200743943) (lf 10200743943))))) (node (node (node (node (lf 1138823) (lf 14227767307) (lf 13557497930) (lf 1138823)) (node (lf 10773132750418740527108) (lf 8043591158634331406380) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 954875284410613892) (lf 9371954912317672259668) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1712305) (lf 891813890416492552) (lf 1712305) (lf 1712305))) (node (node (lf 112711552868493) (lf 1008923970718318603) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511147) (lf 9371765743541136310324) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849485) (lf 1130493675819008012) (lf 121509793849485) (lf 121509793849485)) (node (lf 9445881521099734106302) (lf 7231799298206673846292) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14161240211) (lf 9371765728147973521432) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 918834386253217846) (lf 12282388643) (lf 12282388643)) (node (lf 186922681532436) (lf 138001058627616) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211559) (lf 855766398881218582) (lf 3211559) (lf 3211559))) (node (node (lf 6107127827) (lf 139650191573046) (lf 6107127827) (lf 6107127827)) (node (lf 8523358271) (lf 1144019866924924992) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214430625952) (lf 1130512370872401982) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3490139) (lf 936849888569327652) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 983051) (lf 114362363281476) (lf 1409392645)) (node (lf 12282290339) (lf 864785694508711980) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 9371999949413457674326) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056419) (lf 909801897828368392) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 123153356161031) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 8265060178308352278580) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 1130491477332590612) (lf 6375989323) (lf 6375989323)) (node (lf 3260675) (lf 828752501322055700) (lf 3260675) (lf 3260675))) (node (node (lf 810731505810817156) (lf 8634058094784834912280) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 1008906378800791606) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211594469526) (lf 1130514568150859812) (lf 118211594469526) (lf 118211594469526)) (node (lf 3391797) (lf 93468823470106) (lf 3391797) (lf 3391797))) (node (node (lf 6375596055) (lf 15033172040) (lf 6375596055) (lf 6375596055)) (node (lf 9371810785588483047582) (lf 117654455763016) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 61029808365607) (lf 16845946950) (lf 61029808365607) (lf 61029808365607)) (node (lf 3285391) (lf 104464745218086) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 98965375615028) (lf 1105927) (lf 1105927)) (node (lf 12416491657) (lf 8043735273822407524396) (lf 12416491657) (lf 12416491657)) (node (lf 58829979623499) (lf 123153356193888) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523800631) (lf 7453178237092054122508) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731785) (lf 105563317338136) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 8265123228703135580212) (lf 12819226791) (lf 12819226791)) (node (lf 12396576851988690042896) (lf 1130496975025029142) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260685) (lf 7453277320681902964756) (lf 3260685) (lf 3260685))) (node (node (lf 100615985504407) (lf 116559775957036) (lf 100615985504407) (lf 100615985504407)) (node (lf 7010591510958326464662) (lf 963875879145504832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853205) (lf 1130534359494672422) (lf 14832853205) (lf 14832853205)) (node (lf 3375425) (lf 7305658338692754096160) (lf 3375425) (lf 3375425))) (node (node (lf 10625756967207516225552) (lf 14227914836) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197630113) (lf 954875277900152908) (lf 141300197630113) (lf 141300197630113)) (node (lf 1126030764498763946) (lf 5903588682303826657288) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3219847) (lf 7674755355251759988778) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10268778629) (lf 1053947873035026443) (lf 10268778629) (lf 10268778629)) (node (lf 783720904639398026) (lf 94564845912108) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8043708269824413548682) (lf 1130496974085505032) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056413) (lf 891813890684928012) (lf 2056413) (lf 2056413))) (node (node (lf 7674638256168252833928) (lf 8633850929201975492632) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 7527136373262611120182) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 1130496975293464602) (lf 6107586627) (lf 6107586627)) (node (lf 3326231) (lf 7305604289999667413014) (lf 3326231) (lf 3326231))) (node (node (lf 88520954929301) (lf 12080414772) (lf 88520954929301) (lf 88520954929301)) (node (lf 864792845495992472) (lf 8043744292016778559552) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 105784551419033653416149022) (lf 1130512369932877872) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293515) (lf 7674737335355692335136) (lf 3293515) (lf 3293515))) (node (node (lf 2617548835) (lf 15033204832) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1144026463994691660) (lf 13624729795) (lf 13624729795)) (node (lf 13503516619794991923246) (lf 7453178234893030866952) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 819738698689216519) (lf 11811930160) (lf 819738698689216519) (lf 819738698689216519)))))) (node (node (node (node (node (lf 286727) (lf 11543863340) (lf 104465953439806) (lf 286727)) (node (lf 11476967587) (lf 835684) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 963886876543598676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114718415) (lf 7453205256490795139080) (lf 17114718415) (lf 17114718415))) (node (node (lf 352267) (lf 117653516124167) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 1144008871808647212) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1130512367248523272) (lf 1679437) (lf 1679437)) (node (lf 2007261) (lf 7305766414088694906892) (lf 2007261) (lf 2007261))) (node (node (lf 1812127763) (lf 7527082313574408159256) (lf 1812127763) (lf 1812127763)) (node (lf 1581233) (lf 864791190724673590) (lf 1581233) (lf 1581233)) (node (lf 14295916691) (lf 1130512368456482842) (lf 14295916691) (lf 14295916691)) (node (lf 3277083) (lf 7305631311597431685142) (lf 3277083) (lf 3277083))) (node (node (lf 101715094462601) (lf 105565330604086) (lf 101715094462601) (lf 101715094462601)) (node (lf 172627486720026) (lf 8634058116775067467840) (lf 172627486720026) (lf 172627486720026)) (node (lf 53332689952801) (lf 138000521216048) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375445) (lf 130852622024736) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335435) (lf 14630838362) (lf 15973417070) (lf 1335435)) (node (lf 11611185285) (lf 7527091331768779194412) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 8265123247394833252438) (lf 1630279) (lf 1630279)) (node (lf 679987) (lf 1071957875511640072) (lf 679987) (lf 679987))) (node (node (lf 918828891648401546) (lf 119855827959898) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915728511141) (lf 8265006135112823734324) (lf 103915728511141) (lf 103915728511141)) (node (lf 990906280989769924) (lf 1130507969470382092) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17249067233) (lf 6493947549655459119124) (lf 17249067233) (lf 17249067233))) (node (node (lf 46732801122309) (lf 954846689523990552) (lf 46732801122309) (lf 46732801122309)) (node (lf 169328347856916) (lf 954863184614424630) (lf 169328347856916) (lf 169328347856916)) (node (lf 1098995421161226388) (lf 16442982432) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162411) (lf 108861718052886) (lf 3162411) (lf 3162411))) (node (node (lf 119857170497674) (lf 119859653066816) (lf 119857170497674) (lf 119857170497674)) (node (lf 106115691372719) (lf 981896874993221704) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181475939) (lf 16845881406) (lf 7181475939) (lf 7181475939)) (node (lf 3342687) (lf 7674755351953225105444) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9463472261) (lf 1053936879865249836) (lf 130855172161606) (lf 9463472261)) (node (lf 11208532105) (lf 1053936877918814252) (lf 11208532105) (lf 11208532105)) (node (lf 117661100425350) (lf 9371954915616207143002) (lf 117661100425350) (lf 117661100425350)) (node (lf 1728691) (lf 5903624713299868942348) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 128652189450340) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 7896161325630509187124) (lf 7449468971) (lf 7449468971)) (node (lf 100949364644900102929465414) (lf 1103478675661520916) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 3547567) (lf 7231871355800711905300) (lf 3547567) (lf 3547567))) (node (node (lf 954862087250813060) (lf 1053925882802765848) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11437512784544503578662) (lf 1053942375477182518) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 1130500274633703462) (lf 1794139) (lf 1794139)) (node (lf 3424567) (lf 104463939911706) (lf 3424567) (lf 3424567))) (node (node (lf 10671579287) (lf 119860458373196) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028256) (lf 119853479051336) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012121219142) (lf 16845979722) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473779) (lf 8781541983078813581350) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1122439) (lf 981884783653765174) (lf 1122439) (lf 1122439)) (node (lf 1450121) (lf 963864884968865836) (lf 1450121) (lf 1450121)) (node (lf 99740291179273090748661770) (lf 1144042956669141092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114783927) (lf 90169349013516) (lf 17114783927) (lf 17114783927))) (node (node (lf 5436219409) (lf 123155503644696) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 1008905279289163828) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206733) (lf 1103490770423824406) (lf 15101206733) (lf 15101206733)) (node (lf 3260687) (lf 104463537258516) (lf 3260687) (lf 3260687))) (node (node (lf 7895918115861830975622) (lf 128654404042796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653868811560468630) (lf 918839883945574464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008927827197329612) (lf 1130512369530224682) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3547567) (lf 96767761055776) (lf 3547567) (lf 3547567))) (node (node (lf 106113677861009) (lf 123159664394326) (lf 106113677861009) (lf 106113677861009)) (node (lf 9445602264933327044768) (lf 8634040108973627719756) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 876589) (lf 7231790284410349322248) (lf 876589) (lf 876589)) (node (lf 3441023) (lf 909828291610361904) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548899) (lf 12214951990) (lf 13154844740) (lf 548899)) (node (lf 12013887651) (lf 15704342630) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 8634058127770183745620) (lf 55530505183301) (lf 55530505183301)) (node (lf 1144045712696787118) (lf 7453223270889304653832) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1400971) (lf 112159514984524) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 819754093060210740) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 16845438984) (lf 42336231399437) (lf 42336231399437)) (node (lf 2089087) (lf 111060070252556) (lf 2089087) (lf 2089087))) (node (node (lf 10134659219) (lf 810731502521712664) (lf 10134659219) (lf 10134659219)) (node (lf 434227) (lf 9371810780636921724982) (lf 434227) (lf 434227)) (node (lf 14698569923) (lf 16845586458) (lf 14698569923) (lf 14698569923)) (node (lf 3277089) (lf 91269531746326) (lf 3277089) (lf 3277089))) (node (node (lf 6789122479188201341064) (lf 117659958689846) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953559213) (lf 8634085138372831739968) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457250336) (lf 138002266783818) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490133) (lf 7305676355290286866468) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 819211) (lf 7674737351848366751806) (lf 1597603)) (node (lf 30239724199971) (lf 8633895976193365557292) (lf 30239724199971) (lf 30239724199971)) (node (lf 47834058006599) (lf 9371927891819419615318) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007267) (lf 104462731952136) (lf 2007267) (lf 2007267))) (node (node (lf 647175) (lf 1144034160575987719) (lf 647175) (lf 647175)) (node (lf 846773498580123812) (lf 918833285130944564) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989720716) (lf 1130514566540247052) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17248821441) (lf 6493974571253223391252) (lf 17248821441) (lf 17248821441))) (node (node (lf 99516071190675) (lf 918817893578801176) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 963870382661222454) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641470535) (lf 1130494776941264932) (lf 52232641470535) (lf 52232641470535)) (node (lf 3309867) (lf 130851950936086) (lf 3309867) (lf 3309867))) (node (node (lf 2214846487) (lf 128655746220096) (lf 2214846487) (lf 2214846487)) (node (lf 140200686117023) (lf 112158239719496) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772442787) (lf 1130517868833275972) (lf 15772442787) (lf 15772442787)) (node (lf 3514795) (lf 11006623780) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 864790093830291508) (lf 15972810846) (lf 10000375941)) (node (lf 1450151) (lf 8265060173910305767468) (lf 1450151) (lf 1450151)) (node (lf 40136939708425) (lf 1053962166686498906) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023543) (lf 7231790286609372577804) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 128649974824967) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 954862085102796852) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 1103489670777962516) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 8781397857995132813332) (lf 3227913) (lf 3227913))) (node (node (lf 47832447000599) (lf 9371999915328597213208) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 100063612026934) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 1103490771497566246) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440955) (lf 108861986488346) (lf 3440955) (lf 3440955))) (node (node (lf 1318945) (lf 128656551526476) (lf 1318945) (lf 1318945)) (node (lf 106115691389105) (lf 1144037459110920264) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459499) (lf 138002668699728) (lf 7181459499) (lf 7181459499)) (node (lf 3408249) (lf 130853024677926) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122313) (lf 1053942375476805643) (lf 1122313) (lf 1122313)) (node (lf 3154485291) (lf 8265123224305089069100) (lf 3154485291) (lf 3154485291)) (node (lf 129206509478091) (lf 1103463281693196296) (lf 129206509478091) (lf 129206509478091)) (node (lf 25233924214) (lf 7453250294686092181516) (lf 25233924214) (lf 25233924214))) (node (node (lf 14026940557) (lf 10201530392) (lf 14026940557) (lf 14026940557)) (node (lf 1369129474381414416) (lf 98962892423220) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1728595) (lf 16442900502) (lf 1728595) (lf 1728595)) (node (lf 3227925) (lf 108861583835156) (lf 3227925) (lf 3227925))) (node (node (lf 1253401) (lf 105565196386356) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 8043735284817523802176) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701911) (lf 16845717546) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227975) (lf 909828290536620064) (lf 3227975) (lf 3227975))) (node (node (lf 864779649745617040) (lf 139652339056726) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5033730115) (lf 981896877006602316) (lf 5033730115) (lf 5033730115)) (node (lf 1957999) (lf 81372987424776) (lf 1957999) (lf 1957999)) (node (lf 117656804573195) (lf 104465416306736) (lf 117656804573195) (lf 117656804573195))))) (node (node (node (node (lf 1204357) (lf 1138760) (lf 108863999950918) (lf 1204357)) (node (lf 55528894275619) (lf 17046683768) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289283) (lf 1008922871609426004) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040730801) (lf 96766150443016) (lf 16040730801) (lf 16040730801))) (node (node (lf 9887797105876965343236) (lf 1008922871206674443) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288702989) (lf 819754094939258932) (lf 3288702989) (lf 3288702989)) (node (lf 121510062301387) (lf 1130485979237498892) (lf 121510062301387) (lf 121510062301387)) (node (lf 1720444884563509310) (lf 6124994653782087483412) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10403111059) (lf 7084369463003828371480) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 7822338321638029361206) (lf 12282405043) (lf 12282405043)) (node (lf 186922681647172) (lf 1130494776672829472) (lf 186922681647172) (lf 186922681647172)) (node (lf 3227941) (lf 96767089967126) (lf 3227941) (lf 3227941))) (node (node (lf 828750302635262088) (lf 12214648886) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4362592311) (lf 1053947873035321408) (lf 4362592311) (lf 4362592311)) (node (lf 140752589652176) (lf 16845832286) (lf 140752589652176) (lf 140752589652176)) (node (lf 3490135) (lf 7305703376888051138596) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409359877) (lf 15704612970) (lf 12751454270) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 8043645201829859950636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 1144031961552814166) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023651) (lf 108860778528776) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 123154362826848) (lf 1187975) (lf 1187975)) (node (lf 846773498580074636) (lf 98962757976116) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6376005711) (lf 1130534357749841932) (lf 6376005711) (lf 6376005711)) (node (lf 3219847) (lf 7453205263087864905748) (lf 3219847) (lf 3219847))) (node (node (lf 117108257235077) (lf 8265105198911463276568) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996881045) (lf 8634058111277509328950) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419007622332438) (lf 1130507971080994852) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260721) (lf 7453223280784909303834) (lf 3260721) (lf 3260721))) (node (node (lf 4228112411) (lf 14227767368) (lf 4228112411) (lf 4228112411)) (node (lf 1144019871287656622) (lf 1144030862041055304) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6778560549) (lf 1130514570432561222) (lf 6778560549) (lf 6778560549)) (node (lf 3457383) (lf 96768163708966) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221666949) (lf 98965375451188) (lf 13221666949) (lf 13221666949)) (node (lf 12416589989) (lf 918828890037256236) (lf 12416589989) (lf 12416589989)) (node (lf 1477220814650114056) (lf 1144034160576233562) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8121147447) (lf 7305586270103599759372) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731789) (lf 139647037456504) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 963869283015376948) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 1130491477466808342) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178765) (lf 93468420816916) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279848181766) (lf 105564659515436) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 1144014369366933558) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224362949183415074970) (lf 16443031590) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244351) (lf 7305649331493499338784) (lf 3244351) (lf 3244351))) (node (node (lf 53330676293649) (lf 119860995244116) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197744801) (lf 139646433263688) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407411962059) (lf 16443621486) (lf 131407411962059) (lf 131407411962059)) (node (lf 3506553) (lf 12349423658) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9740205138888510980100) (lf 963875882433953856) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 9371927868729675431980) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509461699) (lf 1130491476527284232) (lf 129206509461699) (lf 129206509461699)) (node (lf 2056427) (lf 7674638245168773726220) (lf 2056427) (lf 2056427))) (node (node (lf 11879587985) (lf 7822194189957278826520) (lf 11879587985) (lf 11879587985)) (node (lf 1450159) (lf 1144013269855158324) (lf 1450159) (lf 1450159)) (node (lf 6107619411) (lf 1130491477735243802) (lf 6107619411) (lf 6107619411)) (node (lf 3227927) (lf 9932881940) (lf 3227927) (lf 3227927))) (node (node (lf 18143619751945) (lf 117659824472116) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288703129) (lf 8634031095177303195712) (lf 106115288703129) (lf 106115288703129)) (node (lf 69825364451407) (lf 1103486374122078256) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457353) (lf 7674728328156437577760) (lf 3457353) (lf 3457353))) (node (node (lf 8265006124671624741008) (lf 128657491050586) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13624713411) (lf 112158239916108) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324271) (lf 7453160220494521352200) (lf 69826438324271) (lf 69826438324271)) (node (lf 10201653272) (lf 108863462883376) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 1204359) (lf 14228217940) (lf 13960151120) (lf 1204359)) (node (lf 10773348923200854310916) (lf 8264952087519248678956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112163408068740) (lf 116555078467668) (lf 112163408068740) (lf 112163408068740)) (node (lf 140753461969072) (lf 909828288926007304) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 112711552835717) (lf 117657073123414) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 864790089333997620) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 1130494775330652172) (lf 121510062301381) (lf 121510062301381)) (node (lf 1153061709118619838) (lf 7305586274501646270484) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 7748434236364146507923) (lf 864774696171208728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 918834386387435574) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1130507970812559392) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227943) (lf 7305793441184017317910) (lf 3227943) (lf 3227943))) (node (node (lf 10404368998033136959498) (lf 12885491776) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356211743) (lf 1053947873974894656) (lf 35738356211743) (lf 35738356211743)) (node (lf 140752589553824) (lf 1130514569895690302) (lf 140752589553824) (lf 140752589553824)) (node (lf 3211615) (lf 12349374500) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483134469) (lf 1138808) (lf 13154107460) (lf 2483134469)) (node (lf 12282355879) (lf 9371810775139363586092) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821735768159698950) (lf 1144031961552978006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056403) (lf 114358336749576) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 123154362990688) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 918833286741590068) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 1130493676355878932) (lf 7449731147) (lf 7449731147)) (node (lf 3293443) (lf 7305649324896429572116) (lf 3293443) (lf 3293443))) (node (node (lf 954846693886673028) (lf 9371927857734559154200) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002857884217955877012) (lf 8634085132875273601078) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135254360342678) (lf 16443015204) (lf 135254360342678) (lf 135254360342678)) (node (lf 3424565) (lf 96767358402586) (lf 3424565) (lf 3424565))) (node (node (lf 6375858207) (lf 819272) (lf 6375858207) (lf 6375858207)) (node (lf 1144019320927797406) (lf 117654589980744) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 56631493189671) (lf 138001997611078) (lf 56631493189671) (lf 56631493189671)) (node (lf 3309935) (lf 7305793449980110340134) (lf 3309935) (lf 3309935)))) (node (node (node (lf 73735) (lf 1144013270727770164) (lf 73735) (lf 73735)) (node (lf 1515685) (lf 8265096202707324796972) (lf 1515685) (lf 1515685)) (node (lf 50033081278531) (lf 1144037459110953056) (lf 50033081278531) (lf 50033081278531)) (node (lf 7986798679) (lf 84671790792716) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473609) (lf 10201137176) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 981883681524891700) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502292496) (lf 1130500273559961622) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3293453) (lf 96766955749396) (lf 3293453) (lf 3293453))) (node (node (lf 118209782161559) (lf 119858310889516) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 981890277923422272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853197) (lf 1130500274902138922) (lf 14832853197) (lf 14832853197)) (node (lf 3408193) (lf 91270202834976) (lf 3408193) (lf 3408193))) (node (node (lf 87046201075363972919787536) (lf 128657088397396) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7121298999747529801888) (lf 954875279242330188) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1126030764498567338) (lf 828739306377019400) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3416479) (lf 111062083518506) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10268844169) (lf 1053947875249963072) (lf 10268844169) (lf 10268844169)) (node (lf 8633859947400709554314) (lf 1053936877919043628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634004080183119200394) (lf 1130500272620437512) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2056381) (lf 909828289194442764) (lf 2056381) (lf 2056381))) (node (node (lf 1204243) (lf 774702706844860440) (lf 1204243) (lf 1204243)) (node (lf 1450157) (lf 7822284278442500816950) (lf 1450157) (lf 1450157)) (node (lf 6107586579) (lf 1130500273828397082) (lf 6107586579) (lf 6107586579)) (node (lf 3490073) (lf 7453178242589612261398) (lf 3490073) (lf 3490073))) (node (node (lf 84122774184073) (lf 12080431156) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228276267) (lf 963875880085143616) (lf 4228276267) (lf 4228276267)) (node (lf 105785658228184424664121374) (lf 1130514568956166192) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359055) (lf 108862389141536) (lf 3359055) (lf 3359055))) (node (node (lf 2885984291) (lf 15033221216) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 1053954471044661324) (lf 14161600707) (lf 14161600707)) (node (lf 13503584176538181550126) (lf 84671522357256) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 963853892201398296) (lf 130853695766576) (lf 963853892201398296) (lf 963853892201398296)))))))
set_option maxRecDepth 524288 in
private def p35909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36400340af8cf219dc05784bf098a130c8b191a1a14236fa8b8c0ab229a448416e8dd90cea35841a79171077d467e37b8152a33b13146b8519b81fe041c8998cfca33301cc0008152a32f025417391958db2464e3ee8732a323024426480d0a31f4624059518d8f961bda8c5c53319c1462637b91878f961b92055c24901551ce63608738a30b460c68881bd19a9460e0da81b919e545f6002843a800f0b0433c867705ce4424398800700c201943598cdd19d21c9c85082750baa33aa8b3c085010e33f2105c0e701be322a055c2dd011645840358dd90cfe19d4320863f055e459c05583bb077e0f041a7835722ca0344889917b023e45f46b08ce11aea340416381b5010a12c4045863f0c7a018488480e701be364464080470992132c052820b0942101a8bfd17f23020a2467f81b519bd460667e81b519b945fe66c81b519f145f66ba9179a2f234d28bdc08b220545e61448d60a2ef1f6c37940ab85ba022c8b08dd90356072c0e481c522e2021c16380ab1a66336467c8d151a82038c262913502ea34d41288c788157376416e808b22c245c41638087038a072c0d580ab1a36337c6c384c522e645dc63f513580c244d28bbc2511ae945ce030803901ba05d48b4c073220f02cc88386ca8157376416e808b22c2459c8b881ff038a07240e581ab019a19fc157806b051202ac1a78240815745cc04586790cee02ac07180e722d2349488e8d22a2eb14cc0ac5173858e021c8b987310d661b846708d9700c213140595173858e0baa8b8c1c50392072c0d58d5f19fa33746b88d190582021403084c501c602cc37086b30e6235841608675069e45be1db916d87820bb28b5c7bd0e0d45a616380870cf219dc25f85d514ea09d439486b70dc602cc0718cf70a9634aa8b3c67f05ba19ec33a823d076e0efc0e2825307d1459633f867b0cea02e407590f49a7334e463c844f1a75458e16380871afe34f46918dc90512038c2629108a2c319dc1068284a2bf19d41e7915d869e0eda84cd09905cd456e29d8166a2b30af403186750166442437283c10d760edc38f83430469455e88783c106860eda8aac1b502a5454e1739099046945463ed871aa29f1f74381514d8cfe19dc8a5c2b3056e023c16c9146a2930adc8a3c2070509451624386790cee428424d84991b8236d46e883ed089a45046ed51438fb61daa8a0c4b500ca06e405986e10dca1acc35d87810ede136c2b48438a27f1f74371513d838a19d416983d5077544ee38481daa1ef19fc33d867521ed43f6320863500d201ac1b190fca2731acc3658072a26f19d40e283d1077544d608380b30dc21b8c37286b30d6e1aec38487030dee076c0cf856902a944ce0e490f2a2630144050512f821e0592896c23522571be43de8720a253054c03991278de61f6c36551258e161bb63ee86eca2470c1c1f451218cee445e0479116a23f011c0c18080a23b1264240511b8d821c8a88cc72301661b04374510b8cf2442a88bc2d90501445633a835107a20eda889c679222302340d2510f840608d2886c6790349442e08b81a8a2130b9c0598731220f1f6c370510585ce1cc435986e1016644046ed5103809e0282880c6790cee130425e90ff9b8242846e550fd8cea031406383bea1f719d487cc0b901760efa87bc0bb01e643d61f483baa1e719e4831c08d03510ee63289062876f0ee406583b68e9319dc33a82e10c1e03341dd46c78d8e1d22878c51921df1e3c33886c58d8a1f5a876d0cf21d71b243f050e982be0d8a873c6530cd91d063c7830f0d8a1d0419350e58ca21a5a85fd0bf0e95438e19390e18f9e1cf63ef873ca1b7193486d46c38fa21b0c3b083c48f271e4c364c6c90f9a19c286fc4f10a31437632f84330a69436e18b833aa1b3048419350d78c4e0c9a86ac6510ce1434e1048030a1a31b243ae50cf8cba1a5a866c6c90eba0f1a865c3c706921d743a2c7e30e8943261868326a18f157c34650c58866411a861c14f06914306274861e8f171f4c3c546ff8d8a1bfa85fc7e30f9942f627585a0a1771f8c3c9473f8fa61cfa17cc30b05f2034285cc02b005a16c285bc2d904f942d62af8475094d42ce33690b18b1242be3e887d30f5542b62788516a157005c016841ca153023c10382d904fd4296341868b0ac24292853c6830d16158c852c1f303e207141f050a3865e044c09e507987fa41e2850c091099e0ff4242509f8c9a0dd41c68338a13b043c09e509b85d6426638d90978fb61cc23aac7db0ea9425633a86a921270e3c3465091817a03340f8508f80da1112846c06701e20624040508b8f7a1be2105c0c3019200c2104c2090416192229ec53d211301b42678444888701b42678442a10f03c40e1818303dd144e08a8512a10b18dc321853e8b1b15b42c6508381e2070c0c181f0a103062c19a8146a0ff05f483ec10f027d07e62b184ae83e707e405c81f2a0f7032c0fa50798122133c23e45438a8618e429e50778b2a164c34650759912152c6485073a0e214f2835c09107ee41aa838c4cb20df01b41fa8444a0db019c07a8080a0d71254264847ca0d3132c2215067841a09f23d9c7df0f6541962b1868ca0c719bc34a90618f9a417e3f187e0a0bb1954338505b8cae19c282cc5050a0e00c282bc311072e0e1282ac20d05ae0902829c56909ee1532828c43308a9) (ReplayFast.packedGroup 6 0x47660d781b519ed475e6ca916f1bb212fc04488a91b0a02ac33b91d719ba023c16c8281050a313c143802b03f6335c89980e319aa06b48ac51d781120b042ea820304d2097c6398cd901be0a2413a91d58e52464e8c982eaa3a70a2464e508d809242328b7c0ab22de35228e8c03700e5473e0da911319f545be6ec80ab1b0a22a48b78d450baa336c33f86770cea473c68b83d1076e0dcc1b5826904be31ec1578d2f05122a2c54488fd144619440b990e3861e438c33751cf9bb202ac6c288a919b612fc04491b78582461e0d7826904be31ec8b98d2ea2df336c03084bf01120b0433b808f05b20a041428287005644cc67d81b5189e345c87ac0e32345313e33a86410c6a071489b8363077d22a60558c4f1151233e6a985c31b6d22a60e588451bb2361416080ab0cf619e433b916721ea22a44678d530122303c30f8771099241ac64f84811a9a0a2c020848705d6465404c511f8fba1b6253bc0ab1b0a29dc607c0e701b235543b88c9e94ef376405586770cf242846a884c3235e3614160867b14ee0bac39886b3236e29d4539914c94ef0a24697825f1a91233e6ec80ab0396211446788a9179243d48b38d850cf219dc53b90a1230e0a2469e825f1b1d29de6ec85c30406018c6c282c10cea36dc607911f0be737642e18d850cf219d42f985f1015e1dc48a68cad14ee03640cd9158981f37642e18d850cf60a2c5398cac979319e433b8cfb1a16170c8508d069153072c4228d0f1bb243d42ea81cb108a459c4678d85015645bc6ad84bf058219f433d86790cee18fc31681b90a96187c6248bc9115235448388d4d0822303a454c6790cee2f2445483f1086611ac3bd86b70dc61e7c059857d01c6037c2c28d17210631ea8dbc6e10e4e09d40ff819b1a5e02cc13080df18f545be6ec90f5039621148b38d85051a080c03185d5058219d488fc2750e4e1ca435986b70e621c748878343076e0f041744c0f8a46303a87ac1cb108a459c4678dd91b0a0b0405586790cee19d46a28cfd00c6170c6b390a1223e35ac6b884bf0372152c05986e10dc61b9435986b70d761cc4381871f21ea08d4534c34322dd233e0e588451bb2361416080ab0cf219dc53490a1119e313c6a28d7119fa35ac2628089223e018c6b88675037246dc05991090dca0f0435d83b70e3e0d0c11c511f80d2034c07180df01b2346463e911f194146de6b8854b037202240318287236e02cc06980df01b231f48be8ca0a36f022403186e30dca1adc35d87030e3e08dc87ac00b033d313e33b808f05b20a048db914d039601a433f867b0cea011c074826104d20204157818305b243d2467c1cb14d221146ec8d85058202ac46791870baa473467d8c4f1ab547360438063040646ac8e5c27523931c748e0c7dd0e51313e6ec80ab1b0a29a40e588cf230e175433c86770a96313a8c3c087039619dc33c90a1108a01a46858d531b9206e410184c522b2034c07180df01b2348c644911f195d456e8c3871e919f2114160915b097e17542fe87bb0d761c7c4678d5b237b018c8d548cf8cf219dc4678c4f2356152c67d515b85160a2414380870cee19e48508845058232bc6858d531a7a372403191ab00a213140dc871f0d761b9405980e71b862a1e04580ef014129a66c291c1051a29a2539c7710c3d29a633d861f2382259453480ab235e37646c287710cfe09b415782c10cee098453985d5141d29ce6a98c892356037c84d4a69a38202ac8d781cb108a37646c282c1229a29a45438a7305162592539c087193e326464d91ab01c606b488c4a69839636146ec8a7314d22a1e26284c31b7d29ce034863f0c6a034c06f80d918da060c040801722b529a68a691c1015636146ec91af0396211416086790cea18fc31a91bd051629cc543853b14d215d46ea51bd810e327c64c8cb5237a46aa8e3c1ad0166025c8e2c6e10fb61b5a8e1c053014947068e080ab1ade46de33b808f05b20a048db914ca383072c034867f0cf619dc33a91c1011e0b64140828507760efc8a6801906a203a4040818307d1470605591af1bb23614160867f1a8a02bc07a8261055e34c40fe82370e361acc398917d194246fe06c829305d545f604580470141447601a86c100ee08dc365800f0d661dac21d477189924472360c71b0e461acc36086cb0ee245f28dec71f037246ee35d91b98dca02ca8dbc08b039619dc33a82d905020efc151835104d546d605986e10dca1acc35d86cb0ede45f68be8076a3670b646b051b18e720baa8d7c06300ca35428d6c1fb0509445669591151b2d46ae1018236a23b022c33c8677223946a61e881eea34f19fc33d86750c8218d41b183e9076d46961f58444a2e3170c21d510b80c619dc11a910f03f6357c16c8284909b19e433b84bf098635fc8508d7c908b023488540ab8cea0b7405581ab077e0d5c0d59113230902be33d861e815737648b880ab229a448416e806b0cea02bc0e2913707760efc1ab8d75194a0f041459163096212e4262884501a203e46e748458cee19d442688490be22112057c67f0cf619d405783e9076e0d5c6ba82c7010e329414580d91b2e33842628061234702cc37086b30e620baa057c2c7010e453489082dd0cea09141a78251076e0efc1e081cb015e468c8b18c9b192e32748b98c6ca347346c6998c7f22e6337a8b1c0870516)) (q (ReplayFast.packedGroup 6 0x47428ebc6750cee183c2589108a3a70b942f951d186a205928e7c18d07a203c40f751b7a3b233540d68cd6a34f09d4059913f0e51461e3ed8726994b32948e98ca0a2ff19e433b90a123b633a401a916f82ea01ca8b1c6790cee35ac8508d66a2b3023c16c867705020a1414381fb22b1456e33c86770902476c2438035012d4476031910f0472170c6b34dbda2b6443a6d7c7cb0e3d32a606f80d918d93296149828b1a6132763868c398f961b3a607c06323a1252e33c8677097e130c454cd532142354235dc061016646240ac45f38156376433c86770cea361416088a922de17cc6a98cdb181e024485080611aa2130c61c894b1a8a021c64e83b70686329468b9137019e1214016913319f606d408380b30dca1aec37b81590a66356a652c087098646da64ec5f3015645bc6a98dd91b0a22a461c894b1a8a021c33b8679214235442618cdb05820f448c38d16987319dc33c90a11aa2130c66d8061181e0b0433a86410c6a0d8c8d383b7038a313c1e082d9239e35140438a7781661b84359c6b30e620bb22f9c8a91bb2361405586790cee19d432086350be60d8c8d383b7189e030406782d914ee1214016913319e2459c33b867921420f0403182c11ac2363468082030986170c0da823722c61c7c65286bb0ee21b946c880e7016529de2f9916f1b1d17ce12f85f294d31f8c3a5494b812219e433b867505b20a140178485019a1eee1dd86b786de0efa2f9d16f115237646c282c10cf219dc13485f3214233ac69e8c8903fa037c01c86b705d6018c33a87310e6a1acc35d871b0d9e08d4039834302ea0edc1e88d228d6f0a1c14491211ad517ce134916f1bb23614160867b0be634f469d8a690986170c30f8c791a76018c33c877120d6327469c911c8be745bc6e381fd1bb23614454916f0f7602ac35b867b0cf219dc048894b0b86187c26a84c923b612140418293005a17cc8998bc89297361453481fd00c637641608237129636f2534c0df01b2082c3b88c6c92973764261871b0d661b5c0488d850cf219dc53480af0ee213248358c6d0902321404182930082252a534c71b0d661b5c36580910cf219dc01c86c100e61144227817514d234946d7913707ee033c2424a69812219e433b8771099241ac654848101060a4c4a5c48701311eee03182c10cf233ac66c8c7319d207f406f84c30b8608dc3608451089e33b48358ce48d6f45bc4548dd91b0a0b0405586790cee19d4320863512960edc1b187bb0d6e336c67590a104be33a466c85c30512473235bc0ab1b0a22a48b7894b0f76021c31a86410cea0edc1b183431bb219e433b80611872024435b91d7226e033c242802d14ee44cc67d46b7815618d433b86791bb236148b7867512960edc1a1864111520d8c3dd80611872428413680870582080c887871d0d6e1ca413a828923ae09a412f81c51a7631e488984c301be45fc5344c39810e0b046a98203221e1c7435b872904ea0a2412f8d3c8f77376433b867523c61eec6b58d53011e0b641408285189e0eec14381fb1a4606ac0e480e323cd1eee0308675076e0d0c6ec82c10cf219dc8508c3905b235146b384c30b8608e438f86bb0f7617f261cc6770cf2428404886750c7e18d41dd80cd090a15140178285187235128f1c6790cee19d46758cdd01220b6414283bb005e0334242494ba2de22a405586790cee19d48f1894b19d6337404891ea9297478c8b788a91b0a02ac6ec86790cee19d48f48091129635148f5c2d9050a313c01791a7090a0dbc8d9c0cd077d252e320863512960d8c8d991ea929719dc33c90a10122018416091e106de0f448f580cf05b212146b38d19005a0fac26185c301c606bc8998b4d1296053c21f876f22ce46ea8f5c6770cf2428404886750c7e18d41df80cd090a151401782851873359c6b885c30a6630e28f4c6771ad6354c04782d905020a146278287005607ec691913301c606bc8f3cd0b010a45642628dc8a3c745bc8f18d8f015622a48f191a7189e033c06083c11bb2361433c8677090a00b489986770cf24284136867b0c3e13543b8918523ce476c6df84c522c5479e13684c322c632928f1c3d123ad476e33c8677012242842408cad093236e28ebc08722de22a46ec8d85058202ac33c867723ae354c66d8d172142461c2618d50a3af3614134918104be021c8b788a91bb20b0433c867722ae0a2466c8d3d23c642840d78d3b098629a28c0c0e301be31da8b7cd851b2a475c07180df22de0f448ed516fa2de46041018dd90baa018c0448d85058219d41db8343221e1c7435b872923cb0a3413a51d79bb246042ea91d71b2a45bc25f80891b0a0b0453481ab036a455c144825f222633e28f1c25f1a29455e10180630cea09d439387290d661adc398871d22ae0b9a8f0c67506f60dcc1db4a6980c60b0433a80b30dc21b9435986bb0e621c7c534910ea3bf0c948eed0e10cdd46068eb8d951bb212fc0448d850582460489091dd1a32477c1348c7ca3bf06bc8b9825f1a6147766ca8675038a44dc1e880bb076e0dcc0f751938392444a36cd1930db146066ca916f00c6376425f808911523614160867f050e4774157825d18fa037c8d181ab222646028eed14d01160a1c8eb8d9522de376425f808911523614055867705b20a14627802b03f644cc8ec915901c6037c8edc26918ed) (q (ReplayFast.packedGroup 6 0xe5c1d18ba0961719d433b8b55073a2c2a84fc265213d43461e290d10e95427e42286410c6a19d433b8361213e0bec54590f3145d427e320863506c219d433b909f16162e84879c3a31b15427e320863506c219d433b8d8b073a0e5c5aa426f839209ba633c24306bd2ab687083249533344c49ec6911a21246e273861e85eb072c1b141a985ea464c0d449118cea09be18383ba835306a468042578cb615bc34b41a985ea47dc143912104ae06a43a587e30e7619e433a86770f76478489b91e90356072467b8cd519fa459c688826f241231d40ba894f123624f41b58577122245cc18942f585ea2a646bc826505ea362a54cc25705ea340c4228ce3050e0c546b1826f03521d2c3f1873b05124804666810122fe0c4e187832484af0bd4143834306260f8c18a8d6304de0d0c1f18287062a358c043884519c6362c12b8289051e35e41318c83222603340d581c11b52347c8b984bd098212dc8ed8d9e862b023433b831484af362c04682870cee34dc12b8d792406329c1458d63040e0a0a1f1c67523ee0dfe0e483be86270c441a182f503521d2c3f1873b050e19d433b8d03224247dc1db83bf19fa072c0e28cd519ee34048f08375079e482467f8c75051205d4192891085eb0a1c33f86750cf619dc1ca837f05ea0d0c1d1839711aa234c5d0831319fa0a0c140802b041a032c1678cfb07c20d141bd816519a90c4e33a867711aa0e541438641240a427c57c8313062b0a0c140802b019643ca189c6750cee319c69842f586fe0e540d4874b0fc61f34143867f0c8218d433d867707c60e741898315011a21141b08b0b07c20bd41408d60862b0a1c33b8cfd2426023c18a43e386fe0e5414386750cee2354905884519fa484c18ac1fb05050c4e33a867706260dbc5d090d5173d0c4e33a867716aa43545a941a98c8218d433b8315072a0dfc1c5831306220c3c909884524160e7455681a9048a47e41b38b0a83532114046867f0c5a19e432086350cf619dc1b08b0b15320f8c19d81c1022206a2556c6410c6a19dc55691f9213e0d8454c4aad8cfe18b43208677155a2c2c1b58338a4270a1c33c867b0cee33f40478283050200640178207041a02ec06782b9059e0b6c2428cf919f633fc6898d0b0526018c11a8089097e326439180a50f4a121c3be846707de3414250861e86ff09bc1bf9213242a0e7490c8d012412091412b8c7519f633fc02f80df0d67443c359871aa43333e41448cff242f09946805215872a19d433b8b55242a33e41448cff04ca190431a824f06bd484e1bf86750cee0e8c1cb8ba12426485612f8d00a427190433a867719f2427c57c8c678432319a1bfc3950cfe19d433d867706fe0e8c1cb8ba122260704908c30707c9481633f867b241e023433f86790cf6095c909437f908a02341bf83950cfe19e432086350cf619dc905839d240a4844122825706ce2c2c909c3e5034b07040d25211908a19fc32086350cf619dc9085205908a19fc32086350cf619dc902921186c22c2c907c30707c148163208677240a0dac84f8b0aa40b21149058677240a2a645a9865123be08645a3520da40e0f92902c6410c6a4812905c6410c6a19d433b8b5506c248161298366862b0e1c1c4831506220c3c137917fa2fe48148c98c751a024826131825d19fe0a2467c5205850e320c90291e7194d4816147828b1a6e09646bc517fa2fe340c9028d1f240f07048895205908a338c06e8175240921160e38844a40b47f402f828700e61b2c3ed871b221e352c9018ca7051e0a2c69b82431af1480e0468679034a069c05c80170141480604691ff8cf247ea8fec08d0cf200dc66691fb8222069a8bfc05f010e19d48fb919323f60eec06681ab0396071466a8d1119ee03740ba81530de61be43ed87bd0d961b9c05984c1097a12dc8bf8d0aa3f719dc68091f986de0dd454c51f785c247d616985f2a3e70c441d18386a3df03ac8bd47e18fc61f8487246c98d921d2a8e9ccfd0baa342a87bc0b901e243da83ad07518e915e625884d1099a15e488480e71b9e370c2a58d0c8af3066c2bc8d10815b474c172867f0cea19ec2f982e1015a0edc1df81c507d102b689091d305d20b942f982e121fa190431a86750cee0d0c1b181cb07760f04056918589a6183a056c84522ce466c8d7918501a602b406c80e723de47c406184d1099a082c6aa8cb11a1a373c6e18db9221e011c05283f10a961c8c24387a50efa11928f8c6750cee183a8f7cca11ada022c8f6c4cd01a1466e15d82bd1a8946168d7884505ce1cd43e5871f230a466c8878d48a33746bc6a2823503fa0984698518585ce1cd43e5871f0d9e46bc8b39185221e08d463e8d67000601dc30984511ad946168d78cfb1aa246143098d54a30b12d48d181b91ab50ba617285f305c219fc33a867b0cee1d241e083e9038a0efc1a183570c1e184c269824904aa082c17482ef0e6a1f2c35c86f722ea0aec8c2517580c235c46b3919b037a45d28c2c06105c219d433b860f09a6134404391d7230a06f48998dbf192235046e480ff03fe00e48f5c3f100210ba61058cdd05760ba46768ce90e6a3364639845100ca1f2c01c86cf00ed22a626084bd115147a633a81cb06a20efa8f3c0e922f9440e05c80bf2205474e8e991e385c219d433b87bb23b3033430747bb8cea1eea8e8c0690396) (ReplayFast.packedGroup 6 0x1c8c8878235235a35c28ccc05f0da61bec8cc520da42a0b2466681c10356032c02f80dd01aa326c900829f197a34640b98101221e44ac0a94009a42a0b2466681ab019a032c02f86750cee48343de86e70e4208d400480b3243b183c90dc4c52201483690a8ccd108a07243208635045a0d9c0cc81a50382483490d82ff0cea0c5451882711a31486e0e080cd019619d433b86912433183c6965215999a07240e081ab017e017c33c91fd1a3e03740ba91ff80e61b2c3ed86f323fd484e33c8675073a2cea906c6f92409482e34883a4a41302cc1d286e70f7a1d62902c1ab017e017c33c817523ff054c07f81a6999b33340e081c9108a017c33f86750cf6335c67180dd059247fc1f291c50786480c1d18882a40721140e08cd70392338c1e18cf323c206ac53b5139a2721b828ffc84519e647840e48ce30592070466b80dd0356017c06591f901661b843ed86cb240232e401b817700e547e6043808319ba478e14f8c96a3c319e433b84bd098233ac8508ce8999b07040e480cb017e017c33c8677068a47f468f80dd02ea01cc36587db0dc21bcc66682c31ac6472e142802b034d33360e481c11a3e05d406e8da90356017c33c86772396333408081550a6636748508d9f0112476e25e80b2a39702fc8ff51c59af20d1466f5193a31a1c1289fc011016644fc35a472f8f4a1cba8bfc1cb06bd458633b8d331abe023c8a3515da2ba344a14dc207053545761c08d72a2af0b3c6a25133821e47423b9c75b0ee50a7e0458677053e0a02886d1c5016543ce37180b2a1e303749038d16a19b357c857c3811af1427e33a915ca12f023c46a429b8cee023c14d8282947705cc51d4cbf993a076264ac035006e32fc64a82a9199134a661c86da99f3041c0a94cf18ad2317a65dc2d307752cfe1ce83c4966f19fc33b82b7056a2be6167828491ab19dc46a474d8fbe1d3254cc05f01ba06bc0ec8153231a1c32545c7bd0e5928ee0bb8cd6929f1e9436f42a9811603b41549130927b0ba43b048d5841a0b5c14248d3930223b409289de90ff1ef4373487d99e234a40ba8c8e909313cc87846c58d8a1e3a3e8d0af0b151e6633a83cf076d1e263ef87988e9746343954579a19a1d2a174c7d30fa109be37480b284731f7c3c441a9861e0c9a0d2c6790cee06a413782e9109208e442285791af2338c03081a51a3e038c0d7887f019603346d4887d1ac60a148b0802f1a96121415e8d9f011212f48d1487d8cea19dc43e860f1b5521f6262887c90ff2124886487d8576021c87a41a5909219e40d2486f848a362a436c2851ac515e6422867f0cf615e49068b0a8af3212433f86410c6a0d9c1b0823f22c209141b782af0f7508e61748d030af208e4393c3c1161508e60d482e91a0615e4436826f19fe0afc33f867b16160f8411c8cfd22ce21f41578cfb04ba080c63a827501be1c9c84b82e6847319ec33f826f05d2340c2bc8b0b07c20dec1ba82390196031c33e862d0cea19dc31f82d705b633ec689893d15f2253c5aa834519aa0594087886f197515e611c826f19fe0ba468182bf0352190431a8343047e33ec1af836f06d60dcc2bc826d05b6344c33a867710fe24f45d0487f8cfa18b433a86770c7e0e7457c894f061e0e2c3a587e30e760c9c090886f824a149461247bb8cea19dc545839d147515e60318cfd22ce080c8e5910e84730ba4681826f035219fc33d886f19f608e42bc83e107ca0dbc3dd486f9a06212433f86750cf619dc8b0887d10de2a2c1ce8a3b06de0f82437c67f10dd21f6681867f10da21be15782451a0121b633a867721e515e60d4826f10920ba433f867b045a08e41e083e106de0dec2bc48498cfe19dc047808b056621223ddc6790cea19dc0e181e519aa34441a28b55166e15b459f457980c609bc67f82e91a060afc0d486790cea19dc3dd886d16aa21bc59b85770e361f6c39882e701a603442bc8a988f7709bc1748d03035219fc33a867707460d1454588d319aa0594015828504be0aba1f1c0eb03dd08e611c8cf707c60ba467d826f19fe340c0d486410c6a2c2c1af83730f76034c0f747bb96160d0c15f86750cee1eec1ce88d5213615de03186770aed1eee031867710fe0b9c39a87cb0e3e15de8878235235a33f211cc2e919f6018c1378cff1a060afc0d486750cee06c41e180e310fa2e84173910907461cd425887cb0e3e08e48f885f91a250f8e174857707c6070c67b45779a06190431a836716150f8e0d58cfb00c609bc67f82e91a060afc0d486790cea19dc1e180e310fa2e1c5d091090aee3442174c26f0be61d2413781a907c633fc1748cfb057a018c056914d011617cc8fb867f0cea19ec33b83c123c643f48b283e9038a0efc068834309a213346858d0d0112039c8ab82e719fa1cd414287cb03f61c7c11a42e9815a453404591f70cfe45841748245055d0f8e8fb86410c6a19dc046884507c6072489987bb00560d8c14282e91ae909be0d48675213e47dc13781a9213e19d467c83b7079e340267cc3070352427c89e8cf723ee190431a86750cee0eec0e58cd519f20d8c8f0826318ea05d417f88fc99f347dc33a83bb1a22072c66a81ab017e44f467b8243049a1d248b08cf918ea376467e9167098a0b1c8b9509f85fe427c68186750cee2a2c1ce8307147543ce54583a3145d2c2e33a86771616)))) (q (q (ReplayFast.packedGroup 6 0x32c45487df1a06313c67b47df91520f0437c8da68f8b1f7c3e28628929f0bfc14046f98de608140a480cb0cea313c1db83430df20af41618d1b1a320bfc89046f980be05240d5806f0df122a637981490c8218d41ca8367115121f604282c9019602fc02f8677070235c41428281053e07ec1438cb5046a035401a80950e43253c39146f990fa33e437c87bd0e4244a2454c3450cea0e744ce46f3840a052400480cd019602fc33c86410c6a19dc67d8d17189e0d9c6a58d5b0de622742a58d53090a00bc14283811a8922761cb92128de7081468b8d5b1152032c0a48c4f1a96190431a8367001233ec04281ab019a02fc02f86790cee1bcc6a28285050200bc14384851aa6152c3cc83011a8e037c69c47998cf219d458183a317151bce1028d17019605246278d4b00120e0467d4205a1e2227410291990de60d0c3cc8d48a333227406680cb0cea19dc30785f2840b05d406e805f040a4664386870f0f961ef436786f70e6e01cc0ba81ab00be00040aa852d019a03148cf8d870a6611246be519f81ba0af41765199835603740ba81d8840b08141a187991b2944e602f9138a1e319d41e086f306860edc44ec009039e05240e6486d819602fc33b81fb040621b2379c17501ba00240d5805f040a33ec0428cf90de61be43ed87bd0d961b9c44e80b321e234bc89cc03900e543c606e80b9017e017c0398033006a327c15480a11a8e0a8c8cd4d2d806a025244ec0cd019619d433b894b0c1e3572102c20502ea037400481ab019a032c33a867700160b2c3078d12840b06ac661820502ea037402f8cf90de61f6c365889d194600d40394cc382ea037415e800a913b017c0ba81ab19f21bcc3ed86cb01ba033406586750cee22740058073059600e43078a3b9ae60a6c6a1489d82ea06ac06e82c30015081602f81750356081467c86f30fb61b2c0ba80dd03560334065805f0cea19dc0058073057a0b0c165803922c20a7c89c420582ea037400481ab0196002c15e82c319fe0a7c67e4009819602fc33c8677001208146618d5a840b46640e08845019a032c33a8677212e43c444e921d0409227633e86790c6a19ec33b863f010e020c0448d19194235ac8b190a10ee214cc2a2859d1ada161c44e4205a12e08148cc81c1039206ac02f8a3b1ac6346406e8175239602cc3728d2d0f9600048cf51cba12e033406586750cee0b3489cc60f1ae534b68cc81c1212e34640ba80dd227128ee8cc81c1108a34b451d8175197934b66968205233207240d5805f239600048fe8153058a463a8e5cd2d040a46640d580bf00be19e48ff4d2d838201bc06e918101aa34b468d516f858a0aec6bc513980be44e265ed201197934b60cc81a5038203740708d2519361dc46968d22a1e3425c1029199038207240d5805f1b5234ac6b880dd010e0b1487880b30dca1f2c37b9204a1e3033405f86790cee43c49068dc8840b466400481c1039206ac06680cb018a02fc33c8677068608146ad8da91a56425c6b88d97010e0b141228d4122e643c48fd8dc8a1e3033406586750cee12fc3078dda840b002406580bf0cf219dc1028cc39986472c6a24d39857e4422661c009198622a48cc81c11a2e05d40e48d4b21e206ac02f8087058a45a2661c0372402330a454c6790cee22a2102c0cd019619d433b921d233207040e4805f1a721dac3ed86cb040a00e4911916f1a3d488e10280391a721dac3ed86cb212e46640e0805f244634648b7c0dd22dd48961668d72a44734e43b787cb0dca07040d5805f00de021c1629225016603748c0824b1a3534b62ea86171a59081669c876f0f961b940e081c90356017c1028245244234dc68a8087058a488a102cd390ede1f2c3729097038207240d58d61040a021c9128d36840b0d0c06580c50409489602f82c51a3a488e06e80b2a42b0f0c176520d890a00b40d34d398686466406580c5241a485469c8205840a090269cc0cd017e017c03786790cee34f485084851a760fac1fb85331a7210e2910d0971ac20914698521583920d0c906921f212e48541298d60a43f033406580c5017e19e433b91fb1b3d48560439199038206ac162917304a63472906d097233206640d281c1039206ac044920d0baa358c68c82cd1ac209148b98d30a41b0d0c90692149b33350c1228d98a42b033406580c50cea19dc120860f040a350a906c089212e46640e081c90356033406586750cee183c6d58d2d1ae60b148b95199801206640d2884519b6425c66e91990686483467585d510c233d2906c0cd0196031405f86790cee47ee242802f048147e6227843aa333211467991e10392338c0048cdb212e337416281c119ae03740d5805f010e02cc37387bd0eb2218467a8691074a0f0c670824b19bd33362c384e090c3033406591f0801307040e488450356032c02f8ccd0012335c6718cf301ba0b248f0886123f202cc37287cb0e3e032c05f8677221e08d48d68cdc90c321140e4800919c60b240e08cd701ba33343208635045a0d9c02f867f0cf60f9466f83c310c2480a004c1c100de00248cc80dd2302346a8cccccd038221140d580bf0cf24854164800b147605d48fd8cbca253032c05f8677221e08d48d68d188017017c8cc87a50e4608d400580032251002666681c10356032c05f805f0cee4854164920d001234ac0ba91990f4a) (ReplayFast.packedGroup 6 0x33f48ce81c3016633746b886e5020e1f2c37b85cb22c614cc1cb81588e4f459c0d586790cea19dc0d2872706860e0468c919d038633746b881070d761a442998c550a96458a69ad0a11b9134c684b91670356341668f8d031b56358c6d481c30af6338c05981070dc61f74394877b1a0a17542a5846b001e4792682c1ab0af619e433b8d9f243e42841a18d9d153314cc35d486f82ea2a623ddc1cf040a425c33f867b10de218405583e519361eec12482ae997305d467c47bb8012081484b91670356017c6d48d6f0f760a2465c47bb8cea0f0c1c087bb221228fc2fa8d1299cb1b840594cb9840a35041228d9697931dc46cf486f819a032c33a8677243a0024102909722ce06ac02f88610156326c0598bc90dc21f6c398921510dd326e8b782bf1ac52f2605991a30dc21f6c39892151ac60a2469b4205819a032c33a86770c1e0812436c0cb017e19dc0fd82031a7115ee33c8677097a13046cf90a11b39081610281cb0af61f7e3ef82cb059a352a3efcd5d059236aa2bdc57b040a070c0e580090356033406580bf00be19fc33c867b0cee1f7c6ae8d131b56376c880808501661b943e5871f10da35cc142802f03f612146e5854b046a0d0c44e92110f3121b600483811a251f7e2bd8205039600243ef8d5b1b523444436919e9107130c43ed1a11b9121b60048d11010a06ac06680cb018a02fc02f86790cee0a1401781fb090a372425f84150b8611146df47df8af608140e181cb0356017c33f86790cea19ec2628bc907ca1f7c441808501661b943e5876f10fa21b468b8d4b1aa6351c3488c9a91530f0c5c5486d915219ec33f81cb03860f9406580bf0cf219d433b81fb03fa21b414291610d2234646b58c9b8786152c5c548a9898a06ac02f808501661b943e5871f0dc21f6c398867b0cfe072c0e183e5046a0d0c65c8691193622a4691854b113932e606580bf0cee358c6bc8281050e0baa64dc69111520f0c64d889c9153021426286790cea2e2c4548c9b8a9635fa441c67b0cfe08140e581c307ca131400481ab0cea33ec6818cf719fe1a441e1888311511f7e10281cb03862f2426280090356021c3ef8cfb1a0633dc67f83c311512f26262857b001206ac06680bf00be19e433b8c9b034a33ec65c916719fa474c05985d5214212143728bc91a0e0fac1fb87cb1a0a1dbc8fc4cb9801206ac06680cb018a02fc02f8677050a0a7c01781fb1932020c20a85c3088a341a64dc4c50af606ac02f808501661b943e5876f0fbe21f437087db0dae08140e580cb017e19dc65c86911936152c6b58281053e0a1c6968cae9973021406580bf0cee358c140829f050e34b46534c9b8cf219d44fd487d819a032c05f805f0cf219dc22d8485005e0fac1fb82851aca351459a91628fbf13142bd81ab00be021405986e50f961c7c37187dd0ef61ca437087db0dae08140e580cd017e19e433b87df09021214243887d07ee13543b88cb91936456a65cc0851a9a327c01d80969937017c627c5c323552cd62e191f890fb02fc06686790cee08140e581c3098a06ac02f808501661b8c3ee87290ef61f7c24283eb21421b943e5876f10fa345c6928d2108a245c243ec2050cee02fc33c80cd039613140d5805f010a02cc37187dd0e521dec3ef8481090e428437087db0f020e046d18d9d0b0e114426d47df810a13141c08d4b10da367c2a587578baa1d5a3b5c3811a3d15ee10281c30396002406580dd01be035467b8d1f1a36326c14f82a987023462102c205001206ac06580bf00be19dc66a8cdb19e602142bd91e105523374142802f10c233d4165876b082a037c06a91e319bd1dae06680c50c6a18fc2e18ce90a7e112a3b4c6750c1d105688c82368553081406680cb0cea19dc154820519b60b0c67991e10af6002466a80850356032c02f86790cea19dc20a8ceb0a96175462a869119c6313c66b80dd01661b8c3ee87290ef61d5e13a85ed08d110562bd800919aa02140d580cd017e017c33c8677214212042428ce9090e00b400d83eb07ee170c672803b089e10ec3b5876d0ede1f6c3ee87cb0ed21ad43728415002202cc28a810301ba32e466b8ce10de7062c09f457b819602fc33b81fb04060a1466e42a98c1e33d2102c6410c6a052437987df040a0e541a28367226244142bd80d5068a0e540a48009039a21f408383450592032c05f805f0cee0e043ab823503f607f414291611a620aa46504757835619e4391871f0f4a1f2c37d875702b20e942b785750f32079459a457b868a44c4083808505920e540a480090356017c0e6887d1a6a07f411a87230e3e1e943e586e90df61d5c05981590af60e9243ec87d1b0d441637987df040a0d14898805f01be21848828ddb010a0b248cc919f870235c28ccc1ab019a032c05f86790cee0a14140802f050e121488484bf1b91441602f82c9068a037c4309131010a00240d580cb017e441434884c52411441633b910522ba0a1c1405131859200240d580cb017e34442bb871b0e3e1f6c3e587310eae0e943488d130c2a33fc06f82ec9a6b032c1c091611a6a0f6c4c34d359ac20a6c69a4205840a369a878c5d51ac522a6165805f01be29da37cc289194e44c469b4205819605241028009189e33dc37c80cd019619d433b8d1d079e22a490c4d39850a3462454c5ef0be51f7e10281490012)) (q (ReplayFast.packedGroup 6 0x26e9098091003a486c0dc808500be19e433b8d05019e0ae424283f70136425c16891a11aca357c01d844f01be458204dd213012219e433b8d05019e121401782b919420b3c141809b01be0384441c76b0ee2360204dc287003a19dc33c92132142024424283f7243606e4042805f01661b843ed86cb11061a4405784d50ee2021402f80b30dc21f6c36b8677012219e424084870136456c64f85c32421220e02f8dc1110636d2650d213012219e433b8d05019e12141f58481090e0ae400e91a11ae644c490f80d519413416909801d243606e4042805f0cf248948a29097234234c4059922920d634146b252298cf6489e127861ea44b0244003867701a6037c06a80e119420a1401080d10992360414f8cb0a28b00741ca87df0cee19e490990a10122486c0dc808500be19ec05986e10fb61b5c8a2921f05020a14143802f090a120c26484872443187c14f9221244700d404c52219962327c65684510b860aa290fc691003a486c04281b9072a1f7c02f80b30dd21e943df91a11a8a48762e185fea28b024404286790cee35cc1408285050e00bc10384831a86121c8a28039013232da90cc52d02d5484e2a58dc6a42302cc37487a50f7e17fa906c05f221d482661c872aa3a712cc02f83f123a547ae02f91d388a210ea8e1c3cf1b2d33fe14391c28f77017c33b88d5050a356c10382c9001235023b5c0df01aa328a3b4c54b0372021402f8ca122c6359406a80350982113c8b0419d889e0aa20cdc4cd0c1d00760cd819d0ed21dac00e80c705c233fc6d4401d99e6001c33a801d1b520efc1dd8343078221bc69591371b2d007633b838119fe35c4010801d05091dae0cd808500be1dac3dd84d523a60ae416a82e105b62f246b1857b1af2035401a828b221a02526ccc02301a11eee3b580850cfa19e433b87bb012213442408485090e0fac1fb84af0126474c15c82e1179236648d551d38f7613448f85165851202b23ddc76b0a961da40ce80070cea472c6cf82e1077e0eec1a183c110de348c89b8d8e8ed7152c33c867707021dac010801d0046031c06482850f751da60ce819b00d21da467f8da905c247a46cb4cff810a001c33f8677070235c404788d505b60a048c282851ab637240fd82070592350401c8cff1b9e13348e94cff80be19d433b80e1096602cc371860f0fba134c35a91eb1b7d1da630980690ed61da48d582e1000e19d41dd91e90a9619f433c867719fe02442688481090a03441fb830b22ca12ba3b4c6130a9601a43b5867d0cf219dc67f809109a21204242848707d60fdc25780930ed20ae4170913117911da633b854b19fe13443b44cff9b3e0b8467f520589d2034267fd1e91b1d1dae2a583810ed6468416d918519fd474e068861701de0ada8c2c08f0cee0b6c142802f0cf213442424cff8cea19dc8c28db68ed70e042a5819b010a001c02f86790cee13043b58cff09aa03e426691ff1ad63284048848101aa00d40688487012e0ae48864cff8982152c04280070cfa19e433b8205012213442408485090e00bc1f583f7095e33fc075913101a20b6c6b6420580be19dc6b58dc3011e235416d80e104091dae260854b010a017c33c86770ed6135426691ff1ad6346465080910902037401a8487238e0afc8e951ff899a47f633a867722830b6c307476b8982152c04280070cfa19e433b876b012213442408485090e00bc1f583f7095e024c67f913119420b6c1425131810a36660708451228133fe33b82b9057e034414280ed1abd1dae02f86771a4635ac6e180dd011e235416d8205850a11446a98207059234f4004c0b3007244c2003c009000e037c06a80e1040a33fc64c8d0d0ee2185c6cc4205840a1dac0e291fb8702369a102c20523f3425c6b751e59bb614cc67a51e38c7e18d421385450cf219d46b18cdd1ae235cc2998691185d478665a87711b9d2f266d48da3194e152c5e44ca19ae232846b6854b0ee235aa8e9cd5f0c2e35b23b5c00701be03741028d1b0ed6457c68e476b800e037410290970ed634628e5ccf30a9633aa6d5d1cb058a0b1c8f88daaa397425c6b191f11a6146d63e586b8a33b34c48ce50ff8cf219dc87f51ab8cf219dc6ce8da92142152c6cf51a1a2c6152c6b8519d9ac60b1c6d55199890a34141fb8d9aa2e345741c08cdd1ae21a442998582a2c302cc898c6e10fb61b2c03b5119890e1202003c205049e001a882c05f006601da880c53319d5366610290970012344e0d291d31a2535362ea846a9a7319e433a86910a9627ea698c2c52449341637087db0d96017c441c03b089e01da3ddc4851ad51c9e8af8d96800f001c10282531ae9001e06680cb0cea19dc30780068553017c8da40078f760024102909722ce06ac02f80ab193634143938205212e02ac64d87bb001234c44418007055233da441c4bf1105001e0048205212e070c0038cdd07023352003c009040a425c8b380ab193606ac02f80b30e4e1b843ed87310d96070c698867f000e3584910824500720abc1738073194a05cc8f78cc4800f0024102909722ce06ac1c081a504e2001a698c009040a425c8b381ab00be35cc6ed910101661b843ed87311b320a241734727840a425c0558c9b0f76002402f8d3122ba017c00482050f7602ac84b8c9b1a621c9c2e68d38910719e433b84c5110534e68b381ab1a32) (q (ReplayFast.packedGroup 6 0xe046b3829f050232b4143809889c31234656829f090b0e046b340ff803a021402f86790cea12d422880ff01361f7c2428da91a9637640dc85c30166314437086e50fb61f2c3c0876f09c215bc64a448581fe026c3ef8451096a00740428199000e017c33c86410c6a19dc0db80b30dca1b9c3e587bd0ede1e8c64a852d0e0603dc4678091090a008c01680d1059e45c40b68167030a0d7a467c6e50f961dbc37187dd0ef6109c25a801d010a33348f58dd9119e170c2328d4d091a351414f8c9e999b19e433a83f1086a37246e5869118a11c0e04d86e50f961dbc37187dd0e061b843ed8781036e456c22884b5228a47ac2e18d5b199a345a8adc3811475451600e8085228932562138439087a0fac1f88d99119e372a07fc451096a0074042805f0cf219d407f8da91a9606e430a8dd90fbe170c0598c510dc21b943ed87cb0f021dbc270856f08792f26653829f1ac503fe22884b505ca021402f81b70c2a1f7c05986e10dc61f6c3ee86cb0e06456c2968bc901920074003805f0c8218d407f816d02ce0d7c0b7818100ea00e464a4bc9810a06dc02f80b30dce1ef43d180cf018600740cc867722e247943dd82850a6607ec5e48cdaa2b71b943e5876f0dc61f7438181b708a212d400e808500be10e48a2c00d033d03fe0db808501fe067a898c0b32312055288cc6750cee4456170860ea1fb066433a81ad236e347c6d9c357077d366633c86771a7702442424d31a1fa0342658ccb1053e35b204dc6750135328633a8677194134b602f800500ed341604786e50f961c7c37087db0e621b2c166800700be19dc6be8d05050e0a0c01581fb040e08d469d8343068a44e4674816f02c9341616682ea9793017c5e44a3b8dca1f2c38f86e10fb61b2c6b9808f11aa35741ca87df000e017c33b8a3b059e07f489c8285046a05bc010802b06860d140b28cf499430b7c30746e9868a002a154c2a91b6e359c25991ff1b710aa625d84b51ad647fc6e141dd857e0b246a3409b8cee0b54307401d8cf219dc00e809b03ba42846df82a90dd20e046d48727230606b488a47279bb61c9c16384c3010a017c1018bc98b861052374c0d501c24782154c01d0136376c33b867903ba42846df84c3012202146b888d51ab60b2c2e18bc90dd236a40db82a89793026c6b881dd01be48941678d8685532f2433b867921420aa46df4bc98cee19e48508dbf089e11446d9906b1b9d077604d81dd01be361c070861d1b9d0a7e167829e83bb026c6e481dd179236a2393cd5b0e4e02aa5e4c01d013617cc003867505a6470c1dd46e9810a001c02f86750cee023c46a82d92242356c14283bf07760a1c16581fb06860f0411a87230e361e943ed86e90e6202cc17381ad1b0e44f46954b35a12e467a0eec09b233e026c00e8ddb097e02140db805f059a02cc0ee8d870907023c166867723460a1c1418207052a35020eec08f0dc21f6c36b809b010a19dc167829f050232d40cec2871a59026e00e80072426026c0ce838103ba037406a80e117920b7468280aa83bb026c00e9213033a0e046ec82c70122486c0dc808500be19e433b80b30dc21b943ed87cb0dae1e043b781dd015635e48d584831b462cd45e448838516220a0eec01d2436026c909819d070207746ec44838122017c24141dd800e0b44437808503720b1c0ee8da322be36420eec2d100be02cc37087db0e1219dc33c90a1000e077402f80b30dc21f6c3c086e50f961dbc04884838cf219dc22884e109ba15a4243843907d6120a59ac28b0992220e88c9222833b026c909801d033a328459a80df01aa03845e482d311052cd600e92130136067465080910cf219dc067848507ee0fac15c921b0372021402f80b30dca1f2c3b791f5003a376402f91ab1a962cd46cd4ca184da0e5417b82e2833b484c0038ca1033a037406f80d501c22f244418d0590de44f4692419d8136007465086770cf2484c850819d1a0a486c04281b91bb20b1c02f80b30dca1f2c38f8c4f0be6352a682c5f31b39067600e921b010a06e404d8ca11bb20b1c02f80b30dca1f2c38f876f0dc21f6c3c086770cf2484c850800710de34c40ce808503720b1c02f80b31b3234120cec6770cf242840038675033a36741dd83cf1b1934c66988db89b331b843ed8709000e36640eecd9d03ba44f42c38d209a0b001c33a8d4b1a0a0eea6ccc6e90f4a1efc163921c90df024433c867710dd34c6163800700be19d46aa8da30406170c1df83430475077633a8d9d077644f41e081dd1a4132861c0809a90df132407d84db9b3212120cec05f08a2024433c86770aea15b421c84db07d6121c241409b803a001c33a809b033a425c6b182dd077e0eec055834306ae0f0489e876999ba3464083886e833b007404d8dd92426024490d81b9010a19e433b87691942033c15c82d9059e12148d58d4b1af20fdc2e180df033a366a650c769003a376490980070cea489465087df05820b2c1dd8d471a0b0f3c6a44ca18cf219dc0488285005e120c243848509920a0414390a1243606e4042805f0cf602cc37087db0dae48823b4c09b0cee19e490990a1003a486c0dc808500be35cc6a28d6305961da491291bb19411da600e8d731a8a0b2c8d09213012219e433b80cf0902121424383eb07ee44c43b44ca18dee001c33a83bf068645d466e91e91ac1) (ReplayFast.packedGroup 6 0x12d425c84b3194243fa21ec0ff05a2001c245843d01fe0b4484b806b003a0214003805f0cf219d4381886f227a0eec1df83c106860d5c3dd91f11bb21da416380b30dca1f2c37b88b101f620a406847bb810a017c3dd8a3b058e02cc37287cb0dee22c42658c9e9163017c6928cb919d921be381843d01fe0b4484b806b003a001c64a91f110de2cd41c08ccc90df368c6ec80fb10de22c40684ccd8cf219d46b98d631ada1a4407d88b301a132563dd83811b46132c6ce4a3b8e4e37442658dc08f7735b42658d668e4f13342698db88e0710f407f82d1212e0074003867514760efc8af834306ae1c0c6ec87bb0e4e109c31a863f0a8a32523ddca3b01fe001c33a82d1077e0d5c21e9097003a021402f8ced19ba21bc1638ceb0166309c3dd86e2992b021433c86750cee041c2998c2b185e17dc35d4a3b887a03fc1689097003a0214003805f192a47c48ce80b30dc61f743bd8ccd19f2021402f80ff212e0b4464a91f1233a28ea64acc951a4132b62668dce992b10f407f82d1212e0074042800700be32548ce80b30dc61f743bd8cad199b358c6d18dd910de309c6cf4cad810a017c51dc0b3070210f407f82d1212e007400386790cea19dc51d8d6d0d2221bc62a85cb1ad532562668da3070235b221ec0ff05a2001c21e848b836e43f489e8910887b122c07f80070cea0b441df83570686457c89e843d212e32546508dd8891703fc2458b351b5122c60ce8d9e8917021402f843d01fe0b446668dab01661b8c3ee877b212e007433c8677116232b42454ccd999a34866d48cf9966a03fa666c43d01fe425c00e808500be19e433b88b1233a02cc37187dd0ef632b46b18dd9184e367c0489198995b10f407f82d1212e01ac00e8199000e19e433a8cad01ee0344459869122b932b637387bd0f4603fc84b801d22b61a442bf83810b0e3462458c0ff05a247c421ec0ff05a2425c003867511620e5489e83bf22be43f41a18357087a310c64a8dd8993f33a465c8d20992b021402f8d61058e02cc37287cb0dee338467c81751a39310e2698d8c887b22c407f80070cea0b441df8357072a44f487e915f212e310c6ec843d0e4d309e1f88d4c82b310e400683f102b233aa393c7271ae110f62288427003a021402f86350c7e309c2a282c701661b943e5876f231619e433a86770879310e45880ff22be365c31f88b101fe001c33a82d1077e0d5c31a84270a8a135489e867b0cfa16741ca90fd212e0074042805f0cf219dc6138c95016609cc62a8c430ade30aa64ac4d1116203fc003867505a20efc1ab8395227a43f402f86e50f961bdc64a8d2319d605d4083853302a9325637287cb0ede1b8c3ee877b0dc21f6c3658451116203fc003867505a20efc1ab83bb017a030c00e808500be0fc421c84650a66121c2469105192e0c040524c278c7e18d4213854509aa19ec33e859d0cf2346466e85870a66309a245cd631b3a37648508d9f0baa122c234443d985610f42f88c2e890b12146ce4911836e06e46d448b1916203fc84b8d610702362a458c24b01fd1c0e30b8d9081ff03fc169800712210f3e003867505a60eec1e7913d1a391386161910e833b19e433b808f21e222aa07fc0ff033a18746d1419d803a001c0ce84b10cf219dc270921b1bb6130c25f8d35193d1386258809a833b03fc00e80070cf219d40ce809b09c2356c6aa8d5d0d2203ec45888b301a20e048ab44e1836e021402f80ff033a026c3ef80b30dce1ef43d18703195a0e040368007192a373c6b880fb09c1325603681b7003a229e2c1852d08911c0e00e80070cf219d464f915b0b86229c62883810d2232546b8419d836e03fc042805f0cee030c06786150fbe02cc37087db0dae333438184cb070235b4658819d050133366ac81b7010a017c05986e50f961c7c06780c3003a19e433a8677195a170c628838107461a446b891ad047532b60db808500be456c05947bb8fba1dea270c08f059e0342240c091090103fe00e808500be19e433b80ff09c232dc6568da91b3a06e403690a11b3e026c3ef8dd901661b8c3ee877b234a1eea65bc6790cee12dc259887c995b138407f801d000e026c64f838100da001c64a8d6e993f19e433a8dbf1b821a4445883811ace325616788cf8cee023c140875786060342270c0ff003a021402f86790cee030c06784b109c236a46ce81b92142134c6cf87df1bb202cc37086e30fb61f7436b87290ef61eec002800f119e1d5c6b148cf8cee0a7c1408ca7050e123404c47bb9a9a11946b1848d053e329a270c4b101fe0074042805f0cf219dc0db84e10fbe02cc37186e70fba1ef43bd87a30e0642843dd915b119e0e0426a867d0cf219d464a86910afe13642328bf122c60a7c2554c959b9235c4232829f091a32d2467c0ff00be007427084b1010a06dc3ef80b322b61c0c37387bd0f4603241f588cf0a5a111a467c1b70962160c6ea47bb8cee19e485086e30fba1dec00e8675119e32543dd869117951eee0db84b1019e030c00e80850f75325637187dd0ef612c405e80c3003a021487f8465090e12242468db5196e014c05147bb8f7637246a68d708b071a442c148cf8dc21f6c3658d2c8e07033c06186770702253c6b344e1836e12c406780c3010a19dc26884d31b6e354416480b30dc21b8c3ed87dd0dae1dec2708465000a))))) (q (q (q (ReplayFast.packedGroup 6 0x742f9801d00f2001400386750cee0b841df80af057606740cd8343010a35541ab8ca119da1c9c6568107036a2a620cec079015e0aec0038675003a0b841df834307760f040acc05f0d6502be00e82e100f2001430980070cea0efc1a183bb0782017c33b8d6d011e235489082851aaa0a1c0fd82bd22a5007603c800501fe0074042805f0cf219dc48880af212e326c05986e30fba1ca43bd8159040a0b441c08da31bb236748508d9f033a17546a68469001e121c13a82870516329c07780a685a308140ac80051222021402f807901fe02bc84b8c9b01661b8c3ee877b0dc21f6c36b801d0cf219dc1688da31bb2309c6cf80910ee213244418ca685a30e04102c159000a2444042805f00f203fc0579097193602cc37387bd0f46358c6b08205192a359c168806b08910b466b9801d0a5a160c8cf4205815e425c6b181591ae62444042805f00f203fc64d80b30dce1ef43d1806b003a0664003867f0cf6081444e879907ca45c48cf81852432160a102d09706a6478a0acc005015e19d433b82df02b20e040cd8da282b30b7c84b86750cee066c6b640af800a244400e808500be19e433b82050fbe02cc37187dd0ef60b4405783811b4636746ec90a11b3e35341f790711b3502be6d382d1000a2444042805f040a1f7c05986e70f7a1e8c00e80af1aba35446aa806d0996229c6ad40af85a22444042805f040a1f7c059807901fe19dc05782ef011e056406380cf1bb234148d18287088a00bc14142ef85a2081403c800501fe0074003867f0cf219d433d82e31ae6359c64a806d233e1a4445980d101f20f944548d1882b3023c03c867702b10b46488808500be08143ef80b30dca1f2c38f82d10702352c6278dd885a308143ef891100f2021402f867705a2352c6b18dd9011e170c20a81fb05060a1c8d142d19ab200741028911010a017c3ef80b30dca1f2c38f86e10fb61cc403c867705a2023c8d182ed050e2274141834303f608d2168c4270cf219d46b9911d0b860e8c6284159850a05641404205840a184c00283811b4508163098079000a19dc6aa8d6d1b460b2404782db050a0a040db815983f60a1c0ac407981fe01e42f98079000a03fc6c086750cee133488a4079800a03fc6c0808500be35e40db82d11b120b3405986e70f7a1e8c03c8d7d099601b46bc8d89036e00744538d8680f303fc168801d00f2425c10242d181fe00146c091ff040b0b446af4005800a12d465b400589aa03fc33d80050c3d0566042805f01661b943e5871f003a442411a83431139001600280070cea056417083bf040a32841a78c42840b03fc1029119000e19d417083bf0686021402f84d31aa236fc15e81b922b202cc6de8d66840b35f4269911882b300140ac90971942134c2424159922200140ac82ef010a017c33a8677040a352c8fe82bd1ac6183c06080bb23460a1c14586f8840b0e040028159057e0bbc8fe8d67040a01b4229844507ea3592177c01d010a017c33b80c3019e134c4888d511b3a0b2405986e10dca1f6c3e587310e3e468c1768287113a0a041a1910f1acd056607f8d7d09a647f4866400589aa03fc33d80050c3d01e633c86751af2351c6c48d8700131a442e18c50800b002433a8677222a002465089110012114407f8085000e017c33a867702b245bc05986e10dca1f6c3e586cb0ede1c7c1c08d4b221e01dc03c8343000a05bc3078439018e14b40a7816b19c50b4607f90ae82b303fc0ac82d103ba0af46a542d182b2002422886750cee4504102c08500be02cc37287cb0e3e1b843ed87310d9635146b18077000608d41cb82ec82b303fc6bc8d5f230a0812004c4d501fe19ec30f8009019e001c33a8159122236cc8c1415989a2002484b80cf08a2109c07f801d000e017c33c86350cea19dc31f82d107760efc1e08343069e0d5c2a282ef02b20aec21e82731855056622880ff010a017c05986e50f961dbc37b8159087a365c2359100887b361c2998cde85df109c6b88d6b19ba0fc48ba85330dfa1dcc21c42d1a3f647e4004c4d501fe19ec30f80cf01fe001c02f8675001202c40dc89111ab6361c1dd83bf07820d0c16886b31ae10b4606780c30cee0a1414081fb050e454a004c0cf01fe0214003805f0cea00241df834305a2356c6c382bd016636f421e42d181fe0b4413682ef23360b0c6a342ef85a2001c33a80cf00120efc1a183bb0782134422880ff010a017c05986e50f961dbc38f82ef08d648346a9446b810a017c05986e30fba1dec00e83f108d609c48eb42ef819e017c6bf83f1087235d429991e919bd0b4606780070cea00241dd83c10186114407f808500be19dc16882850502081c143843d09160af4697803900ee1b3c3e5873505dd122e07f8d84887b19dc06780c3000e19d41dd83c105a20a04143805f01661b943e5871f2212001c33a80cf077e0d0c061910b1a8d0b4602f8d5f1a8a0af453b400989a2033c061845101fe021402f867705a235bc1428207040a352c6bc8d37057a0022102c4d501fe0074042805f03ba081405983f10dc61f743bd846b0bca1192168c4d1017a030c22880ff010a017c8b780b30dc21f6c3c084dd0702121c6cf8d79091a12248d18ca719fe366a07fc01d000e19e433a867701fe01ac168843d0962122c8f8921b1bb2373c07d80d1116617d4455448b8962) (ReplayFast.packedGroup 6 0x1a4405986e70f7a1d643d183a50b060d0c296834f030a05aa11bc00504d2324a0cec08f000a19dc63f80f1031a09740ce8019008e2cdc141419d800a31fc040c0670101030e1c08d5e815f371c04d801d055202bc33d867f01360f9400e8679046e0d4c1e1819d1aba252c6ad854b10f2030a1a9c3531a55067633d867f07ca06740718063097e19ec33f83e5018612fc03181b7010a120a0cec0e300c607740db80851bb6486c2a580b304c6067437283430f961c7c12e823503fa350a11bc0050cf219d46498c7720ea32441e18691171502be33d867f07ca001463f8d471a3602bc6c480630186361a0e9c063046d061e047867f0cee452414040c383ba06dc04286790c8218d433a854b0d22098c0cd8b8b06ce061c49f81d503a615fc059887f0f45007600280c3003a082e64482691b1d030e33b848505b619d48ec401d8cfe026c33b8485011e0b6c1408285040e0adc06180eb004207740db8085003a034426684d3235e10f4105826908d6098a105c2db0cee023c14082870416468a21ec005087a31fa061c48505b619dc0478281050e026c0ee81b7010a030c6a98d7f1a46018c1e180e3003a4422061c09b0cee121416d867523b219fc33b808f05b60a041428207056e0084143801d0cf619fc1f281dd036e02142e585d101d2034426684d3235e02140db81dd01861b843ed873106a634ac07192148ba3001463d8c772302018c1e191088b97001433e86790cea19ec63f8d1b1b0e03a42a580d1099a16746c08587170a0e74623457b819647622bbc0e7096e02ca242c3811add11a637380b2855319ec33f809b07ca0aa221ecd8706a7152c134826285530e0433c8d5f1a3235c41e1854b134d098e33f86410c6a19ec1af83e103350396143917c8187030c6c08d251b9e038c8ed40c3896602cc07380e51a35026e33b809b017e032c0618861129e344a061c0c30552001464482631b1d0d3e00286790cea31ec6398c9320ea32441a28352855318541338005192634e464840c3800a122a04dd217000a122c04280c3013619dc04782cf050a00841408287053e0a6c0db82a9087a099c002834f191110f607d84cb01a10d3e0028c93097e31ec031834e8553030c1338009800a19e433a8c7b1926321c83a80091921030e04d8677011e0b3c142829f000a19f432086350c7e185c25582a909a6030c6888d071a06342c63a8cfb1a1a326421e848d06ce33542a283450a662c62061c09b0552134c33e829f0c2e12ac33b808f059e0a1413680050cf218d431f80c31906367c6d18bc91b52367421e848d0a96338c2a284658a662f8a154c677011e0b3c1428021119d030e04280c30c2e19dc04d808f059e0a041438285053e0a6c13691af0552119421e84691aa633ac6db8dc3195e37241648345020e14cc06d86ba88d318d43208367235e021414f86170cee023c167828503f60a04143829b08d2041c242854b05f6066a242cdcf1b7e350465a83f1007e123406d8099002246d436d44698cfa12ac33c8675239633b464b848d17e20e8c58d4465800a0d3c644443d8056008432086350c7e098c1af853b02d90d3e0028c7b191631e463682c9007e123406d80ffa21a026204dc09b0187244407f8d02813700140618d1301360e04245409b8186344c320863501360d9c6b18d6b1a8a33746b98345069e109c33c86751ae246841a9c69116750d3e6b986771ace0d4c2e58b4c8187030c21e8d0a8187026c061861705aa190431a8367000a19f433c867718fa358c6b58d4519ba019c0798345069e134c068808b10e2219c255845d10c90d3e66e86790c6a18fc6b385451ae214cc2a58b2a8137121404d8d130187099c234409b81360d3c00286350c7e134c061846518e9030e269834f000a18d431f8577018611946484577800a18d431f8c8908cb14ec23240c389620d3c07b848522ce152c06187dd0f3e11a40c184650a5a15f42c2830703ed11960c180690c8218d40b5826306bd030e2a584d30962030c07b86170cfa19ec3bd846903060e046d18d9d07e21194243848d194e011c05282fb0b2e07da234c0050702320a1a7c617069e15dc6868cf701ca11a404d45778136185c242834f08d20e046d180e51a3d12160028c7d04c635821a7c34f058a0b0c6a5434f869e358a234d167000a35bc1838469090a31d41318d00890b0014242848b84ce320a242c343000a066c83a82631b1e11ae2a58d9688d312c426991af01661b943e5871f01860b54234857719f511a625884d3235e02cc37287cb0e3e190431a846906be443c6a58d531ab6152c0cd4469870200141318c82888b1ef437843cf879e33d221eccfd0ba20692003d16f1936357a002c0072226001468743cf8baa33721a9cd730b8635121a7c2c91a890bbe8a186ca81ff06ec0df8cf3108a3442002c007000a034c06e80df01c203fc177876b1a36360404585f305c2133489b8d3085df03fc00280dd079d03fe00280df01fe3612168c2f701a103fe00280df01aa038430e8d811b460e046584079830a07ba002c0ff00f217cc03c80050962446203cc00500f215ec6d44079870201e2102c1ef0b35066e44e879880f3001403c921b1bb6130c25f819a833b0f0c3cc419b8cf219dc43e40af909a362203cc005003a01e48b184bd1ae101e62608d70803b12c48fe400581fe)) (q (ReplayFast.packedGroup 6 0x47aa3b3c08324451d9616191cc8eb70154840407780be01da039c05f00e501d602f8074846b018c11a40998106026213ac08704e9067e042819e8877019421d409581060252233c08908cd10e60328438887f019421f423b80c608ea0aac06102a9055e030815682a701840a940978106025a0cdc67503351d663e987948ea71f4c3ba47478fa61d1a35cc7cb0d711c5e3e587168ddf1f2c37747438fb63392358c7db0d611ca63ed87b88e4f1f6c3bc47238ece1d9238fc7670ea51c6e3b387428e331ebc3d647158f5e1e72387c7af0f2d1c1e3d7878e8e071f043db47018f821dda35fc7e30d7d131e3f184c68df31d6c3d346f78eb61e12378c7a50f7d1b9e3d287188dcb1ef43d146e38f7a1c3a35ac7dd0d691b863ee87148c531f2431446cf8f8e18a235fc7c30c51131e3bf84c680231afc00846bd8d7a004235cc6b900211ad635a80108d631ac4008436781ba017c1b346bb80be06b406f8177006e0d9a270c06309c11ace083806122a91a8e0e291ce8d43023c85b469f80aa428a34ec06d20d111f6048847c8153022c05440a58116029219ec64d06790cfe326833e88ff024423f45dd8cee1772120c06b04810a16047828484fb023c13e427f811e09fa140c08f05011a6e04790668507023c141462d8cea1a8a30bc6750d4117d633a869c8bc319d434d45df8cea1a7a292c64b0a49154e33c85528bb719dc2f045558cf215522abc6790aad154633c855082cb01a40b2416b80d205aa0b6c06902d9028e04580a28143022c05040a78116029a0b4c06902d1059e03481668a57192c29545278c96149a291c64b0a4514a632585288ba319dc2ef45cb8cee176a19dc64d06750d0632683408673193419c41a3811a068a0d3c08d034d156633c8558888f01b4223444980da112214fc08f053d160e0c0913288870ff4221457f80d641522bbc0051921122e0028c8e890b00146444483800a321a235c0051909118e0028c7e88bb001463e444b800a31e221ec00518ed0f9e0028c7287c7001463643df800a320a1e7c2e123d90e9603481c3030a05921b3ccbf00e50d3e0e1806902fa44ba18ac5ad00610aa636787cb0e6a0bb2151c0df181d098e075808b014207bc131838f055d098e075808b014602840f881ef055a1abc832425187220aba11bc28b051239920eec0d900c607f4149909b046906ae2bb84b70b0e1b843ed878109bd0696036844a833b0e047ef419b8c021a94350418795161c1a061c6830d160f82059c3e70d0a0f7a057c56f14c9026e3ed8700800f030c0038d8e8013443c1389098800f001c9038008800f030c6c58009033a030c14d80890332190431a884506c2069433d867f07c2066c23080af212e091c003809b000e35d468e81bb00c2038c1e191792211026e044884519ae337c1a783c3013502be00481990c8218d442280c306c2069433d819d0cfe0f840cd84610112023433b823704c607740579113019606ac0c38d7504a234748a380e30786442405986e504e21f2c66286f7049509469008008830f211466b8cdf01c6480a061c009240e00240ce80c3000a32241288d5304ba34f40fe8d9f03ba21146758061068a08d438d87db0e6235fc0cc81a51a46038c1e182e704e20a1c18a8d6a818709a415440af8cf619fc1f28845046e190431a8367055202240cc81a503ba066c230846308ba0d3c88980cb017202bc68b8d15068a21b489487230f4a1afc65e8101054502be0dd81dd108a08dc0619201074a038c1e180ae8187030c0c383cf0786329488443cf994634cc6af828f007e03fa1d2c2371a8e332469991c503fa44b4125434f908a335c66f8cd90362038c1e19109050e0a2418a8cdc8553001433f867b190631fc90382bf07ca0aa204dd0970cee019443d8ce901360f3a154c089108a001463f918118e631dc03081bb07864804638810102e2324425e80b30dc21b943ed87cb0e121bdc0ef815302aa0d0c2b4819a849704040b88152833b00140ce824b049a3202151c04300210676004920703390a7e33b8af884c7098c670429b800a32020cec0050916002442286410c6a0d9c133819c84c70d146a4423780c2018c66d419d8332069442280050cf219d463d8c8918ee31cc03182c9011206c41a28615192612fc2ea8c7d062a0a6c14f828718f231b406b803f01fe117459d8691192100260028009033a31d41288d00833b0024002819d070247e4004420b838603420cecc8304a2362a072c15b023d030e07180d7194502be07291088137134c650400980123404002826918e90076026906c801300240028c8304d2362a004c00504160024057801d0136001411b80c3090a067464882691b2d067625f81dd036e190431a854b0d22098c0cd836703860614134808507c619e433a88af030e32a405d80b303ee1b9c2c287bd0f4615fa061cd870186152c0ce8262846f001432086351926376c2a5819b210e0d9a004c09b000a19fc33d83e1001209a464440098cf6026c33f83e1015e00740028485001209a463d4009846e0f0403182a904d20014004907519221a441b7834f030a070c33a8679127e01b404780050cfe19f431686410cee18fc0b2802b021e0a0c63885250546304c19f812515c90aa625f819d03ba06dc0428187018e032c13482a886a70a4c06c91088553001483a8c911952) (q (ReplayFast.packedGroup 6 0x98c11b87cb1cde0e0c0bb81751daa160c7884383806a038c3ca807286a30c3c1c2423781c608dc7378e1504ba0d4401f8f9086a30af412e8f9105261e3a11bc2371c750cd62b28524846f080c071825d046d098e7e4807904c63cec72e820310f5098e0698fde80f301e47fc41ab899613b204dc6190d1901e6134848506ca06ac7d98d691e76385415e808501be01e476a85831e2206d4083809b1ec2098c12f8f9084c705d403181fd227200e43ba86cb0d9a1ad4258917722a20fac0aa81d30a5a10d40d28fda81370714131407981be3cec04282bd00c60e54081803700f23d840d6817705461b2c36686d101361d0c37686e3033e04a409581db061e0e14279856b0ea21c542a64079866a3f740778f3b01be021415e80630116071403c8f11036a05cc15186cb0e860d447f184c51fc10d4625882e101a201b47ed84c11fc10cd606f8f3b010a0af403183351ec206b40bb82a30d961cb43a1433581be3cec04282bd00c61cb403c8f11036a05cc3ce407987a203ac0e28078855b03bc25180a2835706ac07782ac851b0a3438841d987a61a320d5c2ad01d63f24134836506a206ac6fe81d91d52160c77f8175086e097c79b41d984060aec0bb82a30d96461c35e41ab855a03ac1a88fc906ca07640d5816f086e097c7d441ab8706160c0d581751e5106ae1c184370e221eb4143804f035a018c15d80870152121c0d583351f551eb63888287086e3e9c19ac3350fb513d6017841e8707229c12f838286a3034c79942ad855a3f24101826909ea038c1a88dfd10ce3aa402787ac86a30ab427a816f1f9207641a8804f00a20e0a27ac16f1f9209a40698dfd1e6610dc0c58f3709ea014443042ad9f9209a4242836510ca220c6848dfd10ce3aa42c18eff02ea1dac21b8343055a3cda433c203057605dc15184370d963cdc8c3805110cd220e4328fc906ca07644418017009e01448e8838302ee05d4750435184060d42453c1771de1220e430888290cb0d940698f33038a46a2426c74322751cb625b8fe08e23038c426470981c621120ecc0d31f920d940ec80bb017203a40778e3901c606b410180630576021c388826f22361ce411a834322da0ed20ecc3651f92034c0ec8203009e0d4607187ac83b30d440b7870901d20762384c35102de038c10180630576021c3848deb0206219470780510e5a219a43cc1552326067a396c1ad0e5a47048b586e321e6067c0ed856b1c791c260b782030576011c384886790c209d2384c0e3035a018c15d80870e5a47048b586e321e63bc408181db033e15ac824435190f203a471d41d9817202ec07181ad06a20ed41e0870903b11c4625b8e3c86a30d0c1a888671bed1c2605c80bb05761c44384873922da229a35ec28d04e9111609584450d7921e6071887910ca097c70748a9831607ba453c20322a208d444ec34307691f1e14580350f8d220e06f884c89eb080c15d82750e5630e427a40d39f92034c3e5c0df051a21323d6c2bb01420a1c3d642ad866a01443ed80a3028e0ab42b287cb0d191f2661c80768b57134c83744f585463bc221bc0df05760a243e443838406018c15d8087086e0a247608103054600dc36586cd22a21ac43768235237a16ac094812b0cc20e0c18984f510fb1afc39d443781be080c15d87c904ea3b043958c390545034e7e480d3086d21ee14580d9108910de21b80d91bc209a473f4437840621ec43e8de081a7034c0b784370efe381a21bc0d306ca10dc70f80eb038a05bc8d446a3876e0ed433282e10bc110de075816f10f1034e1b2843701b2034c73186a31bc121fe1f6843a8d4703643518e7e81a710dc0698f8090f3011c0404861850e0282069ce3b01a6063480e40d3808e034c04044379f92080c430843710fa398a36fc10f02c910de10180630576021c43d8de105161d9413a872b0e5e46346d786df046a0d0c43c834f1bee06d4083815504de14b421b84b11c6a06941f583f50022010471848799bc221e46f5487b90f609741018e7f10fb0a2c422487b840608de11b884490f300f404a48619f92218470388651eb209747b7486584060aec14487ac90c33f24430886490e30144075886f855a0282432c0eb109a0a1c1448e0f00a20282430c86510c121b60158119067608aa433c4e122561aca432c28723cd21867e4884d8406211615d87ac8e1f1c3c31446dd820e06b436d86dd231a1b8c0a981d906861f8e1e083b48fbf30e403947dd835a00dc1b340a581de128405247db809e04f4015822a8fa746c436947cb87a60df23e4c1ff00721f1e13a920900e51f0e07c81f08f5f0aec3d747c18ac607d21fcc3fb07f219223dfc1b90e851ef603991270d65098e0c582628f771a9c3dcc6650bc11ede15d82890f5f07fc3d6d1d504e91e9e38b872a8f4b1c642c44779857a036401f82930ef11e8e07c84ec8f3b441c15147858f0a059a3ccc0d90f1d1e5e279840d0a2d1e56366911f052e02523c7c6d901290d961b28fde84c7013c13147858cd20d7a1b2d03307023d421aec35d0c760d923c0c287090e02923bfc04701d202020d5c0e70355002603180088ef706e489a47798106465a1a9c08306a503fe04180fe882b018c20a477781ae471a0acc2bd02b11b0603286c08eeb06bc8b9477187fa42223b7c2bf2429092e0d7824a8ed706bc6614769896a) (ReplayFast.packedGroup 6 0x8c00984209b23099430f48438cca35e22bbc0670aed0bbe4218672851b025c146812a801f362470e4003801e000c1774d8f8abe31e26c6cde9089a379a6c5c14d029644fa6c4c45108a640226c3c451202d361603680671c8211448224d8180da01a42288f2702ea3dfa6bfc06d00ce390c2e18e369afb01ac03480671c263c3c0ba8f5e9af301b40348d758a0215026b9c0671c8135c60b88df09adf35bc0ba81771d3535be75881731e091fa606280b703e11e963d287e88e1f197c38790dc9adb0af420a46c18d82074a6b5c1b5036e432a6b4c6430c8e084a6b3c1fd0f930b2c0e947838f921e0a6b2c01b004600a401790590a4d358e269908e8f1f1a943c74d6185ba36ca3bec6670be91bc616080d9237117f623385fd0de21df26afc061037a09ba6aec0eb0141356e20286489ab305f40b3423b858608ea43cc1b5020e05c443c4d5583aa2e2e5c586729aa713442eb840508fd35464be88e9024a276a6a6c06900ce07ac0c84d4b8a02352633486488f231abc84946238cd214fa310c6210c461e4268ac66707563452453c5030aa6229c64b4d47838a32f26a2c4750959350e334853a9a830c6c099833e9a7b201c045808f05f634e611282b09a6f08941a04807900e34d642585eb119534ce1c683389a5f0a4c7364d218ac63482686c1eb07d1231e048808b00520054697488f8c521c1c28b486b8bda223a403c8070122023c68686570ce21f3482f85e70bd6231c68785d1119a21ac2f786949a63156c68d48438f9e1cf40d448419086210268bcd1710ea201a697c4210959210e2f488429a5b0e3c68c4d2b87460ee2435c86b07462332692c7cf1a471cf41894d218122022c27384aa911f17ac4474d1f89e61462685c091011a1574685481f8ff62034092881e9a3b198c8614d1b812202342aa47918a320c9c38d87909a33022c04782b29a17140c2ab48858116023c15a480f901e20fa408c391102121d61c78d0a90c7221443a839d10c522161cb83a31109345e2f588309a17022c0478d0a9a1f024404786bc9a170bec1594811844a0ad2407cd0b101e195c188814910220e5c6874d158d52177a363c6c70691342e40780bf004a05940a4837b1a260e546854d138622344632b8d0f869219c4363c6c70fb131e63268c789a1b17ac4354d0b811e02347a28fd707024012651c38f1945342634583e89a0f180430f4d058cca177a681d12702a534060af8cff8a0214fa67ec20f0422192267dc087057609ba67cc06303fa1ac267bc107196d33d62af842499e7022425e874299db03640718ddc843b07f410e4ceb826a0d02674c1c501a133968078453203d338e269844899c3081c13e4cdf838a0b4c1ea83b499bb012c04047e18fc21f3266dc6a70b2d33560348cd499b32e2c82d4cd79dae175477c4cd580da150a666c2bd05823b3a36cc0db007e1b62664c2d3076933163ef86da998734a404a4cbf9f6e3f3c06f84bf196d32f604782d901a132e606f8072996f01848984cb580b200c21f7c6a70bc10fb61f783ed1fe91b6624682930db20262658c1af231e055a657c1c905b20ed239fc73f0ec132b61d190ec9953417c3494ca78b16329638c87e899470bec1f44ca1844a0ce264fc13906ee0cea64ec5610d19326e2b08522884b14242a941478222068a0a0c147002e050220dc41b0036109264cc56d0b15325e2ae85030a493256281852898e319dc6384c938c26172a648c3770681323e0af8c8b8cd21512644c66906c1321e18380b2990b14042934c838ade162a640c6af0b2d31fe18683a1069131f62b08c7b8a02149263cc38d0d1931de18b833c98eb0e3419d4c738cd2057c1b04c718d561a32636c55f18a311d42a847a98f521622627c66902be14fa623c6ad2245310e16c83ba98571ab43464c278a0615423abc2f30ead303e0e7859a97e318240684bc98ce22e2e49e83c6970b139c2cb4b4d8c02178259dc30f07152cde103827e966b0bec1f04b2b8f362c6e174867086ff0b641bf4b19811212fc3a14af9811603ac0684a998d16129a545c55f0aad1b3e38186ce94ef014c0514a3b890234ec1fb81f8929f28ec0da894e947728ec77d81bd1e9128ee0dd81b7037e3c0a4a7c1b9036e3c723b6d11f0ed910ee07080d501be39da177c43b05de01da4a5cff71223113c7f948d591aa381c06a8e6291ab037406b8de0919f156c2b19063002e028a023c047014522ce00f9062916314242a848af838e045c0d1459f8b3e1a0c2cc4383812a0e0c0ed4367878606c41b348ab83760d140a947c781be0b0c10187c6914f0444441c1c10345010606d80410922026208ec1a3222204742a8487ba3621bea03cc87b00f10c562d7831490f7099480e48678b621922432c0cb03dd1f6e33385e08f9710041ff86488f5b012404047a78ac6129a3cec4cb211d1e56353878f8c0e1782396c31706711c56076917a8e2301a40e580d08e171994377c6a70bbd1af630085d0841701a410544b181aa00d40394485819e13b221cc6a90be910de2b2868c886b07fc13a87a7043d0fae09f814702260ce21e9c3ed0871034e30180d080f301e40698fe6879f072c03483ce8707447c38540d380f2034c7ea436587f21082146c6ef0db5034e03c80d31e85098e64e81da846f412c262904881a73f2414680d280f33fe403c83651f92)))) (q (q (ReplayFast.packedGroup 6 0x3a8a374c10b0016230c6bc8005114203fc22786e9197e335406280b711923b7c000816f02ea34040f78eb89193113c65f80050ba91ba665f806b0baa3b32005c10b118635e445080ff000a01b4035800b1d92353c2ea400b8216230c6bc88a101fe001403680690016339c2ea8e9e8017042c4618d79114203fc002806d00163b6c6bd85d59ae6026a005c10b118635e445080ff000a01b400581751dde36ec7bf8d7320ed002e15e8d7901be042c0de88c3114203fc00586e9068600140368eef1b7640c46b9868d04ff031c06286af0d4e0ef207fc005018e0314036806b00d203fc7778ff71b763c9c7e280df057a026c0de88c91efe05d43b586e90686335c81840ff8c26032405b84ed000a007c009844f197e026c13f88c9066617546bf8d7d01fd35fe2608cd500d601a47878fcf1ebe14cc12f82c10fde1dd47c540ff81be113c2438cd500d201740008f091e4606cc12f84a11e1a396401c80fe8003130402e81bd0a661fbc00045d5889e3d9c12f85d48003037c15e8743196e1b2c00080729afb05bc09e48a18216184c66a806d00d601a480a8f191f76409c29985c3114135e60858cd500da01a40338e371bf614cc033806b1c26184c6bf88a09ae71a14464859a9a031abc34683d90b3533160368cc50fd31fa47774cc580ce37ba461c2650c3a1cce0368733202a22e6228901e90fb335403480671c1638fc6fd85870a66226a085cef7021635cc43e8451089e230c45c861d04ca407a658c265201d230e461903e917335cc43e84511dee042c3558cb11172407c46485a091733bdc0858d7310fa32c422780c7018a01ac0348cc511723de48078f231f82244406e8175035e1dac15e86e9068640b466bc3cb076933361018414998b232481248b9917236da658c44f197e1aac6584cbf908e36c2658c0050d1932a63348d009873037c036806b1f1239a401c8293198a1d9a46bc26d20ad1ef601a87bc91ab40941328ffc91a306ec37447e18fc24352464c18b003e004c199813c9187008c00985211177158c20e473380ce388a218c2eb0dc21cca07fc2bd03fa0a4c07f809908621b6c6d781d29173139c08548b78cae22568ee90c8908f008c009864b0841210e8b2845c8b8b3dd42288f76821721f40858847112a11443d588b9019202dc03584330b8a226c7e588431af213b424a8613118618dc2e58fcf0be222ea44ac84710fa042c03580671c2622e42e2c8bf086617142e1889b0cda210c3e68ca91185211e0858067112a211c6cd88b71c65211e08588bf10fa113c44a88470ce51eae227845100d63f043d585ba916f104445b487d80da411242dc06d00d63f12423c7cf047214723f9c4a101451fa62288ef48f57170c45c47a58cda1afc3e6410b8b0a042a2bbc6430c6e1502137c01f002604fa085c5771ae5042615e805d21e609bc6b686b5223617142df8109021608d435f8d8b0f9a19b440145779b0a37242bb45d580d601a47db8ff31ffe3c5c7cc849509860b2c7fc80890ee90b2616486e88b8309947fd45778f56113c2ea8dcb1b0a008c00988d1086615dc45185bb0842210c6bc88d70c9e1e9434945bba07a184c8204577898617bc3f9844f0aee032405b806b0866170c2dd85c11aae3f2c7e084ed0c32187424f84950d1a3edc7e483330582216c42388030fd235f2423c06b1f6e037c0348f0f00ba05bc0c58f5f035e32c465f830d021621f419347c78746433a3d5cdcb0baa361406280b700da410c309861d208e3fdc6e487ab1b7a3dfa3d5c06d00d63f1406f82cb00d23c9c06380c502ea06bc3b588030dd20d0c1bd83b520611dde1bc81448de3062c3f443298e7a0ca22eacdcb1b0a175437847538aca31ea378c6f11b9223242c487ab0ea616dc22a46f180da370a2eacd850aee113c2ea827f1de9175601180130c961084667427f819202dc276861304fe01ac7638eed0b860b2c2618487018e00843788ee907e217f42e485d5050a3b4a378c06b1d8e187476c80df1dda0b2c24380c70042125c24c809b1c9e020c3bb827d1da60a2c8de87210ecd09fe243861d092a128424f809b0de23bc40638021011212ec3bb827d04fe1fa40b78edf1ca6335c3e38ed68eef031405b805d003e0a1c1c781a303ea211c7578e4d1dc23a9c01a82cb0eed211e034805d01be0af48d182eb0e66447c3b38e47035e3912378c0c5016e01ac034805d003e3b1474b8ecb1c92037c66684bb006a1bc4143838f01fe068c0fa81b5035e3cc2378c06b1d9e3b2c063802104fa1744761828b0baa211a13fc06900ba09fc7528ee11d763bcc72a80df057a05d40d78089097600d48b4427f80d2019c02e84c304fe235475b8ea11dba39440ba81af010600d4378427f8b860b2c26180c700d20174010808907e217f42e485d504fe3a647258ed11d5a00d406a8175035e1bc60398c390de1372e6c280c9018e02dc036806b00423eec80a901f089e13b4309900f090e409c24a84c30596170c80e83f10bfa17242ea82851fad372685886729b8f113c8064dc384be3afa6e0c035198a025a6dfcc97084136f60c581f09b731a943464db78046004c20f4db582ea3a8a6d9c06d00d23c1c0b98eb49b5719443494da988ea172a6d3c06700da38da0fbc3d103ed368e0fe8d6c9b3f1f443394d9d873a439267bc1b519ed22ce06288b29b37) (ReplayFast.packedGroup 6 0x2c0808097004201ac063845102e600047e582651ff60a8c365917700464132000c00b018e05cc0108101024201a4033800103220264010844f0016048481f80130906098a04cc53302a5000601080c7001605cc080812119aa0004009848301321ffc29982628003335400580c702e60084227806b1f8240fc65880011221026600581210132353466a81cf0b0a008406381730202004c2418263037a13042998023045e21dc37e86f90ce616043ec8723051b0e741e342638042002c01b809700d63f34749904911aa020c1f882a30d9633e412f8fae845f14cc45140998042026411785330de108be0108099117e031c005817308a2040404b812100d601a403388030322073c2c787b10e4608bc1318fcb06f622041328ffb05461b2c8bb88ab078d098e2278cbf000a032405b84ed013601ac131849f07a20dc47e0902d068a21ca117c0c5016e08ba04cc021018e113c65f800b02e6001404b81210192031405b806900ce0a34276809910021eac0c8849f013608be1ec81f481330a3400580c702e60084228844f020201ac30e809912223f042dd82a3057a130c2e186cb22ee1ca401188ab0fc217fa04cc021018e19cc3eb8719019202dc14684ed090e002c0b98451024201ac02e8483093e366c63d822f085614cc2178fcd1d2602642c745c5839e1642146ccd50042031c228822f0a664132117c00b018e05cc0108451024201a4033889b0ffe19cc0c887d7039e1c642c8415380da01a437940c78042019c66a8e410a66208204bc00b00ce025c06381731c45031e0348f18813300f40418101035e1ccc06b86db0dae463435c8743045e054a04bc0691e32019c010800b024201a40c98cd5204a14cc3ff4023837a14cc0aa402180da405403682651fee025c0058da701be17140b9802110b60af415186d30e720a32009c023002612548358c97083900862e2817301be00dc036885b05461b2c3669177223e097c746802300260084243841e804301b4010809904de0a1c14580c70d423e3a2e2c06d00d23c9a241c0b700261fca063c06d00d23c2c7d081011155025e04b8da7001601b42e2806d1b76099406383d107b201b40338483018a02dc83b81f102de252c06f806d00d601a47938fc520621ace15e88d0818f099403680c7018a01ac034894b1e4e3f140b9810105461b2c8bb88ab20621ba47a7889d0d65171681c84532085098e06280b70f81025e03682631eda025c1328f64859306ec1644097801601b41318f6d012e369a146c0b700261dda04bc06d00d23c1c08081211b6601ac7ae82a30d961b34376911f01be00dc0958515051a3df42e28f75081a102c04b8e6104be3d5c67c80890fda12647bd45c580da008c009841d090e128404b8e60851b01b4011801309aa114c21085c484c701b4034828d04c606bc793426380da410c6d3800b02ee037401b876b04c51b762af84aa87db19543c98534851b03140368069003e0a340d781ad03463bf2146cda7001605dc06e80370192031405b801f0eea13b424383ed10b61f8c14687df0aca157c24f906310361fc406380c500da01a47458f1f1e961ccc08086dd0db640a48c688aa851b01b4034884719ce36b46558101051a1fc6208882c8fc7032405b84ed00da128c6dd87df80da019c241809a8edf128c04d43ed819202dc3ba84ed090e369c005817700da01ac1f6861d0ede3ee47da825f18711dbe30e817701ba00dc06380c500da01a402e80730d961b343699177223e1ce43998e571cea092c3b782bd05da0d0c3f18e8687db032405b877509da369c005817701ba00dc00984a1093201cc36586d30e7221bc05b801307da0bfc05043ed81ba00dc036806b00ba184c1f687df1f863f1c1608b188fbf037405b8013057a1dde43082ea87db01b47fa808900da01ac0348fb51e2a3fc47cb810107da33e23bacda7001605dc06e80370eea1f7c38647758b0a369c005817701ba076a3b5c5871b091cce06b80968de7150c3ff46f199aa228a374c0c5003e068a2eac0230026158445d45c18aca140429445999c0638242268e04885b11346fc427f868a1daa131c26300e509be1498098846b1aac2ce41f79d3a05d4759410b8afa1be437e4109857a468a07fc1fd046901c636286728017002c45080708017002c011801f002603fc2b18561083a04240a28379027d03fe038800b019202dc276849f01fe042603680671bde3bbc2278eea81ff002c03880c9016e13b42518565093e121c0858cd500d2019c378826f02de03fc41085331bf6113c79140ff80da019c71b8f7f1d1a03746e040718016042c036801f00261ccc66280710de203fc6d390431efe114c6c0858720722004290877681ff01c43788cd500d601a443e84511f963cac7c1817500021702038c01f0026167c2b086f28017042c66a806b00d2019c461800b0e6633140388da70982385c71f8dfb1c26039c15e85330fde097c6af8e11223607f411a8343068a38bc07f827f0b2d03fe06280b710fa062c0fb40718e6601c4036885b00d2410c7fb8f27096e0af412f8fa501fe1bc47bf85870fe21dd207fc0c5016e165c2cc86af115101c63998cd500d601a426084511f963cac7fd825f037a14cc06f80011f5a1fbc0b7807103fa35b421681088017230c08580691af2001445080ff0016113c65f86e90baa)) (q (ReplayFast.packedGroup 6 0x397612483629caf10445d74a5b89e6296a72ac4f309ee301a728c5e9157529662f48a589c9f1ab417c83e89c9b105c2944e4b8d5a483a174c2e904ad392611182290061391e1bd8c469c8b2a042f38c64951317ac2f18a889b5b195c6d646638cc60c343144e4388d21b942be44db8122136a653cca70d2d38f62d287c49c7310445f040af8ada02ba49ac56d0ade24d239fc41104c50c9e39f83269c6b03342764e3185b6387e35486169c3b046c0b44e158a1619223c5c78b04c52efe32c8bbe89ff1034856444589fa13fc2224e0f8bde0642704c40d21de098a703c30d0cae0d1a702c34f20e52bde3298af69c0713a42554adb8ca2195c3298b5095a72b4c572856915b52b4e2b7856d15a537f62808caa9bf30e542ef4c9f993e12b26a5c12b224a076a5ffc3f708fd1ea62b487a920a51e6e6a58bfe8c4f13bc313879a9bef15d46d54df189a606926f5c56f045d1e6e86c85288eb314d43ac879a9bd3194432b8b5485ef0bdc1354c398ada30e26f0c3a104ad37762ba856d1865376e26c85889bb315d46184dd58aba140c2918c9707ee374602b841e9b9f140c2ae852297fb19443298bfc9b9716a46c54dc9809e12ba6e1c5e31731368e0718da29b83015429449119222187a52dc4f714b51b0e361866e9b7b17bc172861e9b6f42c486a4db389e230b2624ca750bd6312228bc4110a2d36b618687a49b4f178c2f38a7094db04943104901946229b40a789009b37178c2f38a82970b158c5c24d8b886619c43ea87030b8d361618686610d7d21ce2d485f110e5298e5318d850bd630826c2c5e714c729842f18a629af735ec6bfc5e31afd35ee6bd8a0891bf049446f4d8184322ab6556905a9aff17ac4b34d7d8bc635ee2f389629af3104428e4d73860e0642578c4e70b39288e6b98a230bd62bc2168c30905a135ce2f185e7144135b626a8d618bde187a6afc0510151356e2f2895a9ab30c341924d4f8806356a6a5c5e50bce295a5fac1cf046929fe26880d094ab352c53f85eb0bd2295253fca7f0bda2fd26a6c6390aa52ffe54485ed17fd352e2f285e30bce29426a2c051014533961868ce499df17946774cf9898a468a677c5e317b933b617282ae900713242cb46218c42200a673c5e50bc62fda202c4050b61339610a832499af1324268861e998b132423f4cc3957e17945784cbf8bd22ffa267c3fd099e11fa65cc5e30bca272a65bc5e318b92ab61868aac99630b8430f4cad8c261782655c6750cca1922436c38f10d91c860488031027a1c8264fcd3b09c612ba61cc56f185130661fb852298030dbc1ae4b3b872e3362595c3a119b12c6e0e483ba8f531e243d44143805a006c0a14b198a1600c2488c2e50ec1235617f82b691a319741d086949193139c35588a291871aa42f048bf8ac61aac5c248bb873a435485f8350916706a487090d48fcf134416d8285005e34ea174c2e90fcd200e33887cf0e7a08e440148ab955a19ca454c56d0ade3002453c12511e1228e17f861e91431434324489d824a237244dc059084122662f189aa912315b43f047618ec20f22440cce51c4521f627184d1032121de352861690e710cc2e3486f882242b2436c2fb056d1d8658d876090c30704068485b8602064242cc12511cd2056000881490a3083416b8284908f02ec05c82850056068a416c1c103e90bf617e82b6896f12dc8d14821982a178c60c481b85d21d3a401d0d70a312006328865715390ba617490d48bfb12fc2fe47ff8cba32b21c1c0d707051fce087886c8fe3142462747ef81ce0bb20acc0df02b114de32a853684df00fc13747ed8abe35123f1c561114d1f7e3258d4a843b00e410e47dd8d4e166a3edc1770fb91cce01e87328f931ab465147c18ac6231a3d8c1c31ab11eae0e58d608f27037c6764777871a327a3bac3a1219d1dae07780a284970184125476781aa1d9a394c679034e00b433b9111019a34ec0e480068dc31aa437042ad809e0ab234dc2d70d351c861fb85288e2f107c29140038b86000a379c085010e2cea378c2db01a11b16362905c8dd32cac82946e187561df221cc66508711b6e32383628b1f073c2c7436782ee00dc1b346c181de029a001c0030d8108ee101823a8d2701540a2453789e214da2ffc5610a49175632f86550cb631a2064c0350191011e07480468b770124087817f027d120e4ad8963082625721f3c5030aa508be328822e83a70fd434e41918d5a187a064c0d5198601ca062c3bb0fb60ed205bc5ad08e6172a04cc0371971025e370871c80cf014c050405d809a0202010c1f10f2207ba009c5a50f49002e2e187c88003032405b806b00d2002c01080970002074c01b844f08a23c3c7918f2b0906099472c8f1701aa004c2768613090e3cbc2e1825f1e1a09bc3908d66802701a400080210016025c796806903a6019c090801303223c240bb87f68027074c034844f1e461754677806707ce340406280b703de01a403581d31e1e113c791825f1e1a07f466a84511e56099478b82bd0906396406a812100263ca41f884bb011200dc02e816f05461b2c3a180990372325c4598f0083a701a40338dfa818f1b6c38b821e813301748a881d30866031c3f786b106f2048c04c442f8aca14a2131c4f30a2d08be875869282a706bc0718cb6818f224421988988133214421988588003) (q (ReplayFast.packedGroup 6 0x3b243ef8166a15f1aa41c783ab166913d600c84f4a14703c40f850a1824231ea450c8a10061427628484029ebb017c06f8469857611a26d5c501191d352e32586791eb91cce2b68daa81af19542b490b2812b00f406b80950bda1cca0d7c101035e352a84dced907ee001a84ccc7d0ac2425e02b8522a1270e8c188838485270a4c06c909a9817044408a85528e5b0dac39647a789ce1e9a5cec63918152c265ce83a31611000e2618002a1130b6c142508189961122465d057072e434242ec5650a55212e2cb80f90b351cde465884b04322172063c03f0526031c13746e38dc61cda83ace2302ea3c62838c02b027941a60838154a0cf3a1c09e505599fa09f2822c1c9023940261b78c869fff33f43504bff89922ffa7fac6af1e993fc60d18fe3802e3f8a7f3c311070d396e04380851cb53f8e016841e93ff15842cd49ad93fe23ac0ea89ac838f27144de856d1375045e08b81c69fc3012484e4cf9857633e27eec56f11c726940ea88e29fb726cc50281d511e10d2e030806306953f561c782fb055d3f4e3bf826a9fa30e3c7e7c37b1c952a2e23a8a8a9f8f156c2a9418183023f0e08781689007200c2a84fb982be06527dbc13906811b1606f87d300ed137636290ac896712cc26e4fb580b208aa7d9cec3006204bc19d4fb18c86154a7d5c6470c7614fa3cfc57d033e453c3cf4fa987462cf2367c6cf0b8d3e9e66b86030b953e6634585249f2707847c7c3a90165264e1c68f8e800327f44d4868f1f261f3c39e85eb12c23e644bd8001042a0c4a000c68f1f261f3c50185e9139217ac4b08f9912f60e3c183874d000221b4157809d04da3e9c1b7899307460d427d3c38f0d5a1f241f083951a8e0ee42718fa18bde216a7ccc38f060e1ab41ba82251ad609441f0872d038a0b641df4f978bd625827c9d0d514053e461b490da9f1f0da43964f8d871e0c0435683e49b1f19e46c74f8b80b239c27c4c4cb0a75007e0e081a3003e2be216bc08f05ae03420d6c103035a067a7c0c28104fa08442e543d787ae0f34346449981de132424c80a3003611f27bec6010bb90f9e2ae83e69ef73eec1a290048f7b03543de4f7789aa35ca7bac30f070d3dbe3a683849ecb15942914f618c8a18dc1b1488b861e1afa000c00111153d762ae868c9eb31a943be4f5786220e5c1a34f4f81460ada3f7c2c10fdd39a60b88f4e9ad70e3473447e78bb21f9a137c0d904dd1ec608787b084e706b46b5400984e600223bdc0850ef53d3e0d78ee080eb114c01d807499ef021467b4f4d8ac216827a5c6a70ab616727a4c057215604fa7a1c225056d32861c88ca09e771a2c2cd4f3787221a3220ec05708393cce0b68f3186360cea793c1ed1e393c8e35386750d192fc63038bf09e430b4c6584f1f8c12185a78ec3af075a0342193c32705193c560af81929e233b9471181731e313c3e2b690ce9e1b022c04884ac9e17023404885569e0f1dc43ce84a69e0b058429f4f0382c20d8a450cebf11413bfe0ad83629dfb057c627cc4f0c8e322276ac6390c76047a70ac6450c6e0d826eec23d042531168a786cc90873e8c4218fb0926f377449b8c449bcb3b545d14af78cd238522eac5d515ed35c6760861e9adf0ad415b82f305090b3e30282cf0c3d118e30285dc87c735bc7008d711bc902b623180ad07c53bee2198c3e9df313548284a3784c628da774c289078935266a4902c9a5f3f446978f8c9cf33f5c7f5828b1d0539c60488ee89ccf399c7e98e79051e3e62733ce6705120a4c7384e679cce0a2c7c94ef7873a0e1a421c6911f5d112e23180071086112a6a4d03f0d22410216ac5091a910b3e16782d50bb93bce167827c9c6b02e471a445d9f3e3a0c1498fea838f071c0b340ada24202b4145845c840f081c1414eef838e045c0b24eed881a2aea774c3f700613b761fb8cd708f936d676e8eb91b6a37ba770c10102a93b7676e8dfb02ee3c2276ec17102e6382a35dcf791c663fcc77586bb1e993b6e16c8284908719dc88b88429db336640034403880611f2635c36306be072c0b34b4f8d2e433c5a745498e9a1f142a4838687873cfc1e18f34951b31ac5464c7f8cba31fa76bc53319ed3b561cb8b569da70c5c6a44ed19c823f947fe81591f991e163c2835c9cab40148128691204d36ce72a8db318213b3e66b84808d8f194436390d49d770e7475d4ecb87ea3b0a764c36302361922763c0bb01720eea635c27118d5228633488a09d8b176c302827c9d870c6418d80309d7f0c7475f40a580a60292760c0bb017a183a75fc31f00611d263a480069d770e8c5864eaf86c63abc1af4eb789b2164249bc56f185922a645489369d5f0b640e583ba9d5b19a4286831f0c913aa627b857521b93a9e33490e89d4b0c4c5684ea182be0d72064ce2301923a0a74dcd430cd2302e323835e969f19645a74c03873a1a5249fd0051fd60f0c7b8493b873a0e1249bcc030aea302a49ac935127615d449b4939927e15a449c4e9987462bfa74bcb2920ae2dea745c16319153a1e08981150c9139de0e283ba9877349486a4af78ca630ea28dc66f21aa2bda191c3230a3537ce7908df308a23c7a1dec0bb01720ef273ac23d06c539be1fa844689b7134426d4e6d95b619b2734c375188d39963578c789cc7392419c4e6187420f125bec4f309e22df272bc4131cad) (ReplayFast.packedGroup 6 0x45a225cc7730daa01ca20ac1e1016503a620a80e91d0510560fe800b22a21b2c165803f00ee388c14982671fd503a60fe800b0e4a1dcc2e1887f201e03a424d901c81d307f400587250ee6170c43f900f00a6359c6d787350dee1c7416584c300ca0fc48e987691c463fac074877f01ce1fbc25c86b5082a07447b84d678b8620ca24dc05307ee126c20f46b5a11a060c7728f190086040435a47698b86359c39287730ed2099c7115013859a482a3bcce131c22378c3bc8e16966f0b6c2ec8b368db718e436d4157a07a055c81c400f801e404a31ec6370c8a18f43e551e191da07544d751df827231ea8eec28d127b24f486a51db82b6063a68ec3971a3905e60a781788fa31f4482e4db98cea36e22c7c85b1f1a13542c74d1d862234728c0c5631e4545862668922a28732a463e85011c0b381464d48778b8e139c35581e303d22fc42f088770c3e199c6644b358c964602578c55b0b35171e355856315e110fe2d285c682af45848214023871e1ab459a400d81aa00d403986cb22ee450c041805f037a1304011853322d200340ab8233087d47660d981b10fc1475e068860b023a1a0c8a9411d823a15523f6c4750aa2144409f8057009e1fb28d3c087234d47561b9836b028138162cb8e050b35473e8aa826aa39b178c52351cb87560da28e3c1e71dbd10e621c85dd22f30e548bc51c586221f128e1c50918d90c8e11c83230f8946f62da87c4a377456c3218a8a82f7018402f817aa36f0e7412b4ee7862a176a76fc30507d13b3609289a29d97459c2d890b9003204f2628c50318a13ae678e91329d47194c8ef406d80da3b2a13fcee71dbe3a8c6f78eb904fe3b328dac551034d0a2e049828b1a5d46c600c802b027d219605d8864a35f015c1b251ad81d6029a370c6010dc146ae1bb8d328b071304299843e830306042c18d0496c70e5c1d18b62a353132423e51a580be0af48b451a1816a02fc0fa4ea7847a3a9a58cc115163132d665a8c00a33f0dcc11f83a71d4146761c78d4a8ed7013c3b541c182220704831519b81d6466602780a28f971f2c22351979fb607cc7b8462d8c0219943164b01873a2c028c9c5ed0bd229c28c7c93718c5462e017827d05060b6c05b46bd88ea1af28c4c6a50c0211d48a951838d5641928c0c6ab1939235611388d4a2fb18042fa517b8cee1a32069c60501a510be20c842e99230e346484f91871a264c02a8f9086db0c5c1b68135067931ce18b836d18e545e6136838482f319cc0bc86ff0fad45d6342868b219945ce18b836d1d4d45c61c882250e59319e15882b70d161f9c2554369871a0c5c4c9836918ce0f828b7c4af09560fdc69d516d8ca627d28b3c02d003604f28b2c12512f129fe048806b05be29fa8b1c6390c8e0d828b0d03d08a638da3c0c2c30f0141d683a8f70a2bf19e42af8f378c9a3cda8aec67523ee0eea0c3c187033d1b1e1d18311029e1b1a8adc4750bb545662538a87095933a6322863706bd248e1708ce8923b24741d1892288cb152c23246e7871a3e42259c03b096501de22880768967114c259403983fa00e403b821f0dce1b4a43fc4b5089a21fa8abc3730165455616e8240a2a7178431b85ca87a711341e9514999fa0a12666c5610a5105b60e5816c996b09340594bff85c2358c269802901a103861fc8cb480ef038403b428985120baa3c0c0871999137e24a8bfe8973039c25c84df0f020baa8a2c78f01a140f68a28e3308a240f28a2c44d089e38fa3c1c78305be134c3b8908f005e100412085db0766183a562c5e9158923d647a88fb0bda24ba52cc5eb14b123d62f585e911e944e68a29138a1e30bfc87851458bd635423c1c7710f052d4651291450bd6451a584cb09072e2d428a3cb4b072e2e6a8a2c5eb22530e741d18b06947f0e745844a25a25228941d18a3ea2530e741cb8a30924724741cb8922923b44a448e5141a0ea3da26f2cebb1bc944fe82d8b4aa27b0e8c582513b8bd2295a89cc8d912ba04944a9513782c6188a899c6a51a091e0e6718611226512ce0708783096544d607387b6a2670b7c2698d050c1e176c200908ea263038c3db50e9a1d23732259c489096544be88c82b4a25b078c2cf512b8b261e8a4eec8eb13ba04944bf5129873a245a453c8a7130928de2f58411146d2dee07a87ac96532ca41cb8b7a97072ccc1cb8b82977f196c5df4ca58bd617a45204bb1976217a45eb4c7998f205022c6cca50b19449682d90bf20ad2046045808f1021448e01280150279446600a8027223144763568c78a2330bfc11551138122022c255510f8c86441a886c08b011e1a1415a4245848a0ac2885c38f100d0c9e1878326a21309c469751078122023c2ed51058c8e18ec29d510185fe0ac287fc38f166943f62878550a1e70ad407680a2a1e30e4411282aea1df1a1c34085a09a5334a43b350ed81e23372875c875100d43a62288dba957b17a455e50e1894229da86ec5a51b0906ee0dd8ee080eb038403a50d983d6391a86bc5e31381118e3178462a19b078c2cd4f8984ca099c0c94069a19a01a431586311f120342868c62b0d02178278ac3731e2943363158631038614fa865c9e1024a260a4a2c5e9164101a6315863100d201b42a049398bd230d249ac93512722512861c3751c9542de1cb9057078a33b61368ceca163192c1af83630396)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7fc15d812b0dd6461c3588743228e117c2b584d70852131a0dac685036905ee345812118f600844ec802121a60c3c4f886730f9e08e413188ab0b6e27f2096c6690d0a177a009c287025a004c0ea8b8b0ce60e6c1cc81d50f9e1f5c3ec874d0dfe1c6439186f302f616442c583c901ce12da009c30f21a6239447487f50ff219cc45587cf008616dc10b823904c623ac2228012836b37e45c5412d8042048442c89d90d1631ea043d0d3071e021c1c8812d134e25bc2798aad1b5a16d44d5412d871e021c345812c82a71a2c850412d824231ec4d140878622195c2968287072e06d482d8cd91a221f3c3e687d902e20404734874d0f121d1439186f50df6415c7f38347078a47043768739010e21e4161820301c6054c13a84610a9a13cc1448aad025906d629681b1872e0c4482d8cd91a221f3c3ec817103660404734874d0e46463482b8fe7078a1c3404382bb10f2038c0a9856b03b5067643d84c2831b022c158418b9e420eea03ac2bd01ce1f4c03a4145927a0f1a085c8a713c50356016801b028903260b0811e80f3178c4c0406ba2c60b7436d4021804200fe342868b0b2d0086869802122ea44440358f4500420dcc869802122ea444403580790556397c1538f39007e05bc2c2838f0d0a0a1c3518f4701923cd40d88382819301ac01090d322ea444403c829d1e7a3d1c16282ab1ace397c0b7852d031606140c68f551d563c042a1894f1bfe06ec03086b301aa46340648f5080f3434c0109175222201ac03c83731e8901e601090d322ea44440358f3f02de1614296838f0d0a1a8c7a382bf1e8a01e41e1818b030a06347aa8543129e3aac7808dff0d663b8403080df1ea2463404480c9897a46e203cc52d050e0afc0b780791e6a062c0c2818d1d563c046ff8099224e06ea03cc1b103bd01ae010868b0d0a166c0358079030a3fac34280210d16166c03c8185030605bc1558287019101e603580210d0a1a2c866884b101205bc2c2852d0722150c359807905e2150c2658cd501a2005401281451f1101e67fe8ff902163c5a035c0210d0a1a2c8668cd50b36212c0cc816f0b0a14b41c786890cfe01ac0da8fab0a8642140ce84cb0d6641247948d470372130c7ef86fb0dfa446c37c86a306862bdc0db83bb05ba0b847e48079046e412c11d85f10b0106de6b187ba836b057c40783cf0f760eda0ceccd502de14b42a184cb1a8e06740da8f2d037212f416486e51da615f20dac52d02de33542a184cb1a8e0674842845b0bb606d426186fd21161be416481b705463b4c720818d20490a8e25f8461209e20dc7c941b789861bd48a781b5020e067a0cecfe51e26042e0dc810a80d7008434586850b3605bc2c290d30a5a0e3c0358499054a0a8c0db82e7033a0e047f28f130217152c25e810b098515f66fd818d1e310b9e29681850306407415f81b71c46017c06f9025010a152c25e8e42854740dc8198fd90372152c25e857d0f421b948c68ed3098638bc8438f1a80d70084342868b0b3605bc2c2852d00d640dc0dc82a31e36150c26186b30dfa40cc37c82c98a9612f42be42a3830a4012035c70b00421a1434590cd0b36212c1c782a300d63bf43fb42458442089c018406b81b20afc0db80210d0a1a2c866859b109605bc2c2852d030a06342a184cb00d6091417382c90d670ff43ce42c99e5238ec1648fc8848b3cb472086b31f9901ae172806b04890b9e042854b097a390c67b805f1bf50a8e15f816f0a5a3a4c741818b030a06347298e591bc6130c06f908b19ee1b4425e84c505463a3c74a8a7f1cd5077e07182e70dc6077a3fbd14d0fee26ca404c0210d0a3f823fbc3a3130d1d062808c9a80430e441c7868b0d0a008440688090e82474c4c2474192de260c345868522f90816425820480431a1433f86890d160e3c1c890d3104e1fdc2cb884b0b36073c01081c320e623744d389a31d9a1d0246ed1dd22d1209e46e8829104e474c4fd48dd8b2e212c2cd81ef0386071468288dd13c641ce28090731935237645387408fef1fec3fb88dd11e2474e33285e1233b177c66d8f930fb9237646e88ef22fb303c8ee516993f2432c4f087418e82347a865d0cb11dd42fe85f905aa2c30e5c7f3514d873a0e5c4ce51478b9a09d28a1c81b20d1109628484250aa144a614282b0908f211c158453da3c22802212c509084a22bc29e4d539aa6154287ec39d0fc143868949146a1a7142434584250aa222bc3b88542a15f06642a950998c021ee2834c39d1ee918ce31d86330c82191c8a4503da36a155a29ac4f70aea14d2809c3a304ad2cce32b86511665315e49b8c56826304c409b80309fc315848a14f9381f245827aec1bf20253b5e0ea91dc88e311c487e4ed3810e3d72401c55b100518f6317863c9d931ab48ce43d3896a0f4a72dc6a522f939362b28e4c815b45340564e3182fe3f8216bc36f215d01ae03582d69b170dc47c94c278aba309a3c7c6650f1d359e0418e5a9797140484c4bc581de43825dcc4c11dad2d3e8728b4e90ff0c7c76447f38caa362a009c65300251dce1d68e308ed3005c3f947258c9a3b4a16ac67905a9175632885d487ff0fd41ff85288e3b2ee45e5856f17891bde22181d309551bc62e585db09a61bc236ac0eb14ed1ad602a90d28b0704f40a080571b9d130e0da90688973018c25c85830466) (ReplayFast.packedGroup 6 0x26fc3bbc5eb12b1035e06b89bf0f4a1ddc4dd47d38cca168a3bbc6a50bc6270430087bf0eee0bfc30f849722a51dde2f189c122f6004c4e184f312e226e4187865520ba1f3c11c87770f891efe30090d08f6b0a1484482d90be91e964df90d70f430e4435286750c9a180417f861f0ede3d0a2b5c56b0bd647323cec1cf0b411e2e8e287778b66098a21cc6672395035e06b8ba5174e2ea421c87578bc62eb221ccbaf175213cc5d5843916221d4633385a38d4a2d3221cc6530b4a0c443d240d78ea217a43ab8bc70c022f445ea86e11626195c1888bb309e61ddc5e690e70bda1f3c522874d0f8a216c2d184d50872035c5de4777902a180444686a5060e35cc1e184e51e3a066a3a8c5e90ea11db631b8e5a8ea32d843a887578bca2f4a3a8cbd517a2180435290e70f9e1d342f086370cce3df446b8b128e870e3c1f4472b8abe11d482285548e272ed472b8bd48e1f156c32186370aa2175c1f74315902a0c521e7c8151a620f3c1f7470d902a398a382c41316b51bfe23c91d68dfb205435482f90c02396c1f281910c6e36a43d146fb86f602ca37cc55f08ea31b42aa8511034514ce20b8f64808314cc02046f5821e059a375c5631cc91b9610a8c3a8dc71ab415346d18cba0e8c65346b98c8e17fa359c55d19291ac6341861e8cc30e5c77490568c7f0e4485b43459ebe0d14784462d9ef63c62314c6ab1e6d162e323833a8b0315842cb457d9b52190c636416d86f6471a036c38d02720ddc86d8d3d027232443bb86470a4e01640368377063618ec1c690db02d915ae5e985e71489145e2e585db05b6415227dc2d90c6505b67258261032614ec0b644f9870608ea26bc9f113ce15d450244c7811a2182178cad305e22b7206dc0db1d02039c73940db81b2036c7f444c38d021a241f444bf80260ada232c4651e2d12de05f83ba88cb3fdc7f98ffd1ff23fec79f848908c911a633485410aee18fc323844488c31954599445f8ac214aa222caf7114102160428bb8886f04c4293442989ee2dba205c6790c920f4e288850f00610f3e353919c8793129453b43c389d6187a1cdc0c50c2d09d611e826a8407080c1618274835b06b46228072873316bc13c85dc87070e4469b404187a61db40204381810a1efa193c68b01860fa40f3892285e32bb42ba8ad485cf376462f42c98ada15a45e142c59a4a19b2153c64b086d0a8e82d906111a10a261ab915484df18dc2ee40dda21e3c2a039c03701ba05dc03940e9a04e3e7c80f901501d23eea033c4ab00ce129a11dc23b17ee17b4540423b8bd644ea0cfca891c8900865088a0b002627b401089e109e20e444c1830f0cbe169435f878710de270a010c021037502c613c85af1bb901fe03f826a8043282c010839113060c3c41c883d071e26c400989ed0d0a0a1c17f84e70c3e270c2f78a110cbe1694219843f0f6a1cf43a687c5064a13dc27c84fb042e086c35c823b0e0a1cac2f18f7506a2067c05882748477282c1ca8397073a266c50b86671cb6178c50941df89ee15a438740e5863e0392096c5af042500865088a030722260c00989ed025a00820ddc9d10bd2282a096ca0b0a0617a42f189d118da284a010c9f909ee15a44e1830f0e1e169450540138d160a1c2968021002606ec0ef8a0314220c3c11d89e118f604840d4873b0e7a1d14534875f025a07540eb88ef1952266c330839722c20d247ab83c5098608cc43d412d824206a439e875f0d0a0c9c1e3812d142d08ee0098a0b04761c1c869801313f213cc28b89c28477434c00989f909e606ec1878a11107620fc3428751141616942f185e90c52284c4e886610cb2266c50b823b0f1e18b4153839507620ecc1a880d10eae09b404e82b0847720ec41f85a50bc617a43148a1313a2196450b878f0c0218b430f83b10766481210fc6590ada1a5a100c9451691077e009838f1361076e2d281d18822223a0ddc3910026260a091c68b22dd004e091801305dd06de4c585e9132906d658385e915f906761379195237d05ee2808c7b1b5604c41fa852282a7319c30f412d872a3412091c391004225ec1c7896f0a5a0a1c091896d072e0c4482d8cd91a221f3c3ec81d503ae1d3439190571fce0f1415d819c8247434c1c88979004225ec1c7896f0cd204b40a987d70e323264091412d872200844bd838f12de075446d812d195225d2096c39121a625e40098d1f0e0e1f5c0964153872204b6873897e82571d3c208878a824f07146824123836a2612009d0d300260e440a9897512e225e4279807112f9021e75f80310b5e1f7a009c01321a60e3c04389ab134e13cc038899e810f054c1c789a300270c3c869817b0256048c0098087073a477487e90d50ae2450c09681d103ae1f3c3ec8085033e20943a6872322d60e142348b3e810f27144fd84f3141a01c603885168027205486981210026021c3328127105226440af81b5039e27cc2f189f70c5a0dcc1d983b1031e01fc8a241278256049c091830f09e619cc45587cf0e9a08e437982630b6e26fc2058a070ce61f3c14386530f8a080441586b10e26087a095c17b0d16048463d90d313ae04b409589e2825b15b487e412b82f619cc3ec87230f9e1d3418788ab00861f34869868b0242004c63d8087131a19a440e89b71032275c0b78287036a07440eb812d072a3dd41c283c50206)) (q (ReplayFast.packedGroup 6 0x7cc0e64b459a3e437c61742e798720b9a591c5e91645152e32b8653168906b67a090031c32401c7b48ee30a9606b2735c01904423d3a6d5c38f1b563f52584c1411aa23b9251fca3f16112cbe3298b2e9cc7191c29d4e5f83ca1672512c5eb14492d1e5a38a2d0bc628ba5a3c5e70bd62d1a57bc31915ed396e2f58954965f195432b8b2e9cb317b42f28a849aa7156c31b8d52948f03ac1594a41975a29042f28a46975b179c2f68bac9caf3cdc8789185000d380e2b28e02960f14042b28533026231ea48ccb07167a2d2c76b8918909b194434a45f78bce2602151c3a1054617dc3f0482f9b560aba415c82f1056213215dc2bb135517de2fb905b0fb21c8c15184c516563984727c1b321e9354e3218d5307dd3926743813e9c8b14346ec43b1876218247ac4e439072390a401c80308fd07661e581d89c8704c42ff4e3b87262cd2702c501226d37e627584e50e211ef683a89351d26390479687bd1ea937761ce8aa69bb319a47824dab9a8a0aca6d4ce231dca05dc7b84d8f89d2138c06841f5817a03340fa4ba9a1723a1a41dc83b17512fe654185ed17f136064e58bdd8bda258a530ca610bda2f72497c5e5125d359e85c8eac97e717b45f94be58bda2f9267ac19919e9351e2ad868c85cf0b9c6204d37805e09f2686cf810ba103ee27687a301f602ca682c6b31fe20f9a67bc5030aba155e81e81110aad336e64a803099ab01242944cbd809e0ada288c50f0a2211fc441855497ab04ec5ea4caf8aca32bc2928523082e04c2657c5650a0a20e409884190a55326e27280d0992b425c2924c678ca215b48594c459796107c3a04bff8bc6277a5f8c111034d2f560998030860b07b41b7830501650f3e2ad83ce97a70c7c77f487f90fe31aa5e8c3a901a10db6114836c978f23446de8e60977707b476f4bb9822204fa5dac37b0ec92ece16090f4835f05c40d749898a122a2a424c14b138500fe273803e838f14042b081c68eef32641ca85a7839e3e320e3ce0518f9052e5d5898902961ab406b89bf07461ffc1dc85ef0eee21240e385e9136a363c2af85a69093216c273884896c70e3c8bd478b89e61e2a5b0c38d21851bee0f586fa8297035c57d814b13122eac5b090d50fc21f3453481c696c3035c57d8bb316c62d825d9c5610d56303c0a24bab81ae27125b1c5e9117e2d62424c5e91369052e4c480d715f627144cf814b136d1dee38e856d0aea2eea0a5c3110cae416c3ff82a323ba344415d87cf098a06cc0b88ed70d8e052c3a688490f3e3bda15dc31120b61ffc15191dd1a221f3c3ec84c50e9a1c8c8498ef7167e0aec3bd4a69874629a47f3819907cd2abe2b086770f211dee071877a8f030dd41c147658d5e34322d3c3a30ca243542f487cf0f9a1d343a291f321260664136855309de47142d285a70f0236043b28e068f032abc8dd8980868f0e8c18886510546416c59d87cf0f9a1f643ff81b30e9a1d1439184c521260d1c59f80e30f012c562b18f3695f72c545b18afa962b0e5c1ce8b14974f396c1d683af0c021a944dd8924974b180484449bb8616430206bc0d7137e17ac2f185e9138225643df89b49373253c8a947578c02199446140d793861d5c35280d70cea26fc4dc8b5b194926e64b8830f0cea1a942f485e3138226d48c482a71376004c4dc865520ba13dc16291bd0f9d2dbe690887696b70e4c1534b3383aa2cea3abc9bf0bd6178c2f4875713692c661bd90fe962720e429245839816160a247c0bb20f5031630b81c50189123605e80cd03dd12262478b13091a122473d4b13a016124473f448f9d02406c247900c96230eac40388ea95f337546134af7a3620cfa56ac6a915a926363c7898c95ab235c30b481581da029a263c815098d11a640a84688817205420543d3902a0f4a222c815088910de40a8436864f2054193417b902a05ea043c815010d1ad640a86b4848b20541224131902a04c2378c8150de12b4e40a8f9290ef205443b42d1902a0b42544c8151dcd2a0640a8b1881a72054069498d902a3ae24b7c81517fd253e40a919081c32054070493d902a3e2a491c8151245249640a914491d7205478e48dd902a3c9a46dc8151f65235e40a8bf09157205473848a7902a3b0a451c8151d7d228640a8e488e432054390488d902a351a43cc8151979218640a8af885f3205417c40d1902a0342018c815006120e640a90588eaf25643d089c08dff096c30f46fd8bd22492137c4131369035e06b826f2312435c4df46bd8c0211d435e8da91f0218dc16c8e5a84df209c13780d71a1e1bfc3ab86fd194a20546878601071e216c71a87a309da03bc727825f10d91bf668786ff0d4a42643708bd517522ef45898655062220ec6878601071e0c0442d8e3509da03bc37e82b30cda0e541368f6f0f9d1d5e40a8d0f0ab6066c66d84eb1e3909be4df8757107226fc1378ca48dff205406780bd019a1bfa425c6010d4a066c2f086390c6e199c2a98caf1ef909be30086a5033617841378277018a38d4451483b8bda291241cc0d70e1e209e4df87578bd21d5a387c60107de1c3c0cd86390cce3df46578fc68b671954278866d0f9e08e48e285b32159207631d86450632206672d86a11ef920360e785c6901307ac2e347bf902a21d418086010f7e064484a84e909c6125c78e876d0b95035e4db80d70f4b) (q (ReplayFast.packedGroup 6 0x2eea63ac61305512f5e0069024979f384c7e284511f952f3643a8301111a248c159882f0ede216a5ddcf3303252ede2578480976300b400d813e97430fac1a04b978176032c0f840419cf23c648128e83202a407c020900e8ef70e3463a8317073d1c760d2815685931dec38e82c9179d2e3e06b8bb0970f11240ab4b8188a6113c7924b77a39e0f825b6ccdd010204ec1a04a298d5e2eea3fad1ef1dbe0282007c00f0fea371c7104a0196da1c32498cbd5067522662f18b4886070c0c80742a9a04e388c7f58fbb1d060b2c06f82a909611fd66c4844d1c351d2e06791b28b67361c810439f86720cec02a907c8607388c227901485773afc1a042738cce0f3a0bcc02d0345041e32a8dca807300e4083899882ab0c0c0518d6e820f05e401ccd7b00721fd451487f5050e0aec01c816f073e24c432b866f0f9a1d143e7874d1412277c188839722c2415c7ab85b3069209cc08382030e9605521cfc2bb0fea0e7c32b8039172e22645bb85b30cda2e043e7874d0f162e1c2af85090c7e2e8485791f28f1708e43c54899971e15945ca8b8120ba1f3482f863f20262e823fac2bb073e22fc32b89af0cde1f6439187cf0e9a26045568a01072e415c59d83c503ae1eda3eec55b0fb9173e28486650a7d0e7e15d89cf057617a450442bb9afa00e41cf8cb9113205bc5db8b950b9e178c87082bb1419173e32b866f0f9e1a948af87f50bc627cc27985ce976f004c32b866f0fb21c8c3e7874d0bc642dc10a8aad12f92ea618c8a2a972b15948ef4b7d8a023d925a3c08f011644bc1594705881e1c12595c5c723de07e2514c3791452190465045cf8cae44942e791c4945718ec84484fb0be921de27b8d84873f226401c8a2b0cae19bc3ec87230f9a417c2f18cb90d56139c6908bc710ee28320a8c39f02a20d22585c2d10c3d28ae44c85e313d2178c32b866f0f9a417c51585e3140e16a43f985cd224928ae5e68de117ad28a632683910706089417f8ca1230604d415b8303014510a65be8428926304e41bc8382925f1dac15b452f8fae1c643ea87010b1214bc22a49218bc624ba44ec5e3121d18a633c855b0c511fe613690928d4722747668920860702ec1818633055d00e601c8999007205e210eca291a3e28aa093d0b9195500e610e80390ff224c458586570cda1f6439187cd20be2954355856309ce2f1c50a870b1c9a049c3514b0b843a24c432b866d0fb21c8c01c853d16560f1c1ca913314291fe632b866d0fb21c8c3e7874d0072004c49887f9044a42da4f3cba9027d1fe601c80130cae087433687cf0e7a26046ac82150ff124c610e89ae91bf377457647f986fa053a3fac5e313b518fe33a86a51e6d087610e8d7b1132195c33687d90e461f3c3a682250c7d08766bd80390cae19b43e7873d06fa178c4be80131ab208540a7c2ff043900e601c89990072053a04bc57f04d500e66bd80970c9a0a1c1c8822505fe0adc3bf848b1972460c3b785e303e63b8401c44318d4a187a04bc09706fa178c584434591be25c2151c0d7176d087615782b70afe3f4a04bc097168e025c6be814f965e19b43e68745135e23b468e89ea812f025c1be814f03e63b8c7b8414f829e26640bcc5e31329053e42482ff165e19b43e68745029e178c47489e91a3a26aa0a7c6ab0cda1f343a287d50e0628244f58a0f1da610cc2f48931087e139c6b0409785fe0a1c190822521e20e442bf82b70efe29cc0f9814f1dc63d6c7b38f5f1c160af410e809701fd053e5398225072235040b490f105fe0c842bf8431056e1dfc1a2881104d60e4415b877f091635040b4828716161a9465c88991d560cfc090814f11e21fd43fc82a2829f2c2c30889e7029e05e479785f11fb5279e4f389ef11c62caa585c391054e32e21a2c1f3161626b41a28b8a9617178c5ca4a73844a0bfc1c882b70c961aac2b08b351e460edc0038e5714e510c615b877f050e2c2c0f9853d1eb63d9c7af8e0b057a087406f84309617192c2b08b351e462c2c1db83de80733d6c7c18f7104a609a47af8e0b0072114c2288f791cde3dfa5b6c64716d9397e2ad8e5e9c9b1a9c2ce465b8cf2431a1e1c6ab078514d632d853498f319fc63c4e059c0a071a375c6770dd507e627381f888731aa421c44718abe11c25ebc0d717ad0ad62828e4c853f19fc15b829f056912e626084b885270af414947ed8abe1fb23cfc0df23490b960dc879e85170b941454cb586de32d2628c55f18a131e63428c789dd344847ff40038596000a034c0f900d13b9e6a885e311a53b8e29e85e31dc326ac47481d513f93b4e4f58d1d135d3b0e0278c9e9d7f015c1f54c759f8605a418d8c749a73027c46a4c29881a13fc1318c2885fb027417e47818036027c02b8c9e84a30bec3c083750276089412888511a713aae323832b1d5534e6650822504d61dfc0408d39017618ca75cc14707cd24b6208840f125912de32385070a0a228419e40c1818212da756c22900ae0d02755ce4d16d93a565ea88a106812db618c8bd5085e229a214c42916d9386601880d103c6386273fc379114e39fa749c375071a191c2838e8f8a0a1c32743cd1f185139fe46d802b0e1939ee0b48fc30a0e17fa23fc02d08fd32461148135192139ce1c782fb176939c632a8657165938660cb810f032930e615e86c48f330af43cc4c2f876e) (ReplayFast.packedGroup 6 0x2db4276800e91e307cc733893f146617a451c48e787fa145a3fac94d0bca24ca373c47b19ed19ae238855f1a3600c22f8ccf11899173e47f85ed126516668838444889b11cc2ed438da04a0dd649b918f18ae15a461f436999ba02040248340801b0dd46b5800d071a42341308340869f32dc6304177881e1044524400d801a0dd41a7400d82ee0dd4006838d089a264c1b487650c9a460c33483170b320e7c72e45998e820fe46224369801a113433481770d5e16641ea83688b3311340bb86af06ea00341c6864d193a3ee4334831713260e341cf824306c511361c6837502ee0c1c3b286af07d2079432682a9071a05dc1ba86af07d207b40f285cf001a26341f08cb1077d05de1ba829b02ed10b633e86790cee001c84d8bb6869f0e34320833b0672015433d82250fea0c1c0568b6082ef00341a783171f221b9c4c9817706ea0e343568d6b054e41fc216434f82ee0dd41c6864d069e1ab4183844d07d20f840e287710cd625bc30f84e3179a0e343568375060e0fa40bb911d069e11343b8866b214e173c006898d07c207140e784270b32324473f896f088202dc2f8466b89d203ac25445f190920e5488a861f09aa067c3358d9b0772178c2f385f114f919ae6f4866d14c61f543eb87010e3211542c8841118b5173e1c68d19100d0d3e1ba800d071a0d3c6b5459982ee159488e443987d6006c847866b0a7d05de1838176869f0d3c882833a869f0d3c2a14177801a05dc21c8993049245ca21cc38d0d5a0dd41f4817703ce0f840e2800d21d626341df874b05c21e8c30f4177871a1ab41ba83e107d207140f880b5001a19340bb89930dce3e4418b8669085a41fc0b083570a0242c435a84011a8510b63348e5c82ef00341c686ad06ea0f841f481c5172e0efc0ba85cf0cca33fc2b3911c82eb0d3c798816482e710e4748406d82e601b42278453205d05ce8158e2908a240a20b8c42d02e616640b888e682e705cc0ba817691cf36346f6477b91ce23bc4728c6711e105de759844f1d6905d60bb81751d3a113c74f466b819a1b7a226d11d093e16ac30f4251805a1082042ce171ff611447fb400d86ea0032036ce2b089a38b2006c00d00da0e340428b6d01e235aa042c00d00da0e341e0864d04a219dc356917b054e35ac1838b61166a352c8528c75038a42443d180b501d6089411482231ae63a4c2ac82490c02338c01685ad02ce418c0428f11065e1484324840702ae19ac59b82c906863b42375c1c5077d1226756809107ee156221cc4511d19094600684390ac209442448d3284a310e4006838d16c20c1c1148251145202840568b34885b37cc5c0842c891319047324439801a0e3421c8d330682190424485212239122621c89931a6600344248641071a1ab4153806d0c9a1bac440442d885a37d221cc38d001a35ac0368b610ef61ab424582a721221e8c21c884900da07140f880b5071a088c114855907ea22e221cc249071a003411182291ad601b45b081c503e202d42ac877b07ea0fdc0168e930d5a122c15390910f460944854830707820d0c37384390a4246d445c84888ef700346b5806d16c20e34356848b054e42443d183070322112488a815701ad1bae356861d1c6a0aa41f44251801a01b4128458b972e02ca2acc8a7126110ee2c5852682231594256400d871a1934006867706ea044421d8d33068218ec3228049211a391c724443b84c20442193c09108e639fa088c375001a19dc1c6864d064e1dec18386ad22f635ac5b08c75038a08a41118225055210ec0c886030c0a338c43081570dd61bf4788813f0222045401280d31452159c2ac8b3700811bae3268d6b060e0034193837518ea08945b08229044610ec1c68677038a0aa40c88ce302ae180437590b517ad10ee20d842107ee02dc2d68ec4864f0dd41c68327132646ac18c86ad175d0c9e0068d6b03c20e34356816d21b20c1c5b0864d22f608941118c9106ea09245dd812f065e1ec41938d3d1cfe034c18a8d73016e3e9c3d143278d5a0d8c350863706ee441c7d38326810b2f5c5e7843b1ac237fc71b8de31c2e37ec72080d9057a02126b0c451202910ee7fd8e3f1e56410c7a9904d057a10ec0424d419f8a3f042268fca98eb264c3568677071a193469983e10c8a07141548191059e18041df48b9a02a22e47114bd7859240921bbc5dd0ba2024418a400d871a0ddc0068d6b06ea42341a0400d871a00341bb8af713261ab41ba8baf860e2dda5c7c0571c9124a67088fad08a23e923e1c05708410dde006838d06ee09748768c4686ef0dd41bb46fd8dfa24a22b5c1ed11ad0dde006822509160c1c6b586ad071a19341f081c5055208a412483768913154c1648ed086ef0e3435683e1001a1dec245864d1ae6447467183770dce3c444248157179e106c2528e231e3240545eb8e8286ef17bc1ca848b027e47bc01690b9084239240ab86991d82445485384d1171e0ee42448bae855341dc3e1400d86ee0e34006826106820624623400d86ee1ab41c68d6b060e07845dd800d132634cc18c8b76801b08942b58d6b0f620cbc64886ad071a05b411280a11f9e42a4124848b03c20c1c1bb816f0782193463a82a919c60b845e7815706ca1a641df83431da2388c78c9015001a3a0a154c30707820aa263ac37702de0f0463a4d1d9f3611447ce4bbba1b6)))) (q (q (ReplayFast.packedGroup 6 0x12ec7f78fbd0772170c6d1416991ce1a2c0f9826902d123fe48b855f01fa19dc006806d10920edc3268b5111fd245e006806d10920de447388f101fa003433b8a250aca00341db806d0c9a23fe134809b0b9d23c677090e1123233644d548e795b621240f983b716a219c47b987cf1dc208e42f5879311b235544b048db99ce32fa453cce718c9226644c81890bd617a41318a4c91330624131886290d714042998bd50ea5218e8c98bea90833b842c889fc839b19bc3e78239039a06223c9c5eb146e28d2001ce0b1ece3e1c7af8f7f1ef21e4c22780028d631ac4253480f901e2e6241dc2e7015e17a452748118072370c5cf480f8bd628f23fdc311161d1fd62f7857c89bb12241c184dd1bc91ea61c882b68ed322645a946df8aca45ea0d3cf791f06114c705416998f6149464b8507034e05a46da417382e6378a35cc60f0c3d03f63b880fd005e124a335c9e90866281a137c9b704de26fa316cbb10f8501b6006806d076e0e445a890048acf0d942b3841a8b2b0e8c1ce8afc8acf108431b844c8a2f032c29441a7876e069a267d1e716f612ba23bc71504d50fae70083eb1ed511368c5844c88db2e4c1cb8b4287070e0c5c1440784c2055a1c1c3a316010d060ab807a8533307460487a91825073668f90df23262f8a0c4ca610bd217ac5244097801e01ee652883a80db01b465086410c9a01ec8c1809682eb43cc157407b80da0e0c090807b044a3edc65083190c76191c00683b70682025c0ba8bf105fe43c44248407031200e4428829904d605fc29f4189a1e2089417f8341102239fc17e8ca106320e0c00683b7016e09dc069824104d606240bf81cc880f00348708de50912104428e87070fae39b214cc375206d05de14c84071845025e036822505fe43c415b8047012d02a65b99125164901b6036800d076e01ec1a0864d02ee34848c184e7015239fc33c8007007211b451d8de523ce0f7a0bbc00d076e05dc870900482ef0034424807b00da11dc20d83b716a217ac0bb9000815311dc1a083270f8202a473f8223092716b421c448996520e7474c4477827211da1a0c22919d506b631b8438815319dc1a08339026a191c31d8645035901b603680a9033d05d63358471004a236a054c06d015208a4111807b02ea0c9c21c85ad107e236a0bac23b00db02a4114822302ea003403d864d007219dc03683270872191431b85ad067646bc46d808f0116174430984a880db003401c80a90452088c0ba83b700f62d44244841b0cee212411482230c9a10e488387711cfe11ec2b3809b04c201b2244c5ad11b611ce4358840887717ac1dec5e912b502a619c83190c8a18ec320864700f60d0409a812f01520ef40cf4407881a10445fb43bd826a06b411d4299881e10445ef40a9801a0edc01c8439035a22ac0548b5105310da62f58c1485333e8c744902d0532124c2db8a50863700e40cf41ad8c9a0c9c28b417580f604e47db833b04460c6c0ba883f1d2a0ad411d417580f604e47db8223001a00e419d86450c761904323864d0876122428b41139a160aec74a40cb8c86441c41c407b82260da403d80cb04c22e82065c11306d2032c07a80bd001a0ef43bf842d1669044e089800d017e02d40f7880f20ea1fea089c113001a16541a0833b0452229c320822308e60edc065864d230605d478886de82eb0cec18d863b0c8e0edc777817502d2101c29d8039099e37940d6459588e62ec43e1800d08e62ec41db80cb0c9a18b435c848d0b26165476c868c8d7300341db86b920ea1b7e48e90048d7311cc5d8862d019613941cf8fc30c8e18ec847853a8c5b003442484731762055c316848d211d18b62cf80ca82eb070c0ba45598cf2351a239c00d019629cc065847308ef1ae419d4473819615840068133027615642918473083e13d41fd83f708ee219413e85db00720edc6f290048b9f40d47178451206111de0658561026615642918473001a193423b8e7b20ea31c401c87f48ab3191c74744778266032c2b0800d0c9a1d04239847720ea31c401c85ce88ef1b7c3558e0488e7105c50043eb889e3db2065c00d019602d40608369101e07cc3fd88632281032e065800d00720edc8028ebb232d032e0658113844a053a079c0f3056d03f68478d630ee2033c68640cb822608a406580fd001a07cc1db826120ea096c12483ea880f00b42d6813f067618ec21c83fd1cc503f633b864d073e1da4323863b0c8a229c0b488e71cc5032e08982610226088c11485590b5a00340f98849019610e424484730152088c2d6843907fa11cc0068849005a08a441c840701760c2413e80fd0c260dda203c3b720ea247420344399d8a172a203c5ad080e01b423b84ec819716b40168165019602e4066827d089a176c3b884ed0912055a1f5c93f0c5a245a15dc02d0aba11ec81e41a7923a069a089c677001a07cc32683410672191c31d8645076e044c1f582bb0092145c42484391f86110c83a891d0dcf40b4717844f206110e621c853a834f24d481b411386720d04089831917aa1b9c0d3813b0c8a18ec3238677001a193428b847708e623fc7e18c2f05a223c405d860516da177434d826a91e302a41db827d11e123fe32683390c8e191431d86770a2e41e41a08113109224c405c88fe926305946ba48ff86720c6432686470c8a18ec33b85170912) (ReplayFast.packedGroup 6 0x140c15d8bd5047a084c13d865c839b02a40a68c77039a04cc09d800d043a05742058315062e1cb434586770c5200bc11e90b10c721c5a32ec2cb06ba22bc1f346298152053463b81cd026604ec006821d02ba102c18a872d0d16032c0188c19087115c619e822f05ce17ac41d433d94b22fe20e6c15d01521cb43458317029a31dc10e800d23622ec419c841d039a005c0248571047e0cf430985dd0ba246a432182cb1c2a154e45785528ae331ac13586370c2a177219ec44d1be20d020e6c14d015231dc10e833d039911363429226867b02a4396868b029a31dc0ae8c0b027d0576054872d0d16053463b8121062e087433b800d0c9a0db409c812f05a20d242ea833d096e0c541c0844d047a084c13d855709aa363c54384e702ba159c1ae84ad0cda0e5422d87cf04720a643f088a905ce35e41644299968a0a622abc5570fce108454c45578d161a1433b861f0e2a159c25744b7805210847864381862a1134018434986da19dc18b800d0c9a31cc8b980c1047a0c54222433d843a0534326800d01520c5c63b872d0d160db409c812f05a2073609085d503990ce634d86a11de60d241ae42d181ba0c541c086390aae11ec23c8031047a084c13d82cb06ba16ec0ae82d104d50b2e58d8552843b1d44054c00d007215c410e803f001a00e468786a50c02053440e833d06721a2c054813b02660ddc18a869b0b9606b430e87b9088603a20d6c61f16f609aa054c0390fa62ec48d881210072212c0d6884901fa18b426781570c3a02a4135826d22aa1db47be41ad8d4a18040d685a30c3e18dc7798f7c843b00fc00680391a1e0534165821d027212dc40e8f9906750b2e01f800d0595087610e800d007215c601f82230d4a18042bc8f7d0c6e17820d6c5a3235206b210ec03f001a00e46878601029a15c400c802b005e0c641bb870d067a09b4345812110962124054cb2f0cda1f3c11c821d0152437c743421d8bd61e4c892821c80ff01fc0684571807e18042b8833d026a04bc1bb85798d42066a2b8c63b0c8a2062205c0bf0182441c0b38e1487bf3e6486d439b98861e121a7c31706be003463b8cbb069d0e06205823d1d5e084a1a7c363069316ec13543478d1619fc08885b10062192428f8f0c8223105c6a78111150e2a6218dc3d318d907568b088f120ad0536006836b007205340ea836b007e1a94300800d0c9a1c3c2b08c71036a0ccc2d186390c6e14a47be85cb09ea3bcc76e41d5801a0dac01c814d06d600fc35286010cea00340ea82a70aca0ccc29286390bc1075635286010b4618dc132861f1f4e38d427680bb07350536006836b007200fc1bc825f03aa0c6c3e98b2f087607cc77089ab1eb61d8414a814d11f50c6e0ea800d06d600fc1bc831b1dc226ac59d8994863700e435e82cb165e17ac4ae85eb12aa19c42f582e58f9e1e2c4af42cb8fa600e2100c6a50f710756006836b007200fc35286010e1e1eec0da88490876272c59786710f9e062411c8c28836b139c6c8414d94f22ccc516412b91f2347c47b403f801a1fdc0a6800d076e01b41bc864d007e04ac112839105fe0adc3bf83df230606ea0b4c8db114d04ae198803f82560534355800d007219dc01f90f1162a09b43fe8571036d00fe01f8a0d021b17ac4b5403f807e396c4ca403f801a01b41bc814d025600e433b8adb0b0a1934188803f11ea206c3638fe71b020d1c87385a50f9e34ac3f091c50a92131408682e4807f00fc8c1412b829a00340b48b99161a0c440da90f10c5229cc1368b8916f221240958384836b05a4006880e82d300344d9800d007219dc0a686ab02d243c458a826d036905a600689ab0bd6255a0a6c00d00da053401c8de506f205a40ea8c630af209b48788a8c83ab00340a68039069e05a4006806d029a00e46f28379040243c4136803911de07541e3875f0e9a424c3b44201801a053418d4169801a20440a6c00d0fee05a4878826d050e01b4006837904020e046318b41117a2e444a188c10cba415c18888cb0e9e1c7c3a687470fd61d7c7ab8349219e23441e382cb029a131487a4381840205a4878826d001a1a541c0912516850e06006816921e209b41008695050e1f841dc90d5098a1f3c3ec874d0e460f1c1e280e305820bac3989125071221a41c0469597262c142b8c6510d92424a100c06d0ae205a4878826d001a0de434a82010af325445ab81d50af2415a100c75d11de07541e3875f0e9a424c100475d91de07541e3875f0eba1d8c3a6905f0e32424c1c491b719322ce4598819913111a565cc8b0d17461974849871f0fd63c3c34a8b890bde15f42f48b688ae305a4878826d044a0e44036800d06f21dec3fd85710ffb44945918b4a8ae30a1c3f083b921aa15c43e787d90e9a1c8c1e383c503aa075c16082eb0e6242dc1c487fd07011fee0da8b9b0bd22daa0dad0d50f9e1d3484981b48ef709b43fd877b1fb62e2a3bdc7e1077243542f787d90afa1c8c1e381d50b0e1dea3fdc9190ff62c3c85f838492331f841dc90d50ada17bc3e7857d0e9a424c581446d88da0e7489e49178bd223fe2f58a4e91e309b40cc91ba82d301b4006837902d208ec21d88f091cf26c425dc1d5140505a60b48331941617ac4b4416981fa01b41bc800d11fe0cc4199816908ea07cc1db8b511ee63e8c818903304ca094c7ed91d90112)) (q (ReplayFast.packedGroup 6 0xbc111823d04261c3434288ef063206b430e858103e60dd44738f848633184c2ec861506b509ee112803f06d631dc11182290839091e77d8bda80af015c76140a9815200fa112c14d04f61a9412382250722328487882ff22be18ec32283190f6a0d0415b432f8d4a18046878d8f16150cae3a9814c85771a2c2228031070210141fd915884f719d40a6864d06f2091c11283910d4a18fc87882ff054e0adc3b78af7093a12945d286b0848f021c198418b848e062c040421d816a02020c0c24706b901b603685031a160aec09988a104f505560368317069e0d8c19b839e829b06040aa806d22e20ce2054c12f0151032e18a80ca827f01b409f8b7b029905de0bb8712819719dc8588649047a032a0aac21d06560ccc09a8181065e08941c88ca106320552197c0870f3608760c08339043a3282196c4d10bc10cae195831703020ccc197832d029e0ce2199c087030213e2195c0870302328411d41278a1a049a121c47f110506061b6833f0666090c132825f06d600fc33a83790c9a0ddc3328181197a279a0c0c36b007e0cac326850119561a940c0908486ef0db419f833304d2099412f836b007e0de41cd80d7056e1dac1bb439b86da0cfc199826904ca097c1b5803f027618fc06b8521056e028c3b580bd170d0dde5d88f49088e055a19fc24304be0dac01f86a506da0e448788ba9067d0db61218365810e067a1a4c1c50bbd090e132825f06721ea41b5803f04861dac1a3c6010861090e12f833907220dac121803e86831804352861f0932172a19cc08704750b562ee85d10b5a11f2043c2d5010e00348b880390f4200fa16ac087001a45c401c803f0722089416a86010d4a0bfc497861e85ab00340439171007200fc1c8822504870cfc10ec63b0b45053601888a1047a05320c5cec706bd04fe3348317001a00c4386823d0d0a0d7c09f836282bb193409d8133068d021e0438d7a829b1874135413f82c6062a056c223001a1934639917302be08fc12182471cee02b40c78d67015319a418b800d0c9a0db4639815f01821114540803108021512050c2d5080a22c2043c087043a02a40a680a101bb092409f40a181ba0574043822904460874054814d001a0284065811302660f7a089c40b0701028610e85d501ba0574043822901520c5c0a6800d01fa22fc08983370fda2ee41cf81f306860924130835d0f7a3b1c0504113829a00343268229062e19dc2b388bf0446436c342868b04c2096c124834303e619b43eb871902261814309827d02ae12bc85a82c901423b44763893e822707cc130825b04921bfc26a8a87000621047ed85eb11b2255c76b896081bb021c111821d0452037406580a9029a0ce409f815d0cee0c5c00680fd0692108c19b8133166a044c03d8571080e17bc71a839b06ed04fe11482230cee0c5c006864d0cd216641b1835f0b5a058406088a081bb05740a680a9043a021c19c822304520d9406e8337001a098407e8317027e0e7c23b802506ba0d8c76386a10c6e10e42ee84790c26248c0ab90750df9037610e808706720574054825b01fa11dc0a690db0d160374111822906ca09841a083d288ef0cf486a87cf047211da1e9c223029a08a41b2800d07a6124c2ee90db0d160c5c31b855306c5124e67086a110ca0d7449f88af13561aec38289a088ef062444c809700f5108e86d868b0a2d05760438229044602a40a6842302ba08740548087029a0c9e1148223001a092423b8337025e0c9c1c08439018233a223bd0db0d1612dc1c0815b17a63b541ae86371d8e072435080d30bb9057605480870452088c0a6815d084704e420ec0cb07bd0d2620f8fe31156124a08fc317001a31cc8b9815f069208fc097850d1636047a0aec0870452088c0ae836501fa09841a0c61306810d968558423127a124a19cc249010d0576054814d010e08a4124815d06ee177431b8bd282bb021c0a6821d04461a84095ce550679025e20684111395021e10e867701520c5c0a6864d18ee1cb4345815d012e04ac33481cd027604cc0888087011e0a66045809106ee184c25541cd8cd20c5c3968c770c9a46c41a78339039a184c8d886690d1619dc14c80910bae11145c78dc8839b08fc2ee85d1089a13a44a780fd02c615da095c09702ba02a4396868b0d0a0c5c0a68c77043a0034095813b0266102c07e827b07020c5411e8213039a1f9c30a861306b709ac8f384aa839b06b430e80e88257025c0ae80a90e5a1a2c18b814d18ee0874006864d23620ce4095834f0c6e1774309862d099e11dc257412ba3620ce4345823f039a18dc09585d70c260a66345867709562a64027836482571fb42ea81210ba2113422d809109aa363c273906b16f607cc33687cf0fae08e438c8299108217ac09590750396210c2db8d48839b2ec43f6851323620ce433b84390bba1924221835906b6184c3168b2b095e07cc8f3871520ea24fc0ab891e812f02a40a68c77062e19dc0e68097027604cc3ef84730629025e05481cd0cd205743968685062e053463b821d001a46c45d88339069e1424314865d0c26180c3218bb123620ce434a8c890b76423c5d8841d012d1a560c587831d1519762e891a9089918a633b872508721774301909c869f0c5c1b1917f069d14263458509047e0b2c2a98c8884f731dc099813b062a1cb43458317001a) (q (ReplayFast.packedGroup 6 0x160c64b4003800617bc03d806d067a04ac117406d800601b419e837b0bde0c1c1dc839521d60b8c05981e701a6295203dc003014e17bc183803f00f61bec1ca83b9067901ee56d866d0f9e08e4356843b141a01ec11788630aea071c04340a780060c1c356806d0df60b841df86131cbd01b601f8adb0cda1f3c11c87cd036e01ea001c00306f60c1c356806d012f11741de89628007025c0018395014e0cf43f0812b8256258c48b85e90ada2932095c5eb0256218a053c09702aa0c1c356827f014d055656d866d0f9e08e401f807b80f6062489c83d90a39025e18386ad012e2ed40f58f3a812f05e400183950d5a09c404b8e05067a10ec3f0815510c509c60bc8271012e192c2b08406812f00fc56d8097029509c60bc830700061ab456d83cb00da187c1e1814b0e960efc26a887905ba0bdc037906d07f6006c5e5847d0ba20cc41cf8d2f04e228520bcc17903d612c21fdc66d0faa1c0422c83d9831210446c041798ab6000c3568179038a166a0bcc0030ab60c1c2f986ad14aa11cc30f83c309ca21e406884630bba0b740ec864305ee3f1c8368017034503ee2f5895a812f23d433687cf047206241fd913914da347c7764003812e000c6b984d5067a2b6c33687cd20be10ec07d886312c604ae2b68bf2812f025c001812b02f10d9e01f8ac482570c1c2b0864b0d5a04ac1ec82691a021014767844a82f31ab44ff809780062b6c0a58189012e0fea001c179000506de19e8a69036d0b8e1bd841482f305e471a8d7284ff38d430f41798d5a156c0f2859a80072be4001414783ce02ca07dcadb067a42cc5a789171f51029e1f381471a09000e18386ad01f611fc00181f107ca1a2c23c4003807e03ec23f8141014e43ac18386ad0782187c272841b0296034421281790166094c13482e3050600ac0178165211e1de4373827f00060d9c4a54425860e124c2ad80fb08fe029c25883d9023a11ec212816b1e32395422e890089631ab457844938d5a392c2498a5482f3156c2728511023a3f1c0bc8cc48927156c8bd862f04d2106c2e587711b76052c6468483889e36c223fc3070d5a0dec37d80c308f3187c2768cd7023903ee20d80bd01760c1c35683c100da187c1e180f901ea03ec1f2837b0d1631e423c81651dde00ac35d827d1cce120a23ccdb511e911de6a688c2887310e46778a6d124110e64a38a6d184110de86a87d70e321f3c3a684311d9227f44f9877706a110d63e48023212203ac44644318642354445944238c962aba20ec7331ada319a209cfd504da43543e7874d0bd2424c548440f8bde34aa205c6c1235a3fd2151c413081e0a8a203ca55080b1ab48bd43fb8cda1f3c11c889887bf17a45ee43d385e236720bac04f02e90e7e2ea866d0f9a42ec3ea870314820f7c1e9839e87bf39642f285ed14d63aa453a43d38bce292c4398a52873f2fec5f68ea917cd0e6e2808436872332a41a74383a36e27621bccc0f05190dde27b888a86eb098c85689e486db1aac0e781fd12210dae28e826322ca23921b2c28903250d8e1b7802286770c1c19d43418a0231ec64a834086b72e5c84887a30d710d3e63e8bcb0a020d066ec813c867f0dc43b2433b83d6455a19cc3710166060c6004337a04a405480f8e2308a20b22199c2fb0be50cc66ad896686571c2c3dd878f100e0c5458884eb0b3d0c9e8498be08633102477c431583ca15aa168c1ed01a50b0e67e8ee91de602ca15dc4cd19010a4e69484b084f7170c4ee4229876e401480a838315f610cc51f4225858610d20fec1e303d2034a063c0c71fd5002e0fe8293001505d60ba919901760a12111c0a71d8201b20e6c6af0ab106b62f485eb144d057651685ed163905562ba8087810e299a0a6c02d005610e42ee91a9059e09f209fc3f9022504ee30981568273157c6dc41358e3a035a099c4e12392080a097c4cd0c2d047e0bb900e8227082443341118c1a182c06840dd8c020642065c67519fa1ed2056c0bb05e60b6441782b30946187a054c0a913aa13dc4eb40a989e613c44f240a189ee38f2043c5eb17c901b640a86c10c3d015e0298d6e807f0534006864d044a00fc8b8836b062e01b404380cb00ae088c11480a1067602a48b98c73015a08fc88183ba815300fc18b836b067619a41248154814319fc3458d67096e0aea02bc03f0cd20c5c1b5814d0c9a31dc396834f0cfe1a2c11e80a10152279c5d880568197089401f808700da0dac8b8814d023e03740e64087810e0894089803e810f01b4112803f06d645c40a680870c9a19dc0658111066e460c19387ed07190446065806d029a0034112803f22e20c5c1b580870c9a1cb43458111025e04d416884b707020c54017823d0426155c27387c306ea40fc50585b71f5d04460368225007e032c8b8836b029a021c3f6838d0c5a2caa065c06d029a089401f836b010e436c63b868b044608a425b88bf06360e32060c433125501b6112803f00da04e406581110e5a092401f872d044619a40a6831706d600341af80c110d5044609d8133029a2e5401f866922e20c5c1b5864d0cfe05740888027027d032e09c813b026605340368b95044a00fc3349171062e0dac043864d1a6a032a09cc32b00db089401f806d022745c41b2406d844a00fc8b8814d0aca0c5c1b58087001a09ec099813b027201b42058113062a) (ReplayFast.packedGroup 6 0x2a42f289ab01ba28243a88a0c81bb43543e6905f13fa46dc4f440a98066179403d80a9141200cc06e8a0c8153194433787d90e4606bc0ff8561015107fe328866f0fb21c8c3e6905f035e1614019820f073a47746ce8b3f02de0ee40d980e305821314415407b807e06bc2f685e5046201ec0198e7112fa27f44ca8aad167644941cb81d703fe2114361407b84ee06bc11880331ce2161428a803312fa26543378aad116e1f6402183971a261c8c66c807b078909de11880331ce227a44ed866f0f9e08e427f89be846300fc11880330bca2822118c1af07be004c019897d0ce61f6439182110fa62832108c8bb19da2cfa107c03312fa23a453689da835f000c01989aa835b004c1c941758c021eea09ac1751add03ee2199038810f19bc3e787cd0e7a06a418981210b6a222c27785fe806700fc2f48315010e17a4019875113a5037633386a71699021e2e485eb0bd2000c04340a98d560de2043d0d50fb21c8c3e7873d134225cc59f828d11760c4c07187ae806700cc2f4803f12e617ac4c586570cde1f3c3ea873d0e02356404380a913a6000c01f89731316195c33787cf0e7a35642db80390d4a18043ea8701112a17ac06b895b05fe187c26a89cd0cae272482881b1216502a6001803914662dac17f86010d4a187c5b384d516b216dc82887d316c9021e01f85e912e6262c32b866f0f9e1cf46ac87d90e461f343a2905f112a0c342f585b50f8a021c1d0877511a231fc7308cd9058214c4071887b1cd1021e00189a080f7038c0d74033800600e401985e913a6180438787bb165e00fc33787cf0f9a1cf44b98313035216d4090888b09de17fc0544033800600e4355803f21aa1f3c3a685e90b2a0ee42f780fb050e0bfc30f803306a23dd4136819905620abc2e885dd09321a2c7d840338b2a43543ec87230f9a1d143e7874d0ca200e42e48aa115222b0473081451eae415c07182311089000e019807b0066000c04381ad1b01021e1c7808680f70b5c03d4003800600cc0d68d8105f60e3c01f86a91faa21b402380dd041e330c21c8773050a00bc27a8e6b042202f4077827f0269021e354816d06f6021a0d6c1ad05f600cc0018fd510da17a418a80dd8d52180406e827701de38d44dc41ad85b600cc18382a31a2a035c2f485eb14aa06b452980dd0eae19cc55685a509aa292c2db852f1b5901ee3708a54806701ec0198a0c841b15b46db822f09aa3e82019c03300f6272a019c327000600cc1bd820c806743543e6905f1faa09b40198ec9060e1ab4001807b007e27f420e843715bd0c9e001807b006643542f687d714f21c645228ddb0ada2be453843158bc6273a106c86d008e3f5418387c9004610d4135919b041a0d9216dc5e9000623fa151c03f029d01ee03d85e913a509be1b7843480f743543e6905f006617ac2f483bd1d920c1c35680030782000420e89c6806701ec1bd830704de00cc1518d80806701ec1bd830704de1ab40198d80854721b47e887c9008e466c1358357032509be03d826f0bd22ff433687cf0e9a10ec7ea8fd104da09ee1ca835080670e3c436816d006509be001803f00f60dec13d8ae715ea2afc55b90d509b217b43eb8a210e3217143e4418984ee1baa03dc2a300f60dbc001803f04de0622151c07b06de09ec01f8b0884f700fc0d1c5e912e501ee0d1803f00f6354445b8621164901ee0c48fd504da17a44e990d50f9e1d3403d41a3807e068a137c86d086a3f520d1c97d158a104c0a740038006068c6c080030876068e183836f0d5e21d47ea838f21fe1f245148e6b0752223476d80d309ca216a0c4d1390c4206220a7c5eb0bd22862043c2fb071e21b4019ce6b008e2dda001c307010e000c43a8fd5071e21b4739814f0066068c18a86130b3d068e43a86af0346216a019c27b0c260b6c2f78adb1ce61dfc1c78875050e0c1c357866d05460e547c681e503da1b54245886101a6136c0518b350b2e134c00b8033119e04ec1d281b7057e1b141378e3285471f3c3a6826d077228341a8836684f739cc3bf838f10ea0c1c01f885b078613943b58bc50146006c847857f0d5e0f042458b3504f60f9416c837f1bf2212435d8db5125a2834218890e84f741dc6eb8cd11aae09ec6dd40038006021c15186010c0e120433a86af0c260c9c2b08b3522160c542d043278c26035c183841b0656338c09d825523ce09a46a0901d1f3e3a0c7f5901f057a1b62151c2a300050bde2928c950a463f8c09e42dd959a432459242a394aa0c1c3578d0f01ba068e1e184e511d6185a043c1a30ab619e43c8862b079e021a0d1c0031a62156c35781a3062a166a0d1cd530ab61abc2f0861708ee18e41d683af03461544015802d04fa3df4401420f841e28aa13fc64b1bf909c632586de849b1ab44dd41c78d1631e20dec5050a6502ae33b915d019a19d488a80ab049a427c14d41b78a8611920bcc1bd097105561808daa82570f044d640a79a1e2e9a043c0031faa15fc183886d008e09ac1bd838f050e00fc76481cd0282106c0438a0d021631bc6638ccf198200ec1518e391871021e001838f039a3f542bf830710da011c764841b04d60dec01f81410296021c2188d51159a2afc2068cce810f000c7ea857f060e21b40238adb0cda1f3c135837b0e9a3f54136803f0bd2104c03dc8e114da0c9c58b406d8aba))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc20c805a83430eec8b1418d8c8e11120c4c08f0319061e015831d047a31aa0bcc2af10a209aa0a8c2931d05041612f802281bb120c6dd40a7875e0eb435688eb124a18dc7d340a18d5a0e3c13f40898fea0ee2008c03f0021021e20485b8802303740538039010e46240c482870b921f4c59780890cde1f3c39e817901420c348648aad0436085c33787cd0e8a0d2c3e7874d02a216d43e2810509ee13f4411801120ae3d5c397820282a3279482b91611eae05441018103030d0286053803901ba4624597866f0f9a263c4c8899709ee02820bcc0a7007203748c487d3165e1804352866f0f9e1cf41008565130e0c3455685b50f8a0bfc3138d07092a454a050c5a5111502260538039010e03748c487d3165e19bc05087ce810f029c0c48087011206840bc81d5140a26cc05380390b921fdc4ce8cd90cae2ab40eb86c30f6e44920eac0a70072037432890d50f9a417c0ea820f180617bc1cc87f70fc20ba46aa856d13ca23944148b06841f43543e6905f014e1fdc4d38f0f130d075686a87d90e461f3c39e80a700721724236830f064a26a41e283c701c61edc45d41a1900219bc3e6905f12f6083c4c24179810e02240bc84610cde1f3c11880a7042206843fb822905d2319c4f241a188da135c3f04179810e02240c4817903aa004c0d08210845343543ec87230fc2161c1e34211814e269c4d4856d0fee1f820bcc9850112021c40080a70cde1f3c3e6905f0472052c0bc820f8fee25b4787897883ab267433986570561068686a87d90e461f3c39e830f064a0854108417995ba1cfc5654089814e037401c8475184e037405380390312021c8e1847515b619bc3e6874520be1f5438087cf04721d34238855f0296111c114837d05fe05bc0bc808909aa42d4255809f084105e601c89b303aa2672044c1a1014e00e406e8475011205e43fa88d082f3263c43783828113029c1db8987116e2ab418680430b6e16d426e845508b236b468890331fde1f8470383f301be02240bc41a192ee21bc4ba408781ba06840c480a7007219dc35582a700262b6c04e866f010e083a160c5a50fe5021e56d8086841f1f3c56d80a083432b6c0d042018cde1f343e780a708520b044c38aad0b6e16d419141a18402029c06e80390d56139c0c4809d0cde06843ec87230f9a1f3c11c85630296083c39f848913aa13dc160879d078d0b065ba90dd15fd083e33787d90e461f3482f87cf014e269c4c88bc70461080605380dd00721aac2738189013a19bc0d0814b0d560374053803909ce062433b801323060bfc30f85ef0cde1f3c11c874d0e7a027469085c9076e080439f8489077236846bb8e97226a3a92100c66f0f9a417c01c89a7132222dc468810b06da43ba0d0c7d90e461f3482f87cf04720684100873f15722a3c5e38a9e84031f6439187cd20be2b445518bc7152506863ec87230f9a417c5728a95178e2a9204ecd2109ce1aac2b1847504fe42d42558053013a0aac152861f23762a240d080d2831303740538039041e1a940c480dd014e00e4107918901ae17ac33987cf04720b044aa8aad01ae19cc3e78239058218042db85b51b5a08041ba8a5b14b90b0650d873f1439083e16882c10bd619bc4a987cd01ba255445b8aad061a04842da820e85a30b0433787cf047217ac168895d12b21cfc4af42d181ba029c01c855f08ea0b4485a84ab00a610842878c6c85a3029c01c80dd0c320e4c13f42c18ca2195c168420f8d7e13bc19a4189872609c2053c03f0bc6062406e80a7041e159416089810c9642545aa8de90cde2ab444a87cf024216d463d91c5187a3b2427b8c548583083c32580a701ba15941c78404841f19cc3e780a7041e0b040c48a1504721cf443a838f01ba277c18982150b6e0bf4856898d13d50b0606e87bf01ba0e3c356827f0312267432b81890cde0ac63e7823193c626743c589fa841f029c4c0838f01ba062435687bf10022a74568866f0f9e1d34188878b15ca196c318862f1516456c0cc826d0715043643a84e7041e216a050c96d12f225fc4bb83110141029e06e82310aca0b6c15880a70bd629ec51783110cae2ab433782c10b6e16d43e781210f8a31ec183814b14d62a1429787f309aa383a053c0dd021a029c30086390c6e172c6b984951ec904360c4810c85b717ac4a94231831208c2168c5eb146108c672d82310cae17ac33782e512b908c611880dc858317ac45b8a2e846335ec2f5918912d506262f1803f03122664118898121aa1f3c3a682c0856322fc06e427787462242118cd7f031300fc13b823103120374356838f04fe0c0411890d50f9e1d341e082b105832ab410a87f91fa90ac686a87cd20be264420e800083130374356838f04fe19dc153830121aa1f3482f81891596107456441898d5a03741c7827f060243543e6905f0f9e08e43d9868f03121074151c73f156906261c78ae11566169420885b906d608547e88e4703123f5213fc65b0c6231b213bc5eb01ba0c1c356823121aa1f3482f87cf0e9a25844b2895512a616946c2841d09de257c545819923e508c606e8d2109ce35cc107c1af0b8d07fe2b789e481bb00fc06e41af83ca0b420d1c87510b6008c3e4860303da248a06ec5e9034600cc10a8aad163e00cc10a830f1d4502a627a8fb4806700cc4e5807b807e000c019823100f6) (ReplayFast.packedGroup 6 0x22fc019826100ea3bac77a8def09663bc203ac59f0d56165c45f803304c2156c2c081410eb605f40e0816f036e2eb48078fbb203e01d47114251917e1aac2c0841a84971aac45f8581083622fc0dd803304c2097c4404235902e22fc3558581136a167c2f289b7068a07f44e041bb917e06ea114c5e9120d088e6c78032843b17ac47941dd803241c20dfcf7f1c1611447c14195a046389c228901880ff0be403f41598062228c73a414d860e05640a683a9074e0dbc0ca838f034628a464d419586de05640a683a9074e1abc16d8a2909d607b434585a082b300fc0138015060e34b41158d21006620fa0a6c14d06760dbc01f86770006023c0128091017e059c70a85da829b0dbc35790ff032a05640a6419586de057c0f58cb50329056601f802706de1abc87f801504560094104881f027a1f0475e80330e6d04ee09d8bbd1112221c06b8bc3177e05645e0815b873a477445d85eb07721f8436180e3036633e20acc30f01ae2f0c5df8b5d178221243378c3b0bd61f3c10a8a4306de1d341c78e4b22f23f5209dc03f156104ae00a821c82531e8c8958d010605045e1898ab8821f19bc86a865317b103fe0758d4480b30af407f405780b2015a084c6110d19036e06d82e7186d040e1bd8ca28203110c8408e6f094d02ee05d80b90769036e17385f081b3125c34640c19ef23dfc2278e0a8133005c128408381761212036c0d1041607148b140619e22070c0b38017005a046c158842080a3075422340379cfa377c2288e80806b00d47dd8063006e199c06b8e230d4a01b201bc061006a364c0288003006d018e1a1877f04ce09847418feb1f3e00f615e81dc806f3eec03181f3232e3dc48ec803722ce111c80a803d0efe2dec13382611d06407c06d8feb08ba020c25a8108807b459c223814103e63dc4770803d05ee37442ae830317ad00f609081f31ee2178c29e8c6d018100de77280370efe099c1308e831fd6117401e8798806f3b947b883431c4636a401b80730d961b348bb91510dda092c2708f19022e3d1408187db117604a201ac2551c4600d433386a501ae01b604c901508a232b480f403580c20954127800303e6465c7b891d9006a04840a0806d0183175481290e305e100d67b88feb1c463b9401a811706ae3d1449f87da80c3000c03086670d4a030404ccce30bc1018600180610132459c223901480c30e3464b80608183405404cc1f31ee226c44f684bb018204aa03bc10f20e901962d98e2480c3432c772405fa14a0102028c63905a101063418d08806b3c6471183431e223b9404c81011a05000e68a8061000600d41b786af07520e9c18383e90d1642f411a403580c20ea41d3800306de07b41ea80d1008200d43bf90ed211a020402680170656059c01986db199a047a01ac00300c20ea41d381ed01a20dbc1ea804109ca0f3413580350346089c8a588bf014500d61ea836f04d60ea41d381ed01a213946708051006a15842b18d73083625bc09d8e7912b1010603083a9074e000c0f680d106de139402081a302b50106001806107520e9c0f680d106de1abc1ea84e50f560d641aa869b05b6017c34385610ac61f2c20d82230081017e03083a9000607b402f406186de321c00181e5060a0dbc0308081002e059c12a835c80c3000c0f283070d5e0dbc87f83050186017c1ae826b02ce00ac00b822a80bf08fc01ac0d1057613946b9400386de00d402f83a70752428c7b8877f1d060f041838c470f921a2c81281b300c20a041148e7912d2098400140619fd603f480a8065098209541308fbb1f3e0af41a9405f86de1dfc74183071fd602cc06c9083037e018478c403586de0f041a18e2300be1ab41838feb01be06fc1ca83a7075200d46518c470d1601dc14082291fae088c0ac8e791f7625a4124800280ef409407e807700da0c8c0a0841b1b523b941818345124d01de1648935066e0c0c83a8d8f1fc6059a01ace23212207c4224886101f24054741901f066e00d4036807702821b4c77287392196042c3f783b8837f3fac1e08343200a02cc15f8b9721220bb422490250e621ce480a81bf0eaa33cc2608f5d203a33ec8138fd70bb2183a1c1c08100ba33521bfd1db00610df64518031088a1ca40644379a1960ee40854375871e0f541b541ff8ada07fa1b6d1671ac90dae523882e834313ec159406b80d60682193c669064d032618f80c8846b0344272823486cf157c23a903c80a301446ae43658af629fa1afc22b1f6a37021a5c4e702450cf62af811c866316442c48fdd1fb50cae6c7887d095107568b383fe829b03f418381d50d5e0c1406982db0c3e08fc273835d173a33a474d88af02ce3f1c0a64327863e3c0a0b1c16322c6322a191c4750abe31b42aa86390c8e045c3958360862b02e403342e5a2ce0ad216dc0d101a6335c68640b1863a02c2104c03f069d04b633b831d047a082467e812c8407104410142d18c86191c43f42b1866a107c29342939db63a82101c4330cbe42b43c6870304061782123c4f10cbe223a118c4430dee12b2114cd8f04523b046b942299b1e034443e806681630884058421b848e31a2108c0550455083e18e8ea6840717bc21f42019abe00ca064c50d0191075e1d98d8e80b701f402d41d583ca3e3a0c7cedb10a20d7a0adc24910a23f5209bc15b01ca20b40c7405b813e)) (q (ReplayFast.packedGroup 6 0x19f414d852906de126c00387490155014e33485010c961f7c67e85b100360fe415a852901461a0c07780ec808f011c2808622808f07540278dcf008e022c2b28780808f058415d402980a600a418e804f0026015c02a815f16fa0dcc7dc8047026a060412c81a080ab015c18b831f063a013c09e869f00aa022e019816880af3214029c053063a0c7c02b808b00620fd42808d4280af0c5c1c8831d009e004c6b78317063e015c32086690a02192c5a3824505fe0fd4159854122920d3413080831172209a02bc0130a0215941768d6f22323462029c31d009e004c02b4029809e0c74014805300ab004c280809f085e01546b740538036005400980570736321434f813480531904009864b005232740298ca903e5014e320801300520a9c027836f19522e5c319837521fd00a618f8317005231f4654813c8053004c01488a31a320f748d040298d5a1a0c18e802902f607ca027cca9007e038418f8053009e04f20c0c25d0301013e029804f0409014e0fc824b00a63212125c1f9040b004c46a40f38efe03cc04041f981c219148838ca901c20c7418f8031007e14041b683f51a8503860fc86770fbe16b42d7803f0cd2004c3258c85040a058407088850062014c46a40e18cee2d1c07042058cee42143ef41f98cd200fc33b87df0b5e16b40fc82ff002614043258d190262346433b91670d6a32f409e41f98a0237620eac03f028214841a041a581860b2402041578a560134589410f8a5a135c2b782f881ef14ac024811481d7108402982b680db026c0ab4025804a3f8a00fc38f0d16004c342867f1e6e123400f81d50349007e1c781f300da007c3d384e704a1007e1c7868503e6160403686130d0a19fc00f868b1e6e172c32182f680db007c07b85d9053a09e40758091021e094c342867f071e219424681f30d163cdc12083c3119201b417b410f871e07cc246801f0bb20a94087829d04d606d46ea801f0bb21a1433f838f091a07cc3458f37036a100c17b410f8d1603c41c1805d0a0607e420140f781ee0e3c342868b0b2e07ca07bc0eb071e07cc3f18499220103ae048838f003e1a1433f8865091a07cc3458f3700260a848768221044e20e4390825f01d61f8c835811481d7092410a88b90276035c4248e7719d20d742ee87b10bde092c23a810e803f007c1c781f301d617fc2828507071e07cc342868b040a02fc12240eb81d6007c438838f091a07cc342867f0d163cdc02a813d022a0d2c7f140eb871e1f8c0f9401f871e2194246801f07ce03dc07586850cfe0e3c432868b1e6e045400c8285220103de075838f10ca07cc45f82ff09ea44a2075c38f03e60c1407580f6860b1a1433f838f091a07cc3458f3705ca34ec1828bc50b010c161c787a703e503de8cc8a7708bd007e263801f01ee211a17cc56913f50b4e35383491c99069e46b80d10bea0b4c30f402b837e41bc0d34025805600946578098808f022c657804685b717bc4644115822a14aa107c6550dd1058e0e2816283170dcc107404b8096062a056c2e1015906d635581b4854713342c0427f86de43fa0f7caeb04e62b9c0f7801084e72ba41398aeb0a361f6439187cd20be2bb432c8aa704860a1c429885511be0ee48728bc9078a17e42fd8e4e84e72bac57380110cce168c03c42479a3a3832121ca1f0bd62b9a0f7c1ef0bd60b5c50f41ef957a146c3e782390bd6178c50f89810d5a0e3c050827115ba0a8c15f411d842a00ca05dc7dd04e6091c05d827f048d02ee0e2811d0e1e156c1f786390aa23f1c05d83b5019e07bc5b7824284ff071408e82e10769091e01f811d0e1e00e42ad86ef0c5636e40108392823b34c4353811d0fba079446e81ed1e3e034208ec55b019a091c7a584c90239091e35380cd0ab619e408e84d1065a185c31583d6845321d4001407b890e01ea10ec03f1226243c0a2c079043a051416d8914828b09fc481839d0fc2051412381cf121615b448685c70451091e13f82470bde15f4114427f85f209fc48542f980220b5c48a90d50f9e08e41b183950fc215b4482890d0e7e108c484427f871e1ab413f8228848f244c1688902822f0c34123410f9386043c3e787cd0e7a417c08b8df705a22d7a17ac6ab0b2601d430f40ed81da35c2176c1bd19b50b9e06a8ee4824f059408c812683af0ec4352861f03ae1df216dc2db0cce168c44e898085b7244c008890e857f306c15f816782ce2082168c39d0771059e60d816716e20b443a88c1c85a347741ce87e103660ee486a87d90e460f144498369098a225c5d94167982e306c329866f0f9e059c3a6873d06d2297c1878313042a3f541368385072a0d8a164c1c521450afe0088c1482cf00fc565411b8dea059c08d852682d700fc001816a822b050409e81150a450aee01f813c812b1b3488f80948563452c1f04281807e2b32125c02d1fc61acc23e4237868a26da11ac7e91bdd02ae32086350cea0ccc2f9915d076e02ac13282f483d3140c1b341c186de328a0ddc5ef1eed06de25e823682fb45ec4c040d59aa200448654075807e22fc2cf81bb006603fc125823504a201d47298eeb1dea12444da407580ea167c35588bf037600cc130858102820354349875b02fa01540f5912d03d200ac0128e191246034c16f835d007101d630a8251049608d445f81bb0066134c26886030492) (q (ReplayFast.packedGroup 6 0x18042e5845b0a9e15340dc819b072a03ac1398c59167a22d46188b8d155a381c66c8573078a08cc071829500ed03ae8298b2d03622dfa06ac667009a00e407089f2804f009c06a80e10c5604e4010819e81ab035450886650c6e05a430085cb0886106c06b817701f50356332893917d1009e33289ed1406284401380eb0cce03543b440eb8b4a16a463240d581aa0c343328db31422198c38380d703be30444378c4a804f03ac3328db301aa2844333864f0c6e18047be80d70b9615fc22d844301ea10cc0138fc5208e2d040768c5c81eb2cc461a830d03b5009e2198027218a3f146258b3901db16f4208830d111d03ae06a8a110cce199415f8c07164e3044611830d0b4a077c06b40e18c7231b206ac03f019f2b3c508803f15e616943328ad909e2199c54d864f0622074406b40a781aa033c1e88d170d52029c0f281110c2d029e05380d5819e0f6c07c8346819f00fc067804d001623ba067c1e703d6029e35486011ae6029c09787a2814f343c3708cdf014d01fe44d80ea809b033c68a803f0022152c875897d012226541bd8307009a0ebc1ca866d058a1f3410a87450066381c6c7822d1ae6181c03f40cf807e033c1b7825f002225f4008854b0cda1f3c019873d007e19d40d480d50c96159484a81d9033635ea067c03f0016345400888e881974244430810510d9030e2c6821e817f043c26b81ff13dd02d618981ee8153036430f4099845e07bc2b682d11549025e33987cf0e7a0c4c4c24095905e39ac8444091875a182470f40418082056a045c0410f3d01de02091a280e7106441c4063817a43dc21640618bc627da02fc0d713f5017601f8e5080af34bc145828f1f29015604a8072809b013420a8ad4809b0c2c0a34041907a01048738832808300fc3e7874d0de6202a013c56920a613dc32f84330eb1007686a87d70e3215bc6ed87cd217637ac3f082cd0a6a083c754842b0bf900566b1817080170c1c0058015029a009c27284e709d6007401187c9111a0552013d0eb0d5a187c0d780410b3900760058015029a21240b784e709d6009c130801d0f5a00cc22f811e804f0c1c005801501fa184c27284e7004e09ac0548302804f053433b82550afe177416a862f0b5e455405981290fc6106a00ac05d02de002c02680550d5a364c5b180fd060e018402b8027002a0244095822b00bd01861d3858a80af0134005816f00aa1ab46c98b630cee000c1a0805680bf343430989c3048e25a44c18219141501760b7800b009a01543568d9316c6015c33b808b009a05bc005867700ba017c001812b1b51017e02e816f0016013402a86ad1b262d8c02b86770cd21404161812d06be00cc217805f05320e0202fc161064e09541f1405d82de002c02680550d5a364c5b1805701fa19dc1839091172e0174334850102c604b40f8886106be02d407c80330c3e10bc15a8e030bae0df202ec16f000604ac0304057828244e477240558dc219dc18386ad0d161a1c02080c3072a07140f882a9016a187c00185ef00aa05041bc8ee480ab00a428080fd1a8501360b7800b060e013402a80410186017c07c834721f101560b7800b1092013418380571b261ab45b180fd00ba43ac29282f700aa077403b82ec80bb05bc2808e1d0606147c7884057834a015c02e80f680af03d4078834721f202ca026c14105cd002e031816f0016013402b80970132018402b83070d5a1d4c68a835a80c30a6c0b7800300c202fc08d8f108133025c0b7800b009a015c031816f0722018422f409782de002c02680571dca05bc773406382de002c026805700c6192c06a8cca80c72124875816f0016013402b806303ca3c4414d816b02ca31f485c850d0232026432485390605018e875816f0016013402b829b060e1ab48488b971e22070c0b5812704160d6c307824c80af0a6c02b884900c60f3404b4055909201540314097860e1ab40ee814116ee3b6c15380470421018e14d83070d5a392c011868903ba459c108826b0482033c16f8b97211e113448d8dd10251015e14d830700c6015c72580c3038e022e89183410005018e325814080af0eac1e681c505360c1c1eb86ad0552050430f8ec100bd015614d83d6809b002c18386ad02de328c0598da903ba0844135828920e9002e183816f04c21dfc436805500ae002c2618c47008202cc88b80630cfe013476587ad0092419c87c8699049901363bf808b003a0134255812307ee36fa045c77f025612bc836801902ae0b9a005c05704aa3eec0b7877f04c20c1c078805d0102006c847808b214e12bc3098e831f3e40547f5800b204d022e130816f0efe21b4078808100320a0c18380638066284c884896880af05bc130877f02560c1c06780bd019a0174195886d060e025a02ac25500c63eea029c3a717a1012e0d481ee808f0c041b587c8808b004c01f8b46805332a40238029009e19a4280864b00a6012c3ef8113027e10043a08055007e3b2c13081f3050e092412d8fbb1dc60fac7b58e011d623d8c0228c3880ab097c023404b8cd2097c33a804b0535014e654800d0722014c33d836f038209fc164829a80a732a40238029009e19a4280864b0fbe04fc7658047009e004c28085290b821a0c0e0836f05f603fc15840479952004c0148047009e19a4280864b05fe0abc15b877f00aa014c35280ca80ab) (ReplayFast.packedGroup 6 0x417c016874d0ca20e3c0e680411a561f1c1d190930ba61522045c02d0d5e0e3c008804d01ae108c8bd81cd0ac60104506865113b638244e54087801a00440438a21060e1ab40268af5152e02842f6808b157d028651081ef0bee0c1c356804d15ea2bbc87387cd20be17b455f80a1083a0102050c3a30111021e18386ad001a01340088af501ae0e3c0578aef21ce1f3c3e687d70472417c38c808703de10740208ec901422b3455f840d1d6e14740e78e471aa102be006804d00222bd44c090d50f9a417c05781ef005a0c1c1c786ad009a2bd420e85e50082196c55f40af81ae0034356804d00222bd486a87cf04722a5c18080871986022e207891a810f00b41c786ad0ab20104008810d08462afc3cb8acc80bf0c4c187806880bb43543ec87230f9a417c3e7874d20d222ec8ee8d9d167e0b440dc82c701c613148d340558522424a020c0ff00aa1aac016805d0082015401f8ae3115a0c3c62585e30bd2314c5f786772306004c616802d1422197c33b91830026139c2d280d7119210cc2f781fd0d9e3d346d9405d8082017c477404180ba022c043806113f645b4412804113e5017602e89a6811700fc56f803f010e0174552806113f6015433987d90bd21c8c55d84e70ac62fd41464087807e01544f986730f9e022c01982151ca21cf43d98329064a0484312808708bd022e45f805480d31f6439187cf0e9a0a3459f91311275017e06b805f13ca27e44fa805513e617ac2f482c112be0b6c4e3405f80be01544fc916d007e19c43e7873d12f205bc63e834f024243244c8405f93f200fc4bc808b0c42275a02ac05d134e27c401f897900aa0854189871b0fb219cc4fc405593f200cc41289f300aa018407089fa80ab015433987cd20be20a44f985eb12be00a417f89e5236e27ec02f81d713ea17bc160405d815e01a402e8a6f0bd63102034c05d1b4e0174034814d189101764fc804d13f6017406a86e50065035645f80d480bb00b406a86af071e00fc56f805d0ac6178c0be40d5815e229401f81ef00d227e433987cd20be01344fd8363072a0ea41d3884d0bde30ec42d8215044502be06a858513f201344fd80fb015e27e433987d70e3201344fd87e1045e0e542f7858e815f03544fc804d13f601a408280af14ca1f843e88395039e4022082c5eb13e5035606a80ff93e617ac4af40d5805a035403480ff13f201344fd8651071e21d416282150d5a0c048bd803305fa21b4252849d09461ac4301836f00a6392a06ac0ff0b0a00fc03489f915be17ac50e836f001603540a240ff93ee178c4f940fb8d1e02fa06ed0111c4a113c80b408b824a275a034c9f900ab00444f9404380860d0c00889aa80870d0c008803f12fa0d0c01c88b7155a010c32b80110cde1f343a287d90e461f3c3a685c901f500ee01f8af4805b00b41348d92805b1a1c31586810c9618c40828c8d01ae374c016853b01ba106c24a84a1090e139c2a88dbb1b8a32cc26083f10c26178406d85eb0ece1b5c39385e308cd00b6082908101fe041464680550c26364c6eb8db10076374c265908f07fa06dc016862b0d021784325864d0c6214fc1298d5700d247440a18da519a21a44085406982de061404581b31a4d015607f8c8d020a1a1c325841b09420fd40e98487118e1f0c44d8d3f196633440ce8055057201a469340ff81fe360a082cc8d1b9a035c07f86810c3e041c315863108a604146d8410781fe1a0430f8ce3191a43a406b41058b5614ea07fc2651b25035e4df80d721ad03e6221863d0de1035e4e1814b01ae03e45d540fd83fa171a07cc9bf138600fc4098971133e0386328804081af035c4e2814d137a270c3d280e102760ba42b783950b4e1f42070c7a5029a013c06a803f028208dc1b78ee481ab0c0443a86ad06e2362c01187c9074e079c02980d31f4e35cc3218d8f0356323a030c0fd01f2035407086730f9e08e4010803f0d4a178c4c08a0f14da23b406b873f040601843f889ea81fb03e406a8bfe81f3276c01f80d501c219cc50487cd1062281c4be8d7d1972194c2d48a6d05fe23a40eb80d701f217bc08387f113d103e601f897d13e613cc44540d58042168a067c5630d4e1804273891b05a60c240d34077806608546928672804318dc333802100ee033c008803f009a2aa406a8a96819f00fc067807780ee199c00880f9132903ee8928661044a3d5a07cc077004218dc333801101aa01344d540f5955a057203bc0270d4e2e1401380bb0cca008431b86010b96110c3338f7d0afe03e46d98a1100ee035c0bb841b08663efc856903b0b7a1e1c6c2894501e903e63328027004230d42f48be90ac61a9c30084e7036a187c06b810104ce22e207acb49022e30d2010c66701c2009c31580f501f200848c040f98cce03840cf40f58cce03840b440ed8e763562070c04d007101de4f086670022276a013c6670cca193c013804d0072004403b82bf134619c43e6874501da2c9460f8c0501ea0384606856910ee13dc1f685bf1ead03d601380770c9e19c43e7873d0cce03b40088b25023a3562076c02700ee199c008828080ef199c013801100ee03ae01f897c80ef009c333801100ee193c33887cf0e7a00cc672899481ab3df4136912480ef199c0138011009a00e401f86650c9e18dc06a84f30ce21f3c3e687d904721e243a287230a32)))) (q (q (ReplayFast.packedGroup 6 0x1840088a0c802700e4008804f00a232e400989aa809f013c036407180c200440368e73141a2824021804f13f901b6036805880bf1f3c39e805e80db01b40088061141a4354038812101ae010c3e690bb06e600444b1807704c2099c8f3845c80ef0dcc00881931e2a05244f4866b0a6d01c6008803f1aa201b63108069807e00444be401389ce004a02ec6431a85016600889da80a300444fe404f997243543e6905f0f9e1d34008804b135646dc168839d13d21734448838919ea0102025d0d50fae1c643e7874d0e7a004401f897d187606a410a8fd504da0d441ca8f8d0046073c1b88c831aa200a44f4401da3860102009c6ab00e100462f48013002201da009c011007e25ca008c5e300a2012c00e804f0642004433987cf0e7a01a4238883713d606a400980290242234c0c58d390b620412028c5e300a219cc3e7823901ae21bc025801d009e1cf403482870bc60c4c4ef8835042e017476489ae80a319cc3e7873d009e06a409080d7047221bc0258051192e0182028c6730f9e1cf402781a90242012c00e8c971849012e02786730f9e1cf43e680410626012c2da80e08097004433987cf0472035c020873f003a01a42f189df005227aa024ce310aca012402583730a46095436d404b85ca03cc3bf868b193d0116428837303160a4a00ec6730f9e013c00e82151a45007603482ff0312007402280fd11910116008801d00d20bfc0c4806d009e011412a8011009e01b403482ff0312007433987d50e02011403780d706e60d0c1438fbb1fd63e7c15e80591b5e16dc39a845901ce0baa022c0d706e619cc3e7873d04d608fc0d48121032e01140fa8449032622e4274820a803b007403482ff031201b433b804f0642004445f8079005200d200ec269117e004403482ff03121d44058806d0b92035c02783210ce61f5c38c87cf0e7a01e462880290aca0104028801d01121354198804b02421494039885c81130adc3428152803b15940f9809f022a2c4c5e28121037e012c7ed801d11c501b633b806900220e3c0368875060221b40848fd505fa128c13780878322362c069407980c2013c190801100f21a8c0858087073a02ba043c85902cd01e6177804e80e319cc3ec8723167e36f4168404f807e01e4044803f002219cc3eb871900d202c40468751009e11d404e91c304e60c6c00b809f03d20d9c36e80d709de1354038858915a215bc563404f802201a401f8089011a1d440588677011e004c69c8087009e22bc311404f80d2004401f8089011a1d4404780131a7219dc07a8273009e02c404b8099015e17bc1ca80b70cd200c445180c902c247541b040978ce61f3c0208239012e278c2db8262811f022401f86730f9a42ec82f80d7130a01040478aab1d522692047cd9d23ba2034178408d8ce61f3482f8069011a023c5a38d0f1a42217c42791bb035a0f4a044c011011201a2057c3b9112217bc0874089871e0bec68c836f007e1ab4725800b07520e9c10e8d8f02da35cc069807880d301a400886730f9a417c35685e3022200fc1b78307001617ac08b89670112087412185e9143210740578040811301a400886730bc604442f5811712ce0c1c1b786ad0fae1c643e6905f00ee3e5c20e80410abe11d404483950166073c2c884d5062a1be208bc03f06de002c33987cf0e7a05344c088fd062608544048032822317ac034804d12d5038632a837680d300fc2f5895300d204441c98565011617ac4ab880501c225aa034c5eb00c225ac2f585e312a619cc3e7873d0bd60c3c189806912ad044601982150ce61f3c39e8313029d003e25791e7001d01ae0218045022207ac1b981e302be01ac311411385fa00ca022c111008a010c2478e7702be0dcc62740458086062c0898045044e0bec019809f097d01160218e4500860114018850b03c2079c8cf80d10882323a022c0450227044402181130fe2010408b8a0d0ada27f208bc5eb1f2e15b44b54113839e367c7cb89fc8223010c6548060821f15f4020410d84be002a084c6ad014101b62b180d4805b00b40364107805a042206cc02d01b10416016837c81ff00b420240fb805a11a207ac02d2305038e0168c7081ab00b43c840a9805a419204dc02d01350286016868c811700b46dc4087805a190c0c640558abe0102021c01100aa010c4ca4055801a021c05080550022013407187cf0e7a354431082dc80ab0154008804d1419015607a80a900820044045808721aa1f3c39e874d01aa22dc6ac812118fa01542ba87fe80ab015453340f5802226540088087011602a4020804d01c61f3c07a8277141903d639e8d590e9a317c02a8a7881c7435489f40a98022013450680a90f9a4352054c99514d22832050c0d50152004404580a1009a35ec2be840f141903560088994815f157c23a86f90aaa072417140a9809a00440548a0d015e01042b68c67037608ba054c809014300cc10a8011011603d4043408b810e022c0088033042a2ab44ca408b809a0044045800d015228344fe820d00820e3c764804d0022354450690d50f9e1cf411c82dd1a3e028402040a9805a022c1c78011009a0bec1bd8a0d0ca202bc35687c90046073c0f08395194e0ee42b685ef008217cc054833c815f00444fe40a1805a19e42af8c2a811700440268a0d010e022c008899514120c3486a87cf0f9a) (ReplayFast.packedGroup 6 0x8c7c6837b0195000e7c680b9039e3b24020838f06021ab4015800300c219d430b819b054e0252030c0110ada1b4202fc5e3003d016e00f80598bc6000202bc5e9000300045054051800223ba027c00114210136000821a809700041c6404980022782021c00102ed00f6000823a807700048654039800230ca01bc001164100d60008a5680670004561403180022fa2016c00113a100ae0008a02804b00044b4401f8002284a00cc001136100460008a16801f00044c14005800227b2001c99b0003000400c8033008615940028003007e00ac1b980250536003c135861b07260282007c001003200cc0078419082e009400f804300560dcc33987d50e02035c2b28011047a32a4024813106fd003e00080190066010c01585651e1a003c11e8cae801f0004015801900662df4012804306e6035c2b2800504d61874080800e804b00ac00291e700020064019804306e601ec0088025195e07ec7cf80351d0500960088830803f000400c8033008600ac1b98565000601ac00f8417083200b48468183004a149431c81591a424682016c001003200cc2b2802b00d6001400f84191aba08c4021837301ae00b4135861d117100b600080190066010c0158373053615940358005003e10646ae8231082e19cc3ea870101ae000c01f8011047a08fc12780490262390c03980310076039405c84e9006e01941c9827d2222022c08380570596065454186910b9d007e00080190066159400f810100860dcc18180d6803f006401980010aca00148f3807d0462007a015c003002200b477081f31ee2000400c8033007e0b942b2802b1e0e00ac001802d03e6004477080d704d20302015c003005a07cc0088ee1003200cc06b802b092a1dc413481be8057000400c8033000600b40f980111dc2035c2b28005007e09a421e83930136019c05e802a805b00640198001000a000c01f802d036a00e43a48e3a8073000400c8033007e0b9400186ab005a06d415180051b3238ea016c001003200cc021803909ce035c2b28005005a1e9c221800e805b00b400080190066106427386ab000a000c01f91e70102018c1c980a8805b000400c8033008600e401f82e5088e012c06b4005800a00cc00cc6730f9e004439e8215062603aa002c001008600a40028019005a035c2b2803d04c20404025c4e7117100f612f8004805b00440018ee103e6097c7b84019800200141108011106232ba002c0010aca012c88980430052121c0088005012608c4016801906e632bc7cf81fb006b099c063402d80860d0c06b88b91252094c1328bcf007a021200cc0010aca012c8898019005a010c014803f010203cc078867f0b4209a401a40058096006400086730faa1c0406b8565007e001402781150812115c213804d02e609a4741404d8efe0132027c0050002010c00c81bd0aca012c88988a3005a00fc1b98caf1b2a3a0c711823d054e0a946b48213066a38c47b04005800215940259113005a010c014806f000a0a9c02782ab009a0dcc13a8cae809f035c1188172809b00042b2804b005a010c01480d7000600442cb8ee103e604040df404b89ce1354339801100961f5c38c80031dc21644028404b803200040de804300521a7400f8bc50812135433987d50e02035c243828702de0dcc0a88458803f00040de80d70086159401f8f0d1eca14ac08a86390a0e0dcc0ac817f06050066000802d008600a406b8565000600fc008801900b6106404f80f7095e12b4118829f01b2007c060859b1dc10126786889f22260c64462402d800200b420c86850226443433d804300521594080804901020dcc657823d0136184407440498002159402180290202035c0248373013622e2024c0010aca010c014810101ae000c008809b166a3b840f981be80770dcc001826b047a04dc018402d8d0a4434021802d016200047b28d39107100b600085650cf61a1402180290202035c01f8dcf0a5601240164009892a324a001c0090082000401d8c510086000c33987cf0e7a00fc1b7874d009a000451181a902420f9c3598c27033222bc26f8f751ae60e54760836506b900ee01f804306de002c1838003000223d46c58eb9192d0026004804306de000c026803f0096479c3568307001608042a386730f9a417c00080110aca035c01d8ca901b6040403280a501b9012e001801112c600fc021836f00160c1c3568547001219cc3e6905f009a0004008803b1952036c7f682971d0900ee0088941083a2522004c0010d5e00242c0403984120002004c4e700860dbc0a6834300060f0400080330816081c7eb82610492096c7118fbb1cf23fac06f80090265000e021838f05f619cc1b787cf0e9a000c0258215007200ec157817904da214413d8338807719dc0258215071e000437180328073000c73980010052013401f801115ae00ec01c81ee8097000c73986730f9e1cf40008029009a00fc00880b506262b5c01d803985d20e547e84003800200a401f80030cee08a2001c0010052013401f801100720854001885718762332001c36f000200a401f8d95000500e61b7838f05f600fc0c480030c6a19041578187031d0006000801111d201a453680588027106c80740018026010c008806100da39cc50683c100960002009c0130b9201a400880390ce6017c4d5401380e2004450480130073)) (q (ReplayFast.packedGroup 5 0x2400386bd0079001e0048059003e180435280070b4618dc7be85cb001a15e401791a908fa187c0cd80cd199100366b980911a6e46a2003c00900b2007c3008007001a35cc0488d0d0b4641ac31c8f65004d00360048059003e001c352803f0cea168c5ad80268013016400f800700060bfc1a3800d0b4618e431b802700123d92006c0071c6a020c1da819a800f000402f86a50c02001c001800b1236171c17980c48017015c016400782ea015c05d8041000200fc003803300621d4401a84f7006e086402790dd01d9001e00385610c021a94273800b0c6e172c167846f065e39340e286168017343c3ca80ce800f343c0108795019e00f2001c6ad0602001c00184e700ea246a001c00700060c04021841b00163e3401182f501aa09a4235400b800e0c04356800b001a02e40f6874306021ab430f82e10002178c00f83470d6d003618086ad0016187c001841b0086001c006800110ea178c00f81af01a6068c0e58e7304d2014401d814103ee379a005c007071e21d418084e509d620bc16c888d1bf20c041c7800709d620bc272800b00060034739826900a205046da400b804622343e44007801a001c028800b0006035c1c783010d5a00ec0a08cd30142004c775841b094a01fc1fa849f10da097411a401381ae00042088048800f00041c7887506021ab458c810302da0714003861f01a6017a003c00706f6013c3568b19020607141c7816d000621d456980ab014202b40688d8f0996011c021841b0afe40e47e085c32081001e356838f00060dec43a8d15000e057c0c58b1902da014c08181c50602004c69c84e30c3e25bc07d40138d5a0e3c001837b10ea34540038b1902da014c1808047008a021c7d381ab00b9001e6ca804b0142157c02180128007003406b838f10ea0c043568ec90082000c014800705ae02fc1b7827f0382002c6cb83950752073c0278051054e05b40238e6b1db603e4043901709aa013421980c30071001e0018ec9001a0e3c18086ad0ac22cd4071833f000e452c3bf836f0535000e764800d071e0c0435680030ac22cd40718e7300a2002c00390fb0be60f442e38094800f001c7678cd705ca3b62001c003071e1ab400a8103002e216c05580a1054e44ac02d80a70e95005e00a86ad020607840f3887501a6016a00ac003001a035c1c7887506021ab4028800b07a2018c16c806110da1dfc00b861f00b603fc13886010c0643e438883c90146466400d8014802f000c006805100160184436877f07a20e3c356861301de02ac05082a7055a38d4051801702ca36d2030c00d021a0142001cf8d0046000c1bd8b9700c1018e12f8fd480c3) (q (ReplayFast.packedGroup 2 0x196401f800f001a000c45f80010bc6007c2f5800500121a5c3f287eb0e7a1d34391831306a200641e2828d042e1c22004c199001215b40154005807e003c18788bf0002178c00f83870e3e1fac0158257043e0074002400d800217ac012400980aa00242aa8040801311d4020400780b6168c3338059003e) (ReplayFast.packedGroup 0 0x2c0038011000600040274003801a000c1ce80188003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35909 : (runProg 6 (evenMask 217) (s35909,get4 s35909 0) p35909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h29 h30 h44 h46 h54 h64 h78 h84 h93 h108 h111 h116 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s35909 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4022,(R Z7733 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z821 1),(R (R Z5038 u14 14) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1701 65),Z5753,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2853 120),(R Z6783 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4462 u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1073 u93 93),(R (R Z5301 u114 114) u124 124),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1921,(R Z5992 u28 28),Z1921,Z1921⟩,⟨(R u126 Z3200 126),(R Z6996 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4783,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1223 120),Z5434,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2112 121),(R Z6256 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3441,(R (R Z7184 u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z575,(R (R Z4948 u14 14) u78 78),Z575,Z575⟩,⟨(R u29 Z1461 29),Z5621,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2426,Z6516,Z2426,Z2426⟩,⟨Z3689,(R (R Z7475 u44 44) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4086 u14 14) u78 78),(R (R Z7760 u28 28) u111 111),(R u65 Z26 65)⟩,⟨(R u84 Z891 84),(R Z5202 u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5775 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u57 Z2940 57),(R Z6843 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4602 u115 115),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1107,Z5341,Z1107,Z1107⟩,⟨Z1963,Z6056,Z1963,Z1963⟩,⟨(R Z3261 u111 111),Z7047,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z440,Z4828,Z440,Z440⟩,⟨Z1288,(R Z5462 u124 124),Z1288,Z1288⟩,⟨Z2180,Z6324,Z2180,Z2180⟩,⟨Z3503,Z7267,Z3503,Z3503⟩⟩,⟨⟨Z638,(R (R Z4980 u14 14) u78 78),Z638,Z638⟩,⟨Z1560,Z5649,Z1560,Z1560⟩,⟨(R Z2506 u108 108),Z6582,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3753,Z7532,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4212,(R (R Z7814 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R Z969 u115 115),(R Z5247 u100 100),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1802,(R Z5817 u114 114),Z1802,Z1802⟩,⟨(R u121 Z2960 121),(R (R (R Z6878 u44 44) u108 108) u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4667 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R Z5368 u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z6118,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3326,Z7089,Z3326,Z3326⟩⟩,⟨⟨(R Z489 u78 78),(R Z4883 u114 114),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1340,(R Z5492 u124 124),Z1340,Z1340⟩,⟨(R Z2239 u108 108),(R Z6392 u111 111),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3569,(R Z7353 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4998 u14 14) u78 78) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1606,(R (R Z5678 u100 100) u124 124),Z1606,Z1606⟩,⟨Z2630,Z6652,Z2630,Z2630⟩,⟨Z3830,(R (R Z7608 u44 44) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5271 u114 114),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1885,(R Z5848 u124 124),Z1885,Z1885⟩,⟨(R u57 Z3033 57),Z6939,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4740 u14 14) u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z5392 u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2055 u56 56),(R Z6196 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3382,Z7127,Z3382,Z3382⟩⟩,⟨⟨Z535,(R (R Z4930 u14 14) u78 78),Z535,Z535⟩,⟨Z1390,(R (R Z5592 u100 100) u114 114),Z1390,Z1390⟩,⟨(R u126 Z2386 126),(R Z6456 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3616,Z7428,Z3616,Z3616⟩⟩,⟨⟨Z790,(R (R (R Z5019 u14 14) u78 78) u124 124),Z790,Z790⟩,⟨Z1654,Z5716,Z1654,Z1654⟩,⟨(R Z2770 u118 118),Z6725,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3880,(R Z7675 u111 111),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4058 u14 14) u78 78),(R Z7741 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5043 u14 14) u78 78) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,Z5760,Z1712,Z1712⟩,⟨(R u120 Z2860 120),Z6788,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4479 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5308 u124 124),Z1077,Z1077⟩,⟨Z1925,Z6008,Z1925,Z1925⟩,⟨(R u126 Z3206 126),(R (R Z7005 u44 44) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4789,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5438 u115 115),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2121 121),Z6270,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3469,(R (R Z7198 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z583,(R (R (R Z4954 u14 14) u78 78) u100 100),Z583,Z583⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5630 u124 124),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6532,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3708,Z7494,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4092 u14 14) u78 78),Z7769,(R u65 Z30 65)⟩,⟨(R u84 Z904 84),Z5212,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1766,(R Z5790 u114 114),Z1766,Z1766⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6848,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z298 u78 78),Z4633,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1114,(R Z5346 u114 114),Z1114,Z1114⟩,⟨(R Z1973 u118 118),Z6072,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 Z3294 126),Z7062,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4843 u100 100) u114 114),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5472,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2187,(R (R Z6336 u44 44) u108 108),Z2187,Z2187⟩,⟨Z3519,(R (R Z7279 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4984 u14 14) u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1585,(R (R Z5657 u100 100) u114 114),Z1585,Z1585⟩,⟨(R u57 Z2518 57),(R Z6592 u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3759,(R (R Z7553 u44 44) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4240,(R (R (R Z7837 u44 44) u108 108) u111 111),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5258,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5824 u114 114),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u121 Z2964 121),Z6888,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4686 u114 114) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),Z5374,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),Z6128,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3341,Z7100,Z3341,Z3341⟩⟩,⟨⟨Z493,(R Z4893 u114 114),Z493,Z493⟩,⟨(R Z1364 u28 28),(R (R Z5497 u114 114) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2308,(R Z6412 u28 28),Z2308,Z2308⟩,⟨Z3579,(R Z7367 u111 111),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5005 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5683 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2719,(R Z6664 u111 111),Z2719,Z2719⟩,⟨Z3840,(R (R Z7619 u44 44) u108 108),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4341,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5280 u115 115),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1895,(R (R Z5868 u115 115) u124 124),Z1895,Z1895⟩,⟨(R u121 Z3060 121),Z6964,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4745 u14 14) u78 78) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5398 u115 115),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u120 Z2072 120),Z6208,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3388,Z7146,Z3388,Z3388⟩⟩,⟨⟨Z543,(R (R (R Z4935 u14 14) u78 78) u124 124),Z543,Z543⟩,⟨Z1421,(R Z5606 u124 124),Z1421,Z1421⟩,⟨Z2402,Z6470,Z2402,Z2402⟩,⟨Z3632,(R Z7444 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z802,(R (R (R Z5023 u14 14) u78 78) u114 114),Z802,Z802⟩,⟨Z1658,(R Z5723 u124 124),Z1658,Z1658⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6741,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3885,(R Z7692 u28 28),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4072 u14 14) u78 78),(R (R Z7745 u28 28) u111 111),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R (R (R Z5049 u14 14) u78 78) u115 115) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,(R Z5766 u124 124),Z1726,Z1726⟩,⟨(R u120 (R u116 Z2909 116) 120),(R (R Z6802 u44 44) u108 108),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4554,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u54 Z1083 54),Z5316,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1937,(R Z6020 u111 111),Z1937,Z1937⟩,⟨Z3231,(R (R Z7027 u44 44) u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z418 65),Z4795,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5443 u100 100),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u121 Z2128 121),(R Z6284 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3473,Z7232,Z3473,Z3473⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4958 u14 14) u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 Z1544 126),(R Z5636 u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6552 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3715,Z7506,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4100 u14 14) u78 78) u114 114),(R (R Z7778 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z932,Z5221,Z932,Z932⟩,⟨Z1771,(R Z5796 u114 114),Z1771,Z1771⟩,⟨(R u121 Z2952 121),Z6857,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4646,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1125 u118 118),(R Z5354 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1977,Z6084,Z1977,Z1977⟩,⟨Z3317,(R Z7072 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z470,Z4855,Z470,Z470⟩,⟨Z1325,(R Z5479 u124 124),Z1325,Z1325⟩,⟨Z2202,Z6356,Z2202,Z2202⟩,⟨Z3545,Z7294,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4989 u14 14) u78 78) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1597,(R Z5662 u100 100),Z1597,Z1597⟩,⟨(R (R Z2556 u114 114) u115 115),(R (R Z6614 u44 44) u108 108),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨Z3764,(R (R Z7563 u44 44) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4278,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1004 84),(R Z5262 u114 114),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1825,(R Z5831 u115 115),Z1825,Z1825⟩,⟨(R u57 Z3019 57),Z6895,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4702 u115 115) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),Z5381,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R (R Z6154 u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3355,Z7107,Z3355,Z3355⟩⟩,⟨⟨Z512,(R Z4903 u124 124),Z512,Z512⟩,⟨Z1373,(R Z5502 u115 115),Z1373,Z1373⟩,⟨(R Z2342 u111 111),Z6424,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3595,(R (R Z7384 u44 44) u108 108),Z3595,Z3595⟩⟩,⟨⟨Z768,(R (R (R Z5010 u14 14) u78 78) u124 124),Z768,Z768⟩,⟨Z1638,(R (R (R Z5693 u100 100) u114 114) u115 115),Z1638,Z1638⟩,⟨(R u54 Z2729 54),Z6688,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3860,(R Z7633 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z156,Z4356,Z156,Z156⟩,⟨(R u29 Z1032 29),(R Z5286 u114 114),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1902,Z5960,Z1902,Z1902⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6978 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4750 u14 14) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1209 84),(R Z5404 u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2086 57),(R (R Z6220 u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3417,(R (R Z7159 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z547,(R (R (R Z4940 u14 14) u78 78) u100 100),Z547,Z547⟩,⟨Z1426,Z5610,Z1426,Z1426⟩,⟨Z2409,(R Z6484 u111 111),Z2409,Z2409⟩,⟨Z3649,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z5029 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u1 Z1672 1),Z5731,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2836,(R Z6754 u28 28),Z2836,Z2836⟩,⟨Z3947,Z7705,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4081 u14 14) u78 78),(R Z7753 u28 28),(R u65 Z22 65)⟩,⟨Z882,Z5197,Z882,Z882⟩,⟨Z1756,Z5770,Z1756,Z1756⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6839 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨Z270,(R Z4570 u115 115),Z270,Z270⟩,⟨(R u54 Z1095 54),Z5323,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1954,Z6040,Z1954,Z1954⟩,⟨Z3255,Z7041,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z427 65),(R Z4807 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z5455,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6304,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3495,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z599,(R (R Z4962 u14 14) u78 78),Z599,Z599⟩,⟨(R u29 Z1555 29),(R (R Z5641 u114 114) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2502 u108 108) u111 111),(R Z6568 u28 28),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨Z3735,(R (R Z7518 u44 44) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4113 u14 14) u78 78) u124 124),(R (R Z7799 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R Z5241 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1787,(R Z5807 u115 115),Z1787,Z1787⟩,⟨(R u121 Z2956 121),Z6869,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4654 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R Z5362 u100 100),Z1129,Z1129⟩,⟨(R u7 Z1987 7),Z6104,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3321,(R (R Z7078 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z482,Z4875,Z482,Z482⟩,⟨Z1336,(R Z5486 u124 124),Z1336,Z1336⟩,⟨Z2235,Z6372,Z2235,Z2235⟩,⟨Z3550,(R (R Z7316 u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4993 u14 14) u78 78) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1602 u93 93),(R Z5672 u100 100),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6636,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3818,(R Z7590 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4294 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),Z5267,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5838 u114 114) u115 115),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z3029 57),(R (R Z6913 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4734 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R Z5388 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z6180,Z2041,Z2041⟩,⟨Z3373,Z7120,Z3373,Z3373⟩⟩,⟨⟨Z519,(R (R (R Z4925 u14 14) u78 78) u100 100),Z519,Z519⟩,⟨Z1385,(R Z5587 u100 100),Z1385,Z1385⟩,⟨(R Z2347 u111 111),(R (R Z6436 u44 44) u108 108),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3610,Z7405,Z3610,Z3610⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z5014 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1644,(R (R Z5701 u100 100) u115 115),Z1644,Z1644⟩,⟨Z2761,(R (R Z6700 u44 44) u108 108),Z2761,Z2761⟩,⟨Z3864,(R (R Z7656 u44 44) u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4437,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1056,(R Z5292 u114 114),Z1056,Z1056⟩,⟨Z1911,Z5976,Z1911,Z1911⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6988 u44 44) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4776,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1217 120),Z5414,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2097 57),Z6240,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3427,(R (R Z7169 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4944 u14 14) u78 78),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1434 84),(R Z5615 u124 124),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2417,Z6500,Z2417,Z2417⟩,⟨Z3661,(R (R Z7464 u44 44) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R Z810 u78 78),(R (R (R Z5034 u14 14) u78 78) u124 124),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u65 Z1694 65),(R Z5742 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2842,Z6759,Z2842,Z2842⟩,⟨(R (R Z3975 u14 14) u78 78),(R (R Z7719 u44 44) u108 108),(R (R Z3975 u14 14) u78 78),(R (R Z3975 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4042 u124 124),(R Z7735 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5040 u14 14) u78 78) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z5754,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2854 120),Z6785,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4467,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1074 u93 93),(R Z5302 u114 114),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1922,Z5996,Z1922,Z1922⟩,⟨(R u126 Z3202 126),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4786,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1224 120),Z5435,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2115 121),Z6260,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3443,(R Z7185 u111 111),Z3443,Z3443⟩⟩,⟨⟨Z577,(R (R (R Z4950 u14 14) u78 78) u124 124),Z577,Z577⟩,⟨(R u29 Z1464 29),Z5624,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2427,(R (R Z6518 u44 44) u108 108),Z2427,Z2427⟩,⟨Z3691,(R (R Z7479 u44 44) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4087 u14 14) u78 78),(R Z7762 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z892 84),Z5204,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1763 u114 114),(R (R Z5777 u114 114) u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z2941 57),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4614 u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1108,Z5342,Z1108,Z1108⟩,⟨Z1965,Z6060,Z1965,Z1965⟩,⟨(R Z3263 u111 111),(R (R Z7049 u44 44) u108 108),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z450,Z4837,Z450,Z450⟩,⟨Z1296,Z5463,Z1296,Z1296⟩,⟨(R Z2183 u108 108),Z6328,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3505,(R (R Z7268 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4981 u14 14) u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u29 Z1566 29),(R Z5652 u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2507,Z6584,Z2507,Z2507⟩,⟨Z3754,(R (R Z7535 u44 44) u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4232 u114 114),(R (R Z7823 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z997 84),(R Z5249 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1813 u100 100),Z5819,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2961 121),(R (R Z6880 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4670,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R Z5371 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z6120,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3333,Z7095,Z3333,Z3333⟩⟩,⟨⟨Z490,(R Z4887 u124 124),Z490,Z490⟩,⟨Z1341,Z5493,Z1341,Z1341⟩,⟨(R (R Z2240 u108 108) u111 111),Z6400,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3570,(R Z7356 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5000 u14 14) u78 78) u100 100) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1614,(R Z5679 u100 100),Z1614,Z1614⟩,⟨Z2632,Z6656,Z2632,Z2632⟩,⟨Z3833,Z7612,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4320,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1013 84),Z5273,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1888,(R Z5852 u124 124),Z1888,Z1888⟩,⟨(R u57 Z3034 57),Z6940,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4742 u14 14) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1177,(R Z5395 u124 124),Z1177,Z1177⟩,⟨(R u120 Z2059 120),Z6200,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3384,(R Z7128 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z538,(R (R (R Z4931 u14 14) u78 78) u114 114),Z538,Z538⟩,⟨Z1391,(R Z5597 u100 100),Z1391,Z1391⟩,⟨(R u126 Z2388 126),Z6460,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3618,(R Z7434 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z791,(R (R Z5020 u14 14) u78 78),Z791,Z791⟩,⟨Z1655,Z5717,Z1655,Z1655⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z6727 u44 44) u108 108),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3881,Z7677,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4059 u14 14) u78 78),(R Z7742 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R (R (R (R Z5045 u14 14) u78 78) u114 114) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1714,Z5761,Z1714,Z1714⟩,⟨Z2865,(R (R Z6789 u44 44) u108 108),Z2865,Z2865⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4486 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z5309,Z1079,Z1079⟩,⟨(R u54 Z1927 54),Z6012,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u126 Z3209 126),Z7009,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4791,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1228 120),Z5439,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2123 121),Z6272,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3470,Z7208,Z3470,Z3470⟩⟩,⟨⟨Z584,(R (R Z4955 u14 14) u78 78),Z584,Z584⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5631,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6536 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3710,(R (R Z7497 u44 44) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4097 u14 14) u78 78) u114 114),Z7771,(R u65 Z31 65)⟩,⟨(R Z915 u114 114),Z5214,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1767,Z5792,Z1767,Z1767⟩,⟨(R u121 Z2949 121),Z6849,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4636,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1116,(R Z5347 u115 115),Z1116,Z1116⟩,⟨(R Z1974 u118 118),Z6074,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7064 u44 44) u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4847 u100 100) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1317,Z5473,Z1317,Z1317⟩,⟨(R Z2188 u108 108),(R Z6340 u111 111),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3521,(R (R Z7283 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z705,(R (R (R Z4985 u14 14) u78 78) u114 114),Z705,Z705⟩,⟨Z1586,(R (R Z5658 u100 100) u115 115),Z1586,Z1586⟩,⟨(R u57 Z2521 57),Z6600,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3760,(R Z7554 u111 111),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4248 u124 124),(R (R Z7839 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z1001 84),Z5259,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1817 u115 115),(R (R Z5826 u114 114) u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6889,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4688 u114 114) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),Z5375,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),(R Z6130 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3351,Z7101,Z3351,Z3351⟩⟩,⟨⟨Z496,(R Z4894 u115 115),Z496,Z496⟩,⟨(R Z1365 u28 28),(R Z5498 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,Z6416,Z2310,Z2310⟩,⟨Z3589,Z7370,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5006 u14 14) u78 78) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1633,(R Z5686 u100 100),Z1633,Z1633⟩,⟨(R u54 Z2722 54),Z6672,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3854,(R (R Z7623 u44 44) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4348 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1017 84),Z5281,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1897,(R Z5871 u124 124),Z1897,Z1897⟩,⟨(R (R Z3069 u115 115) u124 124),(R (R Z6967 u44 44) u108 108),(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4746 u14 14) u78 78) u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5401 u124 124),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u120 Z2076 120),Z6212,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3412,(R (R Z7148 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z544,(R (R Z4936 u14 14) u78 78),Z544,Z544⟩,⟨(R u84 Z1422 84),Z5607,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2403,Z6472,Z2403,Z2403⟩,⟨Z3642,(R Z7445 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z803,(R (R Z5025 u14 14) u78 78),Z803,Z803⟩,⟨Z1659,(R Z5726 u114 114),Z1659,Z1659⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6742,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3886,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4073 u14 14) u78 78) u100 100),(R Z7749 u28 28),(R u65 Z19 65)⟩,⟨Z859,(R (R (R Z5052 u14 14) u78 78) u124 124),Z859,Z859⟩,⟨Z1729,Z5767,Z1729,Z1729⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R Z6814 u44 44) u108 108),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z247,Z4561,Z247,Z247⟩,⟨Z1088,Z5317,Z1088,Z1088⟩,⟨(R u54 Z1943 54),Z6028,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7031 u44 44) u108 108) u111 111),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4797 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R (R Z5448 u100 100) u114 114),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2131,Z6292,Z2131,Z2131⟩,⟨Z3488,(R (R Z7234 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4959 u14 14) u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1547 u78 78) u93 93),Z5637,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2495,(R (R (R Z6554 u28 28) u44 44) u108 108),Z2495,Z2495⟩,⟨Z3716,(R (R Z7508 u44 44) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4103 u14 14) u78 78) u115 115),(R (R Z7783 u44 44) u108 108),Z35⟩,⟨Z935,Z5236,Z935,Z935⟩,⟨Z1773,(R Z5800 u124 124),Z1773,Z1773⟩,⟨(R u121 Z2953 121),(R (R Z6859 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4648,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u118 118),(R Z5355 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1981 7),(R (R Z6086 u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3318,Z7074,Z3318,Z3318⟩⟩,⟨⟨Z476,(R Z4857 u124 124),Z476,Z476⟩,⟨Z1326,Z5480,Z1326,Z1326⟩,⟨Z2207,Z6360,Z2207,Z2207⟩,⟨Z3546,Z7301,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4990 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1598,(R (R Z5666 u100 100) u114 114),Z1598,Z1598⟩,⟨(R u54 Z2566 54),(R Z6620 u111 111),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3776,Z7572,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4285,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5263 u115 115),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1831,(R Z5833 u124 124),Z1831,Z1831⟩,⟨(R u57 Z3020 57),(R (R Z6897 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z334,Z4718,Z334,Z334⟩,⟨(R u71 Z1163 71),Z5382,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),(R (R Z6156 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3357,Z7110,Z3357,Z3357⟩⟩,⟨⟨Z514,(R (R Z4921 u14 14) u78 78),Z514,Z514⟩,⟨Z1375,(R Z5504 u124 124),Z1375,Z1375⟩,⟨(R Z2344 u111 111),Z6428,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3596,(R (R Z7388 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z775,(R (R Z5011 u14 14) u78 78),Z775,Z775⟩,⟨Z1639,(R (R Z5694 u100 100) u114 114),Z1639,Z1639⟩,⟨Z2732,(R (R (R Z6690 u44 44) u108 108) u111 111),Z2732,Z2732⟩,⟨Z3861,(R (R Z7639 u44 44) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4362 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u29 Z1038 29),(R Z5287 u115 115),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1903,Z5964,Z1903,Z1903⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6982 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4768,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1212 120),(R (R Z5406 u114 114) u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2089 57),(R Z6224 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3422,Z7162,Z3422,Z3422⟩⟩,⟨⟨Z548,(R (R Z4941 u14 14) u78 78),Z548,Z548⟩,⟨(R u84 Z1428 84),(R Z5611 u114 114),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2412,Z6492,Z2412,Z2412⟩,⟨Z3651,(R (R Z7457 u44 44) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R Z807 u78 78),(R (R (R Z5030 u14 14) u78 78) u114 114),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u1 Z1674 1),(R Z5732 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2837,Z6756,Z2837,Z2837⟩,⟨(R Z3967 u124 124),(R (R Z7708 u44 44) u108 108),(R Z3967 u124 124),(R Z3967 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4082 u14 14) u78 78),(R Z7754 u28 28),(R u65 Z23 65)⟩,⟨Z884,Z5198,Z884,Z884⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5772 u124 124),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6840 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R Z271 u14 14),Z4594,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1103,(R Z5325 u124 124),Z1103,Z1103⟩,⟨Z1957,Z6044,Z1957,Z1957⟩,⟨(R Z3258 u111 111),(R Z7043 u28 28),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u65 Z428 65),Z4809,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),Z5456,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6308,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3498,(R (R Z7261 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u29 Z615 29),(R (R (R Z4964 u14 14) u78 78) u124 124),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u29 Z1556 29),(R Z5642 u114 114),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2503 u108 108) u111 111),Z6572,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3737,(R Z7524 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4114 u14 14) u78 78) u124 124),Z7802,(R u1 Z39 1)⟩,⟨Z943,Z5243,Z943,Z943⟩,⟨Z1788,(R Z5810 u115 115),Z1788,Z1788⟩,⟨(R u121 Z2957 121),(R (R Z6870 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4658,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z5365,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z6108,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3322,Z7081,Z3322,Z3322⟩⟩,⟨⟨Z486,Z4876,Z486,Z486⟩,⟨Z1337,Z5487,Z1337,Z1337⟩,⟨(R (R Z2236 u108 108) u111 111),Z6376,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3563,Z7337,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4994 u14 14) u78 78) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1603 u93 93),(R Z5673 u100 100),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2625,(R (R Z6638 u44 44) u108 108),Z2625,Z2625⟩,⟨Z3821,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z87,(R Z4306 u124 124),Z87,Z87⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5268,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1871,(R Z5839 u114 114),Z1871,Z1871⟩,⟨(R u57 Z3030 57),Z6920,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4735 u14 14) u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5389,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,Z6184,Z2052,Z2052⟩,⟨Z3375,Z7121,Z3375,Z3375⟩⟩,⟨⟨Z522,(R (R Z4926 u14 14) u78 78),Z522,Z522⟩,⟨Z1387,(R Z5588 u100 100),Z1387,Z1387⟩,⟨(R u126 Z2377 126),(R Z6440 u111 111),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3613,(R (R Z7407 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z5015 u14 14) u78 78) u114 114),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1649,(R (R Z5707 u100 100) u124 124),Z1649,Z1649⟩,⟨(R Z2766 u118 118),(R Z6708 u111 111),(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3866,Z7667,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4453,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1062,Z5294,Z1062,Z1062⟩,⟨Z1914,Z5980,Z1914,Z1914⟩,⟨(R u126 Z3195 126),(R Z6993 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4778 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1219 84),(R Z5431 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2099 57),Z6244,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3428,Z7179,Z3428,Z3428⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4945 u14 14) u78 78),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1437 84),Z5616,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2418,Z6506,Z2418,Z2418⟩,⟨Z3663,Z7468,Z3663,Z3663⟩⟩,⟨⟨Z811,(R (R Z5035 u14 14) u78 78),Z811,Z811⟩,⟨(R u65 Z1695 65),(R Z5743 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2843,(R (R Z6760 u44 44) u108 108),Z2843,Z2843⟩,⟨(R (R Z3976 u14 14) u78 78),(R (R Z7723 u44 44) u108 108),(R (R Z3976 u14 14) u78 78),(R (R Z3976 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4053 u14 14) u78 78),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R Z5041 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),(R Z5755 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2855 120),Z6786,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4468,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1075 u93 93),(R Z5303 u115 115),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1923,Z6000,Z1923,Z1923⟩,⟨(R u126 Z3203 126),(R (R Z6998 u28 28) u111 111),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4787 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1225 84),Z5436,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2117 121),Z6264,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3445,(R Z7192 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z578,(R (R Z4951 u14 14) u78 78),Z578,Z578⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5625,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2454,(R (R Z6520 u44 44) u108 108),Z2454,Z2454⟩,⟨Z3696,(R (R (R Z7483 u44 44) u108 108) u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4089 u14 14) u78 78),(R (R (R (R Z7763 u28 28) u44 44) u108 108) u111 111),(R u65 Z28 65)⟩,⟨(R u84 Z901 84),Z5209,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5785,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u57 Z2946 57),(R (R Z6845 u28 28) u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z296,Z4624,Z296,Z296⟩,⟨Z1110,Z5344,Z1110,Z1110⟩,⟨Z1968,(R Z6064 u28 28),Z1968,Z1968⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7052,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z456,(R Z4838 u100 100),Z456,Z456⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5467 u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2185 u108 108),Z6332,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3506,Z7273,Z3506,Z3506⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4982 u14 14) u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1578,(R Z5653 u100 100),Z1578,Z1578⟩,⟨(R u57 Z2509 57),(R (R Z6586 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3756,(R (R Z7548 u44 44) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4236 u115 115),(R (R (R Z7827 u44 44) u108 108) u111 111),(R u1 Z44 1)⟩,⟨(R u84 Z998 84),(R (R Z5252 u100 100) u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5821 u124 124),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u121 Z2962 121),Z6884,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4676 u114 114) u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),Z5372,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z6124,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3337,Z7096,Z3337,Z3337⟩⟩,⟨⟨(R Z491 u78 78),Z4888,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1358,(R (R Z5494 u114 114) u115 115),Z1358,Z1358⟩,⟨(R Z2241 u111 111),Z6404,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3572,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5001 u14 14) u78 78) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5680 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2633,(R (R Z6658 u44 44) u108 108),Z2633,Z2633⟩,⟨Z3835,(R (R Z7614 u44 44) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4328,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5277,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1893,(R (R Z5858 u114 114) u124 124),Z1893,Z1893⟩,⟨(R u121 Z3056 121),Z6953,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4743 u14 14) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,Z5396,Z1182,Z1182⟩,⟨(R u120 Z2064 120),Z6204,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3385,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z540,(R (R (R Z4932 u14 14) u78 78) u115 115),Z540,Z540⟩,⟨Z1392,Z5599,Z1392,Z1392⟩,⟨(R u126 Z2391 126),Z6464,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3619,Z7437,Z3619,Z3619⟩⟩,⟨⟨Z794,(R (R Z5021 u14 14) u78 78),Z794,Z794⟩,⟨Z1656,(R Z5719 u114 114),Z1656,Z1656⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6738 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3882,(R (R (R Z7682 u44 44) u108 108) u111 111),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4060 u14 14) u78 78),(R Z7743 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5046 u14 14) u78 78) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,(R Z5762 u114 114),Z1723,Z1723⟩,⟨Z2866,(R Z6796 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4492 u100 100) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u54 Z1080 54),(R Z5312 u124 124),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1928,(R (R Z6014 u44 44) u108 108),Z1928,Z1928⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z7018 u44 44) u108 108),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4792,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1239 57),(R Z5441 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z6276,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3471,(R (R Z7211 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨Z589,(R (R Z4956 u14 14) u78 78),Z589,Z589⟩,⟨(R u126 Z1539 126),(R Z5632 u114 114),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6544 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3712,(R Z7502 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4098 u14 14) u78 78) u114 114),(R (R Z7772 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z917,(R Z5216 u114 114),Z917,Z917⟩,⟨Z1768,(R Z5794 u124 124),Z1768,Z1768⟩,⟨(R u121 Z2950 121),Z6851,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4644 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1119,Z5348,Z1119,Z1119⟩,⟨(R Z1975 u118 118),Z6076,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7070,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z463 u14 14),Z4849,(R Z463 u14 14),(R Z463 u14 14)⟩,⟨Z1320,(R Z5475 u114 114),Z1320,Z1320⟩,⟨Z2189,Z6348,Z2189,Z2189⟩,⟨Z3522,(R (R (R Z7287 u44 44) u108 108) u111 111),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4986 u14 14) u78 78) u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1588,(R Z5659 u100 100),Z1588,Z1588⟩,⟨(R u121 Z2550 121),Z6602,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3762,(R (R Z7557 u44 44) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4252,(R (R (R Z7843 u44 44) u108 108) u111 111),(R u65 Z65 65)⟩,⟨(R u84 Z1002 84),Z5260,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1819,(R Z5827 u114 114),Z1819,Z1819⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6890,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4692 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R Z5376 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),Z6136,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3352,(R (R Z7103 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z499,(R Z4899 u124 124),Z499,Z499⟩,⟨Z1370,(R Z5499 u115 115),Z1370,Z1370⟩,⟨(R (R Z2316 u46 46) u61 61),Z6420,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3591,(R (R Z7373 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R Z5007 u14 14) u78 78) u115 115),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1635,(R (R Z5687 u100 100) u114 114),Z1635,Z1635⟩,⟨(R u54 Z2723 54),(R (R Z6674 u44 44) u108 108),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3858,(R (R (R Z7627 u44 44) u108 108) u111 111),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4354,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,Z5284,Z1023,Z1023⟩,⟨Z1898,Z5956,Z1898,Z1898⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z6972 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4747 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5402,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2078 u100 100),Z6216,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3413,Z7151,Z3413,Z3413⟩⟩,⟨⟨Z545,(R (R Z4937 u14 14) u78 78),Z545,Z545⟩,⟨Z1423,Z5608,Z1423,Z1423⟩,⟨Z2404,Z6476,Z2404,Z2404⟩,⟨Z3644,(R Z7446 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z804,(R (R (R Z5027 u14 14) u78 78) u124 124),Z804,Z804⟩,⟨(R u1 Z1663 1),Z5728,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6743,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z3931,(R (R Z7694 u28 28) u111 111),Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4074 u14 14) u78 78) u100 100),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z864,(R (R Z5053 u14 14) u78 78),Z864,Z864⟩,⟨Z1734,(R Z5768 u114 114),Z1734,Z1734⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6823,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R Z268 u14 14),Z4562,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u54 Z1089 54),Z5319,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1951,Z6032,Z1951,Z1951⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7033 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4798,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5453 u100 100),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2136,Z6296,Z2136,Z2136⟩,⟨Z3489,Z7241,Z3489,Z3489⟩⟩,⟨⟨(R Z597 u108 108),(R (R (R Z4960 u14 14) u78 78) u114 114),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1553,(R (R Z5638 u114 114) u115 115),Z1553,Z1553⟩,⟨Z2500,(R (R (R Z6556 u28 28) u44 44) u108 108),Z2500,Z2500⟩,⟨Z3719,(R Z7512 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4105 u14 14) u78 78),(R (R Z7787 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),Z5237,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1779,(R (R Z5805 u114 114) u124 124),Z1779,Z1779⟩,⟨(R u121 Z2954 121),Z6863,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4649 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1127 u118 118),(R Z5356 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1984 7),(R Z6092 u111 111),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3319,Z7075,Z3319,Z3319⟩⟩,⟨⟨Z480,Z4868,Z480,Z480⟩,⟨Z1328,Z5481,Z1328,Z1328⟩,⟨(R Z2210 u44 44),(R Z6364 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3547,(R (R Z7303 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4991 u14 14) u78 78) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1600 u93 93),(R (R Z5670 u100 100) u124 124),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u54 Z2567 54),Z6628,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3786,Z7581,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4287,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5264,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5834,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z3021 57),Z6900,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4720,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5383,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z6172,Z2030,Z2030⟩,⟨Z3359,Z7112,Z3359,Z3359⟩⟩,⟨⟨Z515,(R (R Z4922 u14 14) u78 78),Z515,Z515⟩,⟨Z1378,Z5505,Z1378,Z1378⟩,⟨(R Z2345 u111 111),Z6432,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3606,(R (R (R Z7392 u44 44) u108 108) u111 111),Z3606,Z3606⟩⟩,⟨⟨Z777,(R (R Z5012 u14 14) u78 78),Z777,Z777⟩,⟨Z1640,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1640,Z1640⟩,⟨Z2735,(R (R (R Z6692 u44 44) u108 108) u111 111),Z2735,Z2735⟩,⟨Z3862,(R Z7646 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z163,Z4368,Z163,Z163⟩,⟨Z1046,Z5288,Z1046,Z1046⟩,⟨Z1905,Z5968,Z1905,Z1905⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6985,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4773,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1213 84),(R Z5407 u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2091 57),Z6232,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3424,(R (R Z7163 u44 44) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z551,(R (R Z4942 u14 14) u78 78),Z551,Z551⟩,⟨(R u84 Z1431 84),(R Z5612 u115 115),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2413,(R Z6496 u28 28),Z2413,Z2413⟩,⟨Z3654,Z7461,Z3654,Z3654⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z5031 u14 14) u78 78) u115 115),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1689 65),(R Z5739 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2839,Z6757,Z2839,Z2839⟩,⟨(R (R Z3973 u14 14) u78 78),Z7712,(R (R Z3973 u14 14) u78 78),(R (R Z3973 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4083 u14 14) u78 78),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R Z885 u20 20),Z5200,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1760 u100 100),Z5773,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6841 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z289,Z4595,Z289,Z289⟩,⟨Z1104,Z5326,Z1104,Z1104⟩,⟨Z1959,Z6048,Z1959,Z1959⟩,⟨Z3259,Z7045,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z431 65),Z4812,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5458 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6312 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3500,(R Z7262 u111 111),Z3500,Z3500⟩⟩,⟨⟨(R u29 Z618 29),(R (R Z4965 u14 14) u78 78),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u29 Z1557 29),(R Z5646 u115 115),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2504 u111 111),Z6576,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3739,(R Z7526 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4115 u14 14) u78 78) u124 124),(R (R Z7808 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z945 84),(R Z5245 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1790,Z5813,Z1790,Z1790⟩,⟨(R u121 Z2958 121),(R Z6871 u111 111),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4665 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5366,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z6112,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3323,(R Z7085 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z487 u78 78),Z4879,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1338,(R Z5488 u114 114),Z1338,Z1338⟩,⟨(R (R Z2237 u108 108) u111 111),Z6380,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3564,(R (R Z7339 u44 44) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4995 u14 14) u78 78) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1604,(R (R Z5674 u100 100) u114 114),Z1604,Z1604⟩,⟨Z2626,(R (R Z6640 u44 44) u108 108),Z2626,Z2626⟩,⟨Z3823,(R (R Z7601 u44 44) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z88,(R Z4308 u124 124),Z88,Z88⟩,⟨(R u84 Z1010 84),Z5269,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1879,(R (R Z5841 u114 114) u124 124),Z1879,Z1879⟩,⟨(R u57 Z3031 57),Z6926,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4738 u14 14) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5390,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u56 56),Z6188,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3376,Z7122,Z3376,Z3376⟩⟩,⟨⟨Z525,(R (R Z4927 u14 14) u78 78),Z525,Z525⟩,⟨Z1388,(R Z5589 u100 100),Z1388,Z1388⟩,⟨(R u126 Z2380 126),Z6448,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3614,Z7416,Z3614,Z3614⟩⟩,⟨⟨(R Z782 u14 14),(R (R (R Z5016 u14 14) u78 78) u115 115),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1652,(R Z5711 u114 114),Z1652,Z1652⟩,⟨(R Z2767 u118 118),Z6716,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3868,Z7673,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4455,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1070 u93 93),(R (R Z5298 u114 114) u115 115),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1919,Z5984,Z1919,Z1919⟩,⟨(R u126 Z3198 126),(R Z6994 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z386,Z4780,Z386,Z386⟩,⟨(R u84 Z1220 84),Z5432,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2100 57),Z6248,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3430,Z7181,Z3430,Z3430⟩⟩,⟨⟨Z573,(R (R (R Z4946 u14 14) u78 78) u114 114),Z573,Z573⟩,⟨(R Z1443 u124 124),Z5617,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2423,Z6508,Z2423,Z2423⟩,⟨Z3668,Z7469,Z3668,Z3668⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5036 u14 14) u78 78) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5746 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2848 u56 56),Z6773,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3989,(R (R (R Z7727 u44 44) u108 108) u111 111),Z3989,Z3989⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4056 u14 14) u78 78),(R (R Z7738 u28 28) u111 111),(R u1 Z10 1)⟩,⟨(R u65 Z843 65),(R (R (R (R Z5042 u14 14) u78 78) u114 114) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,(R Z5759 u124 124),Z1706,Z1706⟩,⟨(R u120 Z2859 120),Z6787,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4477 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z5306 u115 115),Z1076,Z1076⟩,⟨Z1924,Z6004,Z1924,Z1924⟩,⟨(R u126 Z3205 126),Z7002,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4788,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5437 u114 114),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2119 121),Z6268,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3446,Z7195,Z3446,Z3446⟩⟩,⟨⟨Z580,(R (R Z4953 u14 14) u78 78),Z580,Z580⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5628,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2463,(R Z6524 u111 111),Z2463,Z2463⟩,⟨Z3707,(R (R Z7485 u44 44) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4090 u14 14) u78 78),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u84 Z902 84),Z5211,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,Z5789,Z1765,Z1765⟩,⟨(R u57 Z2947 57),(R Z6847 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4630 u115 115),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1113,Z5345,Z1113,Z1113⟩,⟨(R Z1971 u118 118),Z6068,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3293 126),Z7057,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z460,(R Z4839 u100 100),Z460,Z460⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5471 u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2186 u108 108),(R (R Z6334 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3517,(R (R Z7274 u44 44) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4983 u14 14) u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1584,(R Z5655 u100 100),Z1584,Z1584⟩,⟨(R u57 Z2512 57),(R (R Z6588 u44 44) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3757,Z7552,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4238,(R (R Z7829 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u84 Z999 84),(R Z5254 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1815 u100 100) u115 115),Z5822,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u121 Z2963 121),Z6886,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4680 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),Z5373,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1998,Z6126,Z1998,Z1998⟩,⟨Z3339,Z7099,Z3339,Z3339⟩⟩,⟨⟨(R Z492 u78 78),(R Z4890 u114 114),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1363 u28 28),(R Z5495 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z6408,Z2295,Z2295⟩,⟨Z3575,(R (R Z7366 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5004 u14 14) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5681 u100 100) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),(R (R Z6660 u44 44) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3839,Z7617,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4340,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5279 u114 114),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1894,(R Z5859 u114 114),Z1894,Z1894⟩,⟨(R u121 Z3057 121),(R (R Z6955 u44 44) u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4744 u14 14) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u20 20),(R Z5397 u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u120 Z2070 120),Z6206,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3386,(R (R Z7141 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z541,(R (R Z4933 u14 14) u78 78),Z541,Z541⟩,⟨Z1393,(R Z5603 u115 115),Z1393,Z1393⟩,⟨(R Z2396 u78 78),Z6468,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3620,(R (R Z7440 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z801,(R (R Z5022 u14 14) u78 78),Z801,Z801⟩,⟨Z1657,Z5721,Z1657,Z1657⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6740,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3883,(R Z7691 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4064 u14 14) u78 78),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5047 u14 14) u78 78) u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,Z5764,Z1724,Z1724⟩,⟨(R Z2877 u115 115),Z6800,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4532 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z5315 u100 100),Z1082,Z1082⟩,⟨Z1931,(R (R Z6016 u44 44) u108 108),Z1931,Z1931⟩,⟨Z3211,(R (R Z7023 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z415 65),(R Z4793 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5442,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u121 Z2126 121),(R (R Z6280 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3472,(R (R Z7223 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z593,(R (R Z4957 u14 14) u78 78),Z593,Z593⟩,⟨(R u126 Z1541 126),Z5634,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6548 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3713,Z7505,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4099 u14 14) u78 78) u114 114),Z7777,(R u65 Z33 65)⟩,⟨Z928,Z5218,Z928,Z928⟩,⟨Z1770,Z5795,Z1770,Z1770⟩,⟨(R u121 Z2951 121),(R (R Z6852 u44 44) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z313 7),Z4645,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R Z1124 u118 118),(R Z5352 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1976 u118 118),Z6080,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 Z3306 126),Z7071,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z469,(R Z4853 u114 114),Z469,Z469⟩,⟨Z1322,(R Z5476 u115 115),Z1322,Z1322⟩,⟨Z2200,Z6352,Z2200,Z2200⟩,⟨Z3524,(R (R Z7289 u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4987 u14 14) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1589,(R (R Z5661 u100 100) u124 124),Z1589,Z1589⟩,⟨(R u121 Z2551 121),Z6612,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3763,(R (R (R Z7561 u44 44) u108 108) u111 111),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4264,(R (R (R Z7850 u44 44) u108 108) u111 111),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5261,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1822,(R Z5828 u115 115),Z1822,Z1822⟩,⟨Z3018,Z6893,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),(R Z4693 u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R Z5380 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),Z6138,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,Z7106,Z3353,Z3353⟩⟩,⟨⟨Z503,Z4900,Z503,Z503⟩,⟨Z1372,(R (R Z5501 u115 115) u124 124),Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),Z6422,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3593,(R (R Z7379 u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z758,(R (R Z5008 u14 14) u78 78),Z758,Z758⟩,⟨Z1637,(R Z5692 u100 100),Z1637,Z1637⟩,⟨(R u54 Z2726 54),(R Z6680 u111 111),(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3859,(R (R Z7629 u44 44) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z141,Z4355,Z141,Z141⟩,⟨(R u29 Z1025 29),Z5285,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1900,Z5958,Z1900,Z1900⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6976,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4749 u14 14) u78 78) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5403 u114 114) u115 115),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2083,(R (R Z6218 u44 44) u108 108),Z2083,Z2083⟩,⟨Z3415,(R (R Z7154 u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z546,(R (R Z4939 u14 14) u78 78),Z546,Z546⟩,⟨(R u84 Z1425 84),Z5609,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2407,(R (R Z6480 u44 44) u108 108),Z2407,Z2407⟩,⟨Z3645,(R Z7447 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z5028 u14 14) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u1 Z1666 1),(R Z5730 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2825,(R (R Z6744 u44 44) u108 108),Z2825,Z2825⟩,⟨Z3939,(R (R Z7701 u44 44) u108 108),Z3939,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4076 u14 14) u78 78) u100 100),(R (R Z7751 u28 28) u111 111),(R u65 Z21 65)⟩,⟨Z873,(R (R (R Z5056 u14 14) u78 78) u124 124),Z873,Z873⟩,⟨Z1743,(R Z5769 u115 115),Z1743,Z1743⟩,⟨(R u120 Z2914 120),(R (R Z6835 u44 44) u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z269 u14 14),Z4563,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u54 Z1092 54),(R Z5321 u114 114),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1952,Z6036,Z1952,Z1952⟩,⟨(R (R Z3234 u61 61) u64 64),Z7040,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4800,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),Z5454,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6300,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3491,(R (R Z7244 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R Z598 u108 108),(R (R (R Z4961 u14 14) u78 78) u115 115),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u29 Z1554 29),(R Z5639 u114 114),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2501 u108 108) u111 111),(R (R Z6560 u28 28) u111 111),(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,⟨Z3722,Z7515,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4108 u14 14) u78 78),(R (R (R Z7791 u44 44) u108 108) u111 111),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z5239,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1782,(R Z5806 u114 114),Z1782,Z1782⟩,⟨(R u121 Z2955 121),(R (R Z6865 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4650 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u118 118),(R (R Z5357 u100 100) u114 114),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1986 7),Z6100,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3320,Z7076,Z3320,Z3320⟩⟩,⟨⟨Z481,Z4869,Z481,Z481⟩,⟨Z1331,Z5484,Z1331,Z1331⟩,⟨(R Z2213 u44 44),Z6368,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3548,Z7314,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4992 u14 14) u78 78) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1601 u93 93),(R Z5671 u100 100),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u54 Z2579 54),Z6632,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3789,(R (R Z7584 u44 44) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4292 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1007 84),(R Z5266 u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5837 u124 124),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z3022 57),Z6910,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4730 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R Z5384 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,Z6176,Z2035,Z2035⟩,⟨Z3372,(R (R Z7114 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z518,(R (R Z4924 u14 14) u78 78),Z518,Z518⟩,⟨Z1384,(R Z5508 u124 124),Z1384,Z1384⟩,⟨Z2346,(R (R Z6434 u44 44) u108 108),Z2346,Z2346⟩,⟨Z3609,Z7404,Z3609,Z3609⟩⟩,⟨⟨Z778,(R (R Z5013 u14 14) u78 78),Z778,Z778⟩,⟨Z1642,(R (R Z5697 u100 100) u114 114),Z1642,Z1642⟩,⟨Z2757,(R (R Z6698 u44 44) u108 108),Z2757,Z2757⟩,⟨Z3863,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4434,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1053,Z5291,Z1053,Z1053⟩,⟨Z1909,Z5972,Z1909,Z1909⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6987,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4774,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5411 u115 115),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u57 Z2095 57),Z6236,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3425,(R (R (R Z7167 u44 44) u108 108) u111 111),Z3425,Z3425⟩⟩,⟨⟨Z557,(R (R Z4943 u14 14) u78 78),Z557,Z557⟩,⟨Z1432,Z5613,Z1432,Z1432⟩,⟨Z2415,Z6498,Z2415,Z2415⟩,⟨Z3656,Z7463,Z3656,Z3656⟩⟩,⟨⟨Z809,(R (R Z5032 u14 14) u78 78),Z809,Z809⟩,⟨(R u65 Z1692 65),(R (R Z5741 u114 114) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2840,Z6758,Z2840,Z2840⟩,⟨(R (R Z3974 u14 14) u78 78),(R (R Z7714 u44 44) u108 108),(R (R Z3974 u14 14) u78 78),(R (R Z3974 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4084 u14 14) u78 78),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),Z5201,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5774 u114 114) u115 115),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6842 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z292,(R Z4600 u114 114),Z292,Z292⟩,⟨Z1105,(R Z5340 u100 100),Z1105,Z1105⟩,⟨Z1961,Z6052,Z1961,Z1961⟩,⟨(R Z3260 u111 111),Z7046,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z436,(R Z4826 u100 100),Z436,Z436⟩,⟨(R u121 Z1277 121),(R Z5459 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z6316,Z2171,Z2171⟩,⟨Z3501,Z7265,Z3501,Z3501⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4979 u14 14) u78 78) u100 100),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1559,(R Z5648 u124 124),Z1559,Z1559⟩,⟨(R (R Z2505 u108 108) u111 111),Z6580,(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,⟨Z3752,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4116 u14 14) u78 78) u124 124),(R (R (R Z7812 u44 44) u108 108) u111 111),(R u1 Z41 1)⟩,⟨(R u84 Z948 84),Z5246,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1791,(R Z5816 u124 124),Z1791,Z1791⟩,⟨(R u121 Z2959 121),(R (R Z6874 u44 44) u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4666 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R Z5367 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z6116,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3325,Z7088,Z3325,Z3325⟩⟩,⟨⟨(R Z488 u78 78),Z4882,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1339,Z5490,Z1339,Z1339⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z6386 u44 44) u108 108),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3566,(R (R Z7349 u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z4996 u14 14) u78 78) u100 100) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1605 u93 93),(R (R Z5675 u100 100) u115 115),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2629,(R Z6644 u111 111),Z2629,Z2629⟩,⟨Z3824,Z7605,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4312,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5270,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1882,(R Z5842 u114 114),Z1882,Z1882⟩,⟨(R u57 Z3032 57),(R (R Z6928 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4739 u14 14) u78 78) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z5391 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2054 u56 56),Z6192,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3378,(R (R Z7124 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z529,(R (R Z4929 u14 14) u78 78),Z529,Z529⟩,⟨Z1389,(R Z5590 u100 100),Z1389,Z1389⟩,⟨(R u126 Z2382 126),Z6452,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3615,(R (R Z7419 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z783,(R (R Z5017 u14 14) u78 78),Z783,Z783⟩,⟨Z1653,(R Z5715 u124 124),Z1653,Z1653⟩,⟨(R Z2769 u118 118),(R Z6721 u28 28),(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3875,(R (R Z7674 u44 44) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4456,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1072,(R Z5299 u114 114),Z1072,Z1072⟩,⟨Z1920,Z5988,Z1920,Z1920⟩,⟨(R u126 Z3199 126),(R Z6995 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z387,(R Z4782 u124 124),Z387,Z387⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5433,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u57 Z2102 57),Z6252,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3437,Z7182,Z3437,Z3437⟩⟩,⟨⟨Z574,(R (R (R Z4947 u14 14) u78 78) u115 115),Z574,Z574⟩,⟨(R u29 Z1458 29),(R Z5619 u114 114),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2425,Z6512,Z2425,Z2425⟩,⟨Z3680,(R (R Z7470 u44 44) u108 108),Z3680,Z3680⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5037 u14 14) u78 78) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R Z5748 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2850 u56 56),(R (R Z6775 u44 44) u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z4014,(R (R Z7729 u44 44) u108 108),Z4014,Z4014⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35909 ok35909)
