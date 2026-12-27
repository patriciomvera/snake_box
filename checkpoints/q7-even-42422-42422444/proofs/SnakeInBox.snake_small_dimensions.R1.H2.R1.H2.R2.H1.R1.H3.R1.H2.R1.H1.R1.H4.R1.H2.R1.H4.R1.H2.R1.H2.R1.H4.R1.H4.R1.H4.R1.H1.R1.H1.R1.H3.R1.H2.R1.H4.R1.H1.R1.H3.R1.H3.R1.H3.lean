import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s38150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 8560081965106489327636) (lf 57349)) (node (lf 12013887651) (lf 105564659515436) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 1026919677798449204) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099005867797004484) (lf 1103496268921569316) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1188989884648439812) (lf 15301640203) (lf 7674737329858134196246) (lf 1188989884648439812)) (node (lf 32438613270563) (lf 16643981384) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388921869) (lf 954863185017077814) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147495) (lf 8559955857719852957704) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 981883680853491723) (lf 8560199067492894195748) (lf 11879456905)) (node (lf 12282388627) (lf 864776894657544220) (lf 12282388627) (lf 12282388627)) (node (lf 186922681647124) (lf 8043699256020504772672) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293453) (lf 7674701293364533772296) (lf 3293453) (lf 3293453))) (node (node (lf 120407060603027) (lf 963886874261880843) (lf 891817192172601406) (lf 120407060603027)) (node (lf 1414164371814563866) (lf 1116987273641410604) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853149) (lf 9150611993433217990732) (lf 14832853149) (lf 14832853149)) (node (lf 3440955) (lf 8191120057635816423436) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335429) (lf 3416479) (lf 8191237155624174780436) (lf 1335429)) (node (lf 11611185285) (lf 116560312827956) (lf 11611185285) (lf 11611185285)) (node (lf 1026932878448541828) (lf 8265105214304626065460) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500755017) (lf 134703329247300) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000833945388945089052676) (lf 85770967253020) (lf 7305676349792728727578) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 14228111444) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 963875879145439290) (lf 121509793800333) (lf 121509793800333)) (node (lf 25233924214) (lf 7231817306008113594376) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403111059) (lf 100064618659894) (lf 7305793449980110340134) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 1026906483658915868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 8412724209487914467392) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293463) (lf 8560226073697495678984) (lf 3293463) (lf 3293463))) (node (node (lf 121506572230797) (lf 1117010363385823243) (lf 1044946176573243466) (lf 121506572230797)) (node (lf 34638576148511) (lf 8265060173910305767468) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364451415) (lf 1026937271729553492) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162439) (lf 7674701295563557027852) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 10470121500) (lf 7453178242589612261398) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 125356540198966) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821732469624815622) (lf 963870381587251254) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908913) (lf 1103509465343000646) (lf 1908913) (lf 1908913))) (node (node (lf 7527046286980775231620) (lf 1116978477548142603) (lf 8560172040397571784730) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 15301656676) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 1117004865827602490) (lf 53331750363153) (lf 53331750363153)) (node (lf 210015244697662) (lf 828753600028393480) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 117108525670533) (lf 8456192011) (lf 909828291207708714) (lf 117108525670533)) (node (lf 101717107957927) (lf 8265123215508996046876) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 1117009263874179144) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277089) (lf 5682272791614206427148) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 123154363039840) (lf 8191291221909447508030) (lf 6375596059)) (node (lf 106115691389105) (lf 1026915281496997932) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338129) (lf 1117018060370149476) (lf 6510338129) (lf 6510338129)) (node (lf 3244369) (lf 7674521155976508391444) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 1105992) (lf 7674638250666331865110) (lf 13221666949)) (node (lf 15637815461) (lf 112163071557696) (lf 15637815461) (lf 15637815461)) (node (lf 57729796874249) (lf 918834384642572342) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007267) (lf 7453115184498247565320) (lf 2007267) (lf 2007267))) (node (node (lf 1302663) (lf 1008900883591462956) (lf 8560081973902582349860) (lf 1302663)) (node (lf 11879686289) (lf 7527082315773431414812) (lf 11879686289) (lf 11879686289)) (node (lf 5839151171) (lf 123153758814266) (lf 5839151171) (lf 5839151171)) (node (lf 3260675) (lf 7231916385199915925512) (lf 3260675) (lf 3260675))) (node (node (lf 118209782145171) (lf 112159514787912) (lf 936849889374634032) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 7822230229749414133804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275482) (lf 8456552520) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244337) (lf 7231817308207136849932) (lf 3244337) (lf 3244337))) (node (node (lf 1297089471254331408) (lf 100066027552796) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 13356277955) (lf 981883680853540916) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 1103490769752735756) (lf 15369789635) (lf 15369789635)) (node (lf 3162463) (lf 7453223277486374420500) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548869) (lf 3506547) (lf 909828289731313684) (lf 548869)) (node (lf 55528894275619) (lf 117659287601196) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 7896125296833490157620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099005867796758692) (lf 1103490771497566246) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1138699) (lf 1138790) (lf 8560199059796312801302) (lf 1138699)) (node (lf 11611234467) (lf 119860458373196) (lf 11611234467) (lf 11611234467)) (node (lf 5436448837) (lf 9150566945342316298294) (lf 5436448837) (lf 5436448837)) (node (lf 8523800663) (lf 6272568599774962565128) (lf 8523800663) (lf 8523800663))) (node (node (lf 1204243) (lf 1116991672963498036) (lf 7453250308979743342630) (lf 1204243)) (node (lf 169328347856932) (lf 1008892084880883740) (lf 169328347856932) (lf 169328347856932)) (node (lf 14295916741) (lf 918839885556187200) (lf 14295916741) (lf 14295916741)) (node (lf 3244303) (lf 7453367386077380771848) (lf 3244303) (lf 3244303))) (node (node (lf 981871590655615114) (lf 1008922874092453972) (lf 1044939579503476798) (lf 981871590655615114)) (node (lf 12953559197) (lf 8043645201829859950636) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 8043744303011894837332) (lf 14832804045) (lf 14832804045)) (node (lf 3277119) (lf 7305703363693911605260) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335431) (lf 3441023) (lf 8191246162823429537812) (lf 1335431)) (node (lf 15369281669) (lf 125356405981236) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 8412697181293080428596) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 1103489673596534846) (lf 16712016101) (lf 16712016101))) (node (node (lf 112709673787525) (lf 954848888546885643) (lf 8560054946807259938842) (lf 112709673787525)) (node (lf 95119232770189) (lf 14362132566) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 105559961894970) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17249018089) (lf 8559982879317617229832) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161240211) (lf 100064014286859) (lf 8560172046994641551398) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 918820092736274460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134471) (lf 1026926276613275712) (lf 14430134471) (lf 14430134471)) (node (lf 3244315) (lf 6051198665889813790732) (lf 3244315) (lf 3244315))) (node (node (lf 990878240020267148) (lf 1008926169741606923) (lf 7305793463174249873470) (lf 990878240020267148)) (node (lf 96114251527134608588390430) (lf 8265096202707324796972) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105784551419033653416149022) (lf 1008923972731666518) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293511) (lf 7674728317161321299980) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 12080701492) (lf 8191093041535610290198) (lf 4630618117)) (node (lf 11879637157) (lf 12885426234) (lf 11879637157) (lf 11879637157)) (node (lf 13356253318) (lf 100062403706934) (lf 13356253318) (lf 13356253318)) (node (lf 17248886993) (lf 1103509466953613406) (lf 17248886993) (lf 17248886993))) (node (node (lf 647185) (lf 810742499986800684) (lf 7674755346455666966554) (lf 647185)) (node (lf 4228243495) (lf 1032294) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 1008922871206674490) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105593) (lf 7453232278088559411208) (lf 2105593) (lf 2105593))) (node (node (lf 954848892909928580) (lf 918839882200645643) (lf 7305793452179133595690) (lf 954848892909928580)) (node (lf 135802505339063) (lf 8412724189696705167388) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711950551) (lf 1026938369496236104) (lf 16711950551) (lf 16711950551)) (node (lf 3211559) (lf 828744804203675660) (lf 3211559) (lf 3211559))) (node (node (lf 12819095707) (lf 1117018059967332363) (lf 7674737355146901635140) (lf 12819095707)) (node (lf 869299194305118384) (lf 819754092120686644) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321425) (lf 1103472077786349576) (lf 15101321425) (lf 15101321425)) (node (lf 3391829) (lf 6125012668180596998164) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 14228185172) (lf 909828289865531414) (lf 73735)) (node (lf 12416589961) (lf 123158187999296) (lf 12416589961) (lf 12416589961)) (node (lf 12101532530700077006856) (lf 1026920777310076982) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 2023635) (lf 5682263782215928414216) (lf 2023635) (lf 2023635))) (node (node (lf 139277) (lf 1116987274648551468) (lf 936849888569327652) (lf 139277)) (node (lf 12953460881) (lf 8264952078723155656732) (lf 12953460881) (lf 12953460881)) (node (lf 14430150867) (lf 136347495743546) (lf 14430150867) (lf 14430150867)) (node (lf 3547567) (lf 8191147077034557440008) (lf 3547567) (lf 3547567))) (node (node (lf 963870385950048390) (lf 125353654517832) (lf 7305793455477668479024) (lf 963870385950048390)) (node (lf 136901614297269) (lf 810742499382820908) (lf 136901614297269) (lf 136901614297269)) (node (lf 121510733373595) (lf 954875278034370636) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391797) (lf 828752500785184780) (lf 3391797) (lf 3391797))) (node (node (lf 2617548835) (lf 112160655638556) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 864790089333997620) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1103473178103300116) (lf 1876069) (lf 1876069)) (node (lf 3375457) (lf 7305658332095684329492) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548875) (lf 3408249) (lf 7231979442191768993812) (lf 548875)) (node (lf 10773348923200854310916) (lf 11543560236) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311491) (lf 9150503893848021368884) (lf 125907840311491) (lf 125907840311491)) (node (lf 56631493189671) (lf 1103486374122078256) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 614411) (lf 1106046) (lf 6272631660065350516762) (lf 614411)) (node (lf 26941055131661) (lf 136353133035596) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 1008906380545622070) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986667575) (lf 7305586267904576503816) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 864791188308672523) (lf 855785095410728998) (lf 5570207763)) (node (lf 101716973740197) (lf 7527136358968959959068) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295802005) (lf 8412670166292385923136) (lf 14295802005) (lf 14295802005)) (node (lf 3178773) (lf 7453376393276635529224) (lf 3178773) (lf 3178773))) (node (node (lf 1946378261) (lf 116556688949259) (lf 999906881764573252) (lf 1946378261)) (node (lf 864795044384964764) (lf 864785694911365164) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 53332690034775) (lf 9150566961834990714964) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408193) (lf 882806691430170636) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 100064618266635) (lf 8560199058696801173524) (lf 1597579)) (node (lf 8412526040113556504708) (lf 12214288438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630151028807) (lf 9150593965840568942644) (lf 56630151028807) (lf 56630151028807)) (node (lf 1663147) (lf 1103490773510832196) (lf 1663147) (lf 1663147))) (node (node (lf 95118293049477) (lf 981870489734168604) (lf 891813891624452122) (lf 95118293049477)) (node (lf 103915728511117) (lf 125358956118106) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 123151745351738) (lf 6376005711) (lf 6376005711)) (node (lf 2105589) (lf 828752500516749320) (lf 2105589) (lf 2105589))) (node (node (lf 46732801187861) (lf 112155286781963) (lf 7674755353052736733222) (lf 46732801187861)) (node (lf 34638307581975) (lf 8265096193911231774748) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038103) (lf 954875276826345544) (lf 14967038103) (lf 14967038103)) (node (lf 3375389) (lf 828743704692031500) (lf 3375389) (lf 3375389))) (node (node (lf 990895282651824268) (lf 1117012563684425818) (lf 8560172060188781084734) (lf 990895282651824268)) (node (lf 12886466718) (lf 9150548925446248644652) (lf 12886466718) (lf 12886466718)) (node (lf 123710025162911) (lf 1008926171754922074) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490121) (lf 8560181039900245147660) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9463472261) (lf 1105978) (lf 7453232285785140805654) (lf 9463472261)) (node (lf 12416589991) (lf 14362001466) (lf 12416589991) (lf 12416589991)) (node (lf 57729259987013) (lf 7527136373262611120182) (lf 57729259987013) (lf 57729259987013)) (node (lf 974947) (lf 6051162634893771505672) (lf 974947) (lf 974947))) (node (node (lf 385055) (lf 94561892663307) (lf 828753601907441700) (lf 385055)) (node (lf 1369121227842879504) (lf 8412490002516081475612) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101206673) (lf 1026938369496236090) (lf 15101206673) (lf 15101206673)) (node (lf 2105537) (lf 6494019600652427411464) (lf 2105537) (lf 2105537))) (node (node (lf 954862087519248516) (lf 963875879145439243) (lf 8560181056392919564330) (lf 954862087519248516)) (node (lf 105015642841239) (lf 1026906483793362972) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354475983060) (lf 1026940568519524424) (lf 136354475983060) (lf 136354475983060)) (node (lf 3326247) (lf 7674521151578461880332) (lf 3326247) (lf 3326247))) (node (node (lf 14966841503) (lf 136348502524006) (lf 8191291225207982391364) (lf 14966841503)) (node (lf 1153027620231119024) (lf 7896026217641687826484) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17248821457) (lf 134702523547656) (lf 17248821457) (lf 17248821457)) (node (lf 3359063) (lf 7010456383720266088468) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122439) (lf 14362435670) (lf 7453340372176197894166) (lf 1122439)) (node (lf 828759099600830600) (lf 12885934144) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175256455500754599946) (lf 8043699250522946633782) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1728691) (lf 6493920521460625080328) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 819754091852234763) (lf 7453340379872779288612) (lf 3288473609)) (node (lf 3557187619) (lf 810733703289798684) (lf 3557187619) (lf 3557187619)) (node (lf 14698602707) (lf 954868679756546112) (lf 14698602707) (lf 14698602707)) (node (lf 3227913) (lf 891813890416492552) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 963882479772155980) (lf 8560172052492199690288) (lf 50031738724379)) (node (lf 12953526453) (lf 8043600165833586163756) (lf 12953526453) (lf 12953526453)) (node (lf 999920078253867210) (lf 8412679180088710447180) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522869) (lf 828753600296828940) (lf 3522869) (lf 3522869))) (node (node (lf 6644097059) (lf 123155772080156) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 8265006135112823734324) (lf 15235375299) (lf 15235375299)) (node (lf 7047258181) (lf 1103490770289606676) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 8560036929110215540756) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 8560145015501272629268) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 12080070708) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311429) (lf 8265096207105371308084) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214755541699262988326) (lf 1103496269726875696) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1663115) (lf 774704907143184412) (lf 7305658335394219212826) (lf 1663115)) (node (lf 3020251149) (lf 123159530176596) (lf 3020251149) (lf 3020251149)) (node (lf 112713566560397) (lf 1116992771602710582) (lf 112713566560397) (lf 112713566560397)) (node (lf 136356019486902) (lf 8559964864919107715080) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 10134659219) (lf 981884783385329718) (lf 936849888703545382) (lf 10134659219)) (node (lf 103916265447589) (lf 8265006121918684200988) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641470487) (lf 8412679173491640680512) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162391) (lf 7674755336560062316552) (lf 3162391) (lf 3162391))) (node (node (lf 1279038238836817932) (lf 1008923973604081750) (lf 999907981276201030) (lf 1279038238836817932)) (node (lf 35738356211759) (lf 1116987273641525292) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701911) (lf 9150593983432754987092) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457347) (lf 1044936278015803404) (lf 3457347) (lf 3457347)))) (node (node (node (lf 7158066364012550996100) (lf 123154362793995) (lf 6125012669280108625942) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 116560447045686) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687883331) (lf 1026919679543509044) (lf 56630687883331) (lf 56630687883331)) (node (lf 827437) (lf 1103509465208782916) (lf 827437) (lf 827437))) (node (node (lf 6346382602072256233604) (lf 1026906486007955484) (lf 7453340374375221149722) (lf 6346382602072256233604)) (node (lf 846773498580123788) (lf 125359358771296) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1712209) (lf 963882476215304250) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 8191093033839028895752) (lf 2007229) (lf 2007229))) (node (node (lf 99516339626131) (lf 125351036928011) (lf 828759099868315690) (lf 99516339626131)) (node (lf 11437512784544503578662) (lf 8043744272225569259548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976631495) (lf 112157031759944) (lf 122609976631495) (lf 122609976631495)) (node (lf 3522845) (lf 7453151215494289850380) (lf 3522845) (lf 3522845))) (node (node (lf 516127) (lf 1026943869403299936) (lf 8560181067388035842110) (lf 516127)) (node (lf 4362592305) (lf 8412724198492798189612) (lf 4362592305) (lf 4362592305)) (node (lf 123160269373598) (lf 9150612004428334268512) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260747) (lf 8560226075896518934540) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000375941) (lf 12886007872) (lf 7453250300183650320406) (lf 10000375941)) (node (lf 15637880999) (lf 835642) (lf 15637880999) (lf 15637880999)) (node (lf 57729259986953) (lf 8265006136212335362102) (lf 57729259986953) (lf 57729259986953)) (node (lf 811059) (lf 828739306377019400) (lf 811059) (lf 811059))) (node (node (lf 1187979) (lf 954857688062918700) (lf 7453250307880231714852) (lf 1187979)) (node (lf 11879686289) (lf 6715425576528734748700) (lf 11879686289) (lf 11879686289)) (node (lf 6107603027) (lf 1117012562409111610) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 7453250292487068925960) (lf 3195139) (lf 3195139))) (node (node (lf 10256777044239291965446) (lf 1026926277485690944) (lf 8560226092389193351210) (lf 10256777044239291965446)) (node (lf 7010591510958326464662) (lf 6715425585324827770924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 123153758814280) (lf 1794139) (lf 1794139)) (node (lf 3260715) (lf 6125012663782550487052) (lf 3260715) (lf 3260715))) (node (node (lf 6509797393) (lf 136347898544139) (lf 8191291226307494019142) (lf 6509797393)) (node (lf 5033730115) (lf 9150404814656219037748) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 1103492968507588616) (lf 6778806339) (lf 6778806339)) (node (lf 3391835) (lf 7674539170375017906196) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 15033491552) (lf 7453367393773962166294) (lf 1122313)) (node (lf 1044936280432230536) (lf 14630469704) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14698504387) (lf 918834387998048310) (lf 14698504387) (lf 14698504387)) (node (lf 2007253) (lf 7305577260705321746440) (lf 2007253) (lf 2007253))) (node (node (lf 5436219409) (lf 918833285130780683) (lf 7674737337554715590692) (lf 5436219409)) (node (lf 12282405043) (lf 8043600157037493141532) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 1116998268757803072) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 1044936277747367944) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 1117004865827602443) (lf 8191264192615101841456) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 94562832302124) (lf 34638576050203) (lf 34638576050203)) (node (lf 999919527894007962) (lf 9150566957436944203852) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3473719) (lf 828755799320117260) (lf 3473719) (lf 3473719))) (node (node (lf 15235063971) (lf 10470015004) (lf 15235063971) (lf 15235063971)) (node (lf 46734143692867) (lf 864790092957876276) (lf 46734143692867) (lf 46734143692867)) (node (lf 13134550210374361710628) (lf 1103490770423824406) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424615) (lf 828759098391920660) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 90117) (lf 3391859) (lf 855785094202769428) (lf 90117)) (node (lf 15235113123) (lf 11543314476) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 98962892193844) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099005867797004452) (lf 1103503965503078436) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1188989885118226438) (lf 15301959780) (lf 8191246163922941165590) (lf 1188989885118226438)) (node (lf 10994466657705893576714) (lf 1032264) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5167996997) (lf 8043744286519220420662) (lf 5167996997) (lf 5167996997)) (node (lf 8121147479) (lf 5682272789415183171592) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940553) (lf 1026919677798285323) (lf 8191291207615796346916) (lf 14026940553)) (node (lf 819754100241744018) (lf 918820090991296540) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1531270608053633044) (lf 8265060184905422045248) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326221) (lf 8191210127429340741640) (lf 3326221) (lf 3326221))) (node (node (lf 120407194820755) (lf 963886877818667092) (lf 909831590682116158) (lf 120407194820755)) (node (lf 1414162721943142426) (lf 94566456180780) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305045) (lf 1026932873683042380) (lf 15101305045) (lf 15101305045)) (node (lf 3506491) (lf 8560054939110678544396) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597573) (lf 3359103) (lf 8560172037099036901396) (lf 1597573)) (node (lf 15369347237) (lf 117659824472116) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276495052932) (lf 8412679166894570913844) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500738633) (lf 134703463465030) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017446539126980612) (lf 85771235688476) (lf 7453250302382673575962) (lf 81000834017446539126980612)) (node (lf 103915728511147) (lf 119861129461846) (lf 103915728511147) (lf 103915728511147)) (node (lf 990906280989769924) (lf 981890277923356730) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 25233924200) (lf 7305604282303086018568) (lf 25233924200) (lf 25233924200))) (node (node (lf 12013723795) (lf 100064887095350) (lf 7453367402570055188518) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 1116978477548503068) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672326) (lf 1008911878103760960) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326231) (lf 8560289124092278980616) (lf 3326231) (lf 3326231))) (node (node (lf 103914386137229) (lf 117656804900950) (lf 999913478834339920) (lf 103914386137229)) (node (lf 69823216705591) (lf 9150503889449974857772) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 116556689096788) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211591) (lf 8560145011103226118156) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 11543830572) (lf 7674539171474529533974) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 12214648886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848774) (lf 981884780365168694) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2105553) (lf 1103496271471706186) (lf 2105553) (lf 2105553))) (node (node (lf 139275) (lf 1116978478823964700) (lf 7453376403172240179226) (lf 139275)) (node (lf 4228259887) (lf 136354743648356) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 112158642372666) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1720444884563509310) (lf 7010510420318724866056) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117110136348821) (lf 9329164346) (lf 1044936280029069354) (lf 117110136348821)) (node (lf 101717107957911) (lf 8412697168098940895260) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 116556688949320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195173) (lf 6124994649384040972300) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 123153758814219) (lf 8560226103384309628990) (lf 4228112407)) (node (lf 141300197744817) (lf 1116987273641771052) (lf 141300197744817) (lf 141300197744817)) (node (lf 193520556818512) (lf 1103458883646619656) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260753) (lf 8191029990041315360788) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221798021) (lf 589835) (lf 855785094336987158) (lf 13221798021)) (node (lf 12416491657) (lf 116561118134336) (lf 12416491657) (lf 12416491657)) (node (lf 12101532530700077023300) (lf 954863182198407222) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 2007251) (lf 7674476113383164837896) (lf 2007251) (lf 2007251))) (node (node (lf 86871083401350) (lf 1026915282100977708) (lf 855785095276511268) (lf 86871083401350)) (node (lf 12953460881) (lf 7822230220953321111580) (lf 12953460881) (lf 12953460881)) (node (lf 5839151123) (lf 125351171489850) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 7305703361494888349704) (lf 3318163) (lf 3318163))) (node (node (lf 118209782210711) (lf 117653516124167) (lf 1044936280431722544) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 8043591158634331406380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224209946) (lf 136347898544200) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260721) (lf 7305604284502109274124) (lf 3260721) (lf 3260721))) (node (node (lf 10625756967207314882576) (lf 10469457948) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 13624713411) (lf 1008905279020417076) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 1103496267310956556) (lf 15369789603) (lf 15369789603)) (node (lf 3277151) (lf 7674584206371291693076) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548871) (lf 3539315) (lf 936849887495585812) (lf 548871)) (node (lf 55528894341157) (lf 119858310889516) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 8043699249423435006004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273482311) (lf 1103492970520854566) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 106507) (lf 16644104312) (lf 8191291199919214952470) (lf 106507)) (node (lf 94569476931722) (lf 123158993305676) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388872717) (lf 981884782781349942) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800631) (lf 6493929528659879837704) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675923) (lf 98964502642699) (lf 828759099599880230) (lf 1543675923)) (node (lf 169328347856916) (lf 1026906483658801180) (lf 169328347856916) (lf 169328347856916)) (node (lf 14295916693) (lf 7896161332227578953792) (lf 14295916693) (lf 14295916693)) (node (lf 3260687) (lf 7674728314962298044424) (lf 3260687) (lf 3260687))) (node (node (lf 981870491076804746) (lf 1117009263874179083) (lf 891820490707484740) (lf 981870491076804746)) (node (lf 12685058221) (lf 8265006130714777223212) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 963886876946251860) (lf 14832803997) (lf 14832803997)) (node (lf 3309887) (lf 7453277316283856453644) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597575) (lf 3506559) (lf 8560181044298291658772) (lf 1597575)) (node (lf 125906229502117) (lf 12080431156) (lf 125906229502117) (lf 125906229502117)) (node (lf 47833655337027) (lf 9150566944242804670516) (lf 47833655337027) (lf 47833655337027)) (node (lf 2040041) (lf 1103490773108179006) (lf 2040041) (lf 2040041))) (node (node (lf 95118293082253) (lf 963856091224653852) (lf 7305703371390492999706) (lf 95118293082253)) (node (lf 103915460059277) (lf 136353804124246) (lf 103915460059277) (lf 103915460059277)) (node (lf 990906280989720716) (lf 1116998268757737530) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17249018041) (lf 6125057697579801018376) (lf 17249018041) (lf 17249018041))) (node (node (lf 7748434236364146507923) (lf 105557411708939) (lf 7453376409769309945894) (lf 7748434236364146507923)) (node (lf 1499191) (lf 9150503880653881835548) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 1116998268758048832) (lf 14430134423) (lf 14430134423)) (node (lf 3277083) (lf 6124985642184786214924) (lf 3277083) (lf 3277083))) (node (node (lf 990895282651873428) (lf 1008926172627337306) (lf 7453367415764194721854) (lf 990895282651873428)) (node (lf 106115691372703) (lf 8412670155297269645356) (lf 106115691372703) (lf 106115691372703)) (node (lf 105785658228184424395685918) (lf 9150611998930776129622) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3342663) (lf 8560172032700990390284) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 12080734260) (lf 828753600967917590) (lf 2483200005)) (node (lf 12416508069) (lf 589882) (lf 12416508069) (lf 12416508069)) (node (lf 14362927238) (lf 1116992771199549494) (lf 14362927238) (lf 14362927238)) (node (lf 15638077617) (lf 5460866824533992112136) (lf 15638077617) (lf 15638077617))) (node (node (lf 253963) (lf 810742494416699403) (lf 8191264180520473935898) (lf 253963)) (node (lf 1450033) (lf 16644030584) (lf 1450033) (lf 1450033)) (node (lf 15101206733) (lf 1026937269984591930) (lf 15101206733) (lf 15101206733)) (node (lf 17249018081) (lf 7674593206973476683784) (lf 17249018081) (lf 17249018081))) (node (node (lf 954862087519248530) (lf 918839886428602432) (lf 7453367404769078444074) (lf 954862087519248530)) (node (lf 101717107859607) (lf 1008892085283848220) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950549) (lf 117654589980744) (lf 16711950549) (lf 16711950549)) (node (lf 3227943) (lf 7231799293808627335180) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 1117018061242564708) (lf 8191246189211708604484) (lf 14966579355)) (node (lf 9445602264933595545776) (lf 7084369478396991160372) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821471) (lf 1103473177297993736) (lf 17248821471) (lf 17248821471)) (node (lf 3424597) (lf 6272586620770541846548) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 14227767307) (lf 936849887629803542) (lf 188423)) (node (lf 15637881009) (lf 125357211287616) (lf 15637881009) (lf 15637881009)) (node (lf 1663051) (lf 100062403821622) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 6051198663690790535176) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 1116987273641295883) (lf 1044936279626416164) (lf 3288473613)) (node (lf 1466419) (lf 8412526031313100505116) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 8456552506) (lf 14698586323) (lf 14698586323)) (node (lf 3383707) (lf 8560081958509419560968) (lf 3383707) (lf 3383707))) (node (node (lf 963870386419851398) (lf 136348502523976) (lf 7453367408067613327408) (lf 963870386419851398)) (node (lf 12953526455) (lf 819749694074175532) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066955) (lf 9150539935839179931724) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424565) (lf 7453223273088327909388) (lf 3424565) (lf 3424565))) (node (node (lf 2885984291) (lf 116558702215196) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 7527136372163099492404) (lf 14161600707) (lf 14161600707)) (node (lf 6778806341) (lf 1103478675661520916) (lf 6778806341) (lf 6778806341)) (node (lf 3408225) (lf 7453232284685629177876) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286739) (lf 3424633) (lf 7305766418486741418004) (lf 286739)) (node (lf 10773348927598900822020) (lf 136350985551916) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377182403) (lf 918833288486420532) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427854647335) (lf 1103489672657010736) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1155211) (lf 1032203) (lf 7305649328194964455450) (lf 1155211)) (node (lf 3288703019) (lf 13691240524) (lf 3288703019) (lf 3288703019)) (node (lf 121510062301387) (lf 1026920777444524086) (lf 121510062301387) (lf 121510062301387)) (node (lf 16712130775) (lf 7453160220494521352200) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812127763) (lf 100064618414134) (lf 882806693175001126) (lf 1812127763)) (node (lf 101716973740181) (lf 7822284264148849655836) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 954868680964603968) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195157) (lf 7674737322161552801800) (lf 3195157) (lf 3195157))) (node (node (lf 1946378253) (lf 981902375571374166) (lf 1044942878038360132) (lf 1946378253)) (node (lf 1564735) (lf 918828887084433452) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 981901275455766612) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440961) (lf 891813890684928012) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 105562176487435) (lf 8191291198819703324692) (lf 1335443)) (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 1008905281033994292) (lf 56630687899719) (lf 56630687899719)) (node (lf 15235375275) (lf 1103492972534120516) (lf 15235375275) (lf 15235375275))) (node (node (lf 112710479093893) (lf 981870486713761803) (lf 909828290133966874) (lf 112710479093893)) (node (lf 103915460010125) (lf 14630568026) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 125351037042746) (lf 5302214727) (lf 5302214727)) (node (lf 2105565) (lf 7231862342004387381256) (lf 2105565) (lf 2105565))) (node (node (lf 46732801122309) (lf 116553870163979) (lf 8191264187117543702566) (lf 46732801122309)) (node (lf 65425170161703) (lf 8412670146501176623132) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577650887) (lf 963882476215304264) (lf 16577650887) (lf 16577650887)) (node (lf 3391773) (lf 7010429357724455305228) (lf 3391773) (lf 3391773))) (node (node (lf 1302559) (lf 119855828156506) (lf 7453376422963449479230) (lf 1302559)) (node (lf 105565935550622) (lf 8265123224305089069100) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610245099679) (lf 1026940568653824090) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162443) (lf 7674755338759085572108) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 475147) (lf 7674593214670058078230) (lf 10000343173)) (node (lf 11879637129) (lf 14630469690) (lf 11879637129) (lf 11879637129)) (node (lf 40136939708425) (lf 7822284278442500816950) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 6124949611188743929864) (lf 974931) (lf 974931))) (node (node (lf 647199) (lf 94567328596012) (lf 7305658340891777351716) (lf 647199)) (node (lf 11215908654132681342992) (lf 774704904660156444) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123159329734800) (lf 117656200593466) (lf 123159329734800) (lf 123159329734800)) (node (lf 17248821441) (lf 7010528434717234380808) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237015) (lf 981890277923356683) (lf 7674755355251759988778) (lf 1237015)) (node (lf 100617327796375) (lf 9150611967044938924060) (lf 100617327796375) (lf 100617327796375)) (node (lf 16644751572) (lf 119855223881800) (lf 16644751572) (lf 16644751572)) (node (lf 3162411) (lf 8191029985643268849676) (lf 3162411) (lf 3162411))) (node (node (lf 999903581552459926) (lf 136348770959462) (lf 8560226106682844512324) (lf 999903581552459926)) (node (lf 1153027620096901296) (lf 8043600170231632674868) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1153045214564942032) (lf 1103486371437723656) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424599) (lf 7231817312605183361044) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 14630838362) (lf 8191210135125922136086) (lf 1237127)) (node (lf 1044936280432230564) (lf 13690830920) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 120410282221763) (lf 8412634131997808754742) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108019663920054450) (lf 828743704423596040) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5435957257) (lf 98959939239947) (lf 7453367401470543560740) (lf 5435957257)) (node (lf 3557187603) (lf 819740897981153308) (lf 3557187603) (lf 3557187603)) (node (lf 14430134467) (lf 981890277923422272) (lf 14430134467) (lf 14430134467)) (node (lf 3260681) (lf 909828288926007304) (lf 3260681) (lf 3260681))) (node (node (lf 50031738740763) (lf 981896874993221643) (lf 7453376415266868084784) (lf 50031738740763)) (node (lf 16711622837) (lf 8264961094718503436332) (lf 16711622837) (lf 16711622837)) (node (lf 999920078253867162) (lf 963882478899740748) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3359031) (lf 7010510422517748121612) (lf 3359031) (lf 3359031))) (node (node (lf 11208532131) (lf 125354795368476) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 8412580087702768582708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047258149) (lf 1103496267847827476) (lf 7047258149) (lf 7047258149)) (node (lf 3375461) (lf 828755799856988180) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 7305793440084505690132) (lf 1106053)) (node (lf 125905692565667) (lf 105565196386356) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 8412670159695316156468) (lf 125908377182341) (lf 125908377182341)) (node (lf 1908841) (lf 1103503966308384816) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 810733698323546123) (lf 7453232287984164061210) (lf 1155085)) (node (lf 26941055082509) (lf 125358553464916) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 105557948629050) (lf 121510062301381) (lf 121510062301381)) (node (lf 2039929) (lf 6125012661583527231496) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 981884783653765174) (lf 999900283486847014) (lf 10403094675)) (node (lf 103916265447573) (lf 9150449837458353291292) (lf 103916265447573) (lf 103916265447573)) (node (lf 47834326425623) (lf 963875881829974080) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211543) (lf 8191264170624869285896) (lf 3211543) (lf 3211543))) (node (node (lf 86322065875085) (lf 1026938371845161046) (lf 1044943977549987910) (lf 86322065875085)) (node (lf 69823350956087) (lf 94566456295468) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701903) (lf 1008922873220038740) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178821) (lf 7231979437793722482700) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 10469212167) (lf 828747003898052630) (lf 1089541)) (node (lf 10846928735012479320070) (lf 117659958689846) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687948871) (lf 100060390441014) (lf 56630687948871) (lf 56630687948871)) (node (lf 630829) (lf 1103492972668338246) (lf 630829) (lf 630829))) (node (node (lf 7526974222789667537028) (lf 1026906486276390940) (lf 7305793443383040573466) (lf 7526974222789667537028)) (node (lf 846771849111306380) (lf 15033221216) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412365) (lf 981896874993221690) (lf 53331750412365) (lf 53331750412365)) (node (lf 1810621) (lf 8560027915313891016712) (lf 1810621) (lf 1810621))) (node (node (lf 117108525670547) (lf 125353654517818) (lf 7453277332776530870314) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 8265105201110486532124) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804653068487) (lf 1117004865827602504) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178785) (lf 7674512144379207122956) (lf 3178785) (lf 3178785))) (node (node (lf 778271) (lf 123154362843232) (lf 7674755366246876266558) (lf 778271)) (node (lf 175926223028272) (lf 1008900882987483180) (lf 175926223028272) (lf 175926223028272)) (node (lf 123160269340830) (lf 1026943868799320160) (lf 123160269340830) (lf 123160269340830)) (node (lf 3342667) (lf 5682272796012252938260) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 12885426187) (lf 7231916392896497319958) (lf 11074117765)) (node (lf 15637733513) (lf 16643981370) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874309) (lf 8412580088802280210486) (lf 57729796874309) (lf 57729796874309)) (node (lf 679987) (lf 7010393326728413020168) (lf 679987) (lf 679987))) (node (node (lf 1187975) (lf 954857688331354156) (lf 8560054952304818077732) (lf 1187975)) (node (lf 1450157) (lf 810733698726395932) (lf 1450157) (lf 1450157)) (node (lf 5704933443) (lf 119855223881786) (lf 5704933443) (lf 5704933443)) (node (lf 3219847) (lf 7674611221371986198536) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546408279781031942) (lf 105562445234240) (lf 855785096081817648) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 810742494819418156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 125351171489864) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 6272586616372495335436) (lf 3309867) (lf 3309867))) (node (node (lf 6510092317) (lf 136348771008632) (lf 8560226107782356140102) (lf 6510092317)) (node (lf 5033746499) (lf 819754096684089396) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 1103496267042521096) (lf 6913024067) (lf 6913024067)) (node (lf 3440987) (lf 8191048004439824875540) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1188959098322862084) (lf 15033171979) (lf 7674728322658879438870) (lf 1188959098322862084)) (node (lf 1044936280432214152) (lf 15033172040) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 981896882577490058) (lf 8043735279319965663286) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007221) (lf 7453151213295266594824) (lf 2007221) (lf 2007221))) (node (node (lf 9731940489) (lf 954862082686615563) (lf 8191246171619522560036) (lf 9731940489)) (node (lf 12148170915) (lf 8264961085922410414108) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 105561572573248) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 7231979435594699227144) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 1117004867103031372) (lf 8560199074089963962416) (lf 85232590957989897477251082)) (node (lf 32439015923739) (lf 954857684640153644) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 8412724216084984234060) (lf 15101305051) (lf 15101305051)) (node (lf 3522871) (lf 7010528436916257636364) (lf 3522871) (lf 3522871))) (node (node (lf 11476983971) (lf 98967589650476) (lf 11476983971) (lf 11476983971)) (node (lf 55530236715075) (lf 918833285130944564) (lf 55530236715075) (lf 55530236715075)) (node (lf 128108474425541) (lf 1103489671180615706) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457383) (lf 7305703368091958116372) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 882806691967041556) (lf 155653)) (node (lf 8338730055520019054755) (lf 112161729380396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 98964502806580) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003056068993060733092) (lf 1103509463061299236) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9731907717) (lf 1106022) (lf 8560181045397803286550) (lf 9731907717)) (node (lf 10994520702001000833034) (lf 116561923440716) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 42336231399437) (lf 8265105215404137693238) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 6051207670890045292552) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 1116991672695062580) (lf 8560226089090658467876) (lf 14027202705)) (node (lf 1482805) (lf 954848888547131420) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 8412634137495366893632) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162383) (lf 8560145008904202862600) (lf 3162383) (lf 3162383))) (node (node (lf 711654513434574986) (lf 981901276059746388) (lf 936853188446388286) (lf 711654513434574986)) (node (lf 12953559221) (lf 7527136367765052981292) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 112158642585676) (lf 15101305037) (lf 15101305037)) (node (lf 3522875) (lf 828759097855049740) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138823) (lf 3383707) (lf 7453376399873705295892) (lf 1138823)) (node (lf 12148056197) (lf 119858847760436) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 963869284760207412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016101) (lf 134704134553680) (lf 16712016101) (lf 16712016101))) (node (node (lf 81000834017453136398098442) (lf 918820094950866972) (lf 7674611231267590848538) (lf 81000834017453136398098442)) (node (lf 97318390292621) (lf 123159664394326) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 1008911876090232890) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130793) (lf 7453178234893030866952) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161207443) (lf 1116992771199516683) (lf 7674728331454972461094) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 85770363273244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 1026926275002662976) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162395) (lf 5534689831825006821388) (lf 3162395) (lf 3162395))) (node (node (lf 121506572181645) (lf 117656200593419) (lf 1044949475108126800) (lf 121506572181645)) (node (lf 69823216705583) (lf 918828890439909420) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451359) (lf 8412697199984778100822) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227975) (lf 7305793435686459179020) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 11543085067) (lf 7453223278585886048278) (lf 1409392645)) (node (lf 12282290339) (lf 136351656640566) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768159698950) (lf 1008906378532044854) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2105521) (lf 1103509465611436106) (lf 2105521) (lf 2105521))) (node (node (lf 253969) (lf 85770967695388) (lf 7674737332057157451802) (lf 253969)) (node (lf 3154468903) (lf 15301853284) (lf 3154468903) (lf 3154468903)) (node (lf 12396576851988690042896) (lf 963886874261880890) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 210015244501054) (lf 7231871349203642138632) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 117110136283269) (lf 105562176553024) (lf 7453340383171314171946) (lf 117110136283269)) (node (lf 105015777091751) (lf 9150566931048665137180) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101255893) (lf 981902372551442504) (lf 15101255893) (lf 15101255893)) (node (lf 3227941) (lf 6272568601973985820684) (lf 3227941) (lf 3227941))) (node (node (lf 6375596055) (lf 123154631475296) (lf 8560289153779092930622) (lf 6375596055)) (node (lf 106115557171377) (lf 94566456541228) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321437) (lf 1103463281693196296) (lf 15101321437) (lf 15101321437)) (node (lf 3342673) (lf 8559964871516177481748) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7231862348606289805445) (lf 1138760) (lf 882806692101259286) (lf 7231862348606289805445)) (node (lf 15637880997) (lf 117660629778496) (lf 15637880997) (lf 15637880997)) (node (lf 12101424440460528091144) (lf 981884780365283382) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2007219) (lf 8559919828922833928200) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 1026915282369413164) (lf 891813892295540772) (lf 1187857)) (node (lf 1581233) (lf 7896017197248293535772) (lf 1581233) (lf 1581233)) (node (lf 6107586627) (lf 1117018059967332410) (lf 6107586627) (lf 6107586627)) (node (lf 3449251) (lf 7453277314084833198088) (lf 3449251) (lf 3449251))) (node (node (lf 819742003734659206) (lf 117657073008712) (lf 7453340386469849055280) (lf 819742003734659206)) (node (lf 106115288719541) (lf 8264952087519248678956) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558295504352788506) (lf 8265096220299510841420) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309873) (lf 7453178237092054122508) (lf 3309873) (lf 3309873))) (node (node (lf 1297089473536049168) (lf 105563585773596) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 14161584323) (lf 1026919677798334516) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 1103503963892465676) (lf 1859779) (lf 1859779)) (node (lf 3318163) (lf 8191093040436098662420) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 999900282278887444) (lf 155659)) (node (lf 55528894275589) (lf 123156845821996) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926681115943860034904068) (lf 8265060178308352278580) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 65427989127239) (lf 1103492970789290026) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 221195) (lf 16643981323) (lf 8560226081394077073430) (lf 221195)) (node (lf 1417261) (lf 125358016593996) (lf 1417261) (lf 1417261)) (node (lf 5436448781) (lf 8412724203990356328502) (lf 5436448781) (lf 5436448781)) (node (lf 7986798679) (lf 828744803935240200) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 100059450884107) (lf 7305703377987562766374) (lf 1812111379)) (node (lf 1387137825643986964) (lf 1116978477548388380) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832804037) (lf 8043735284817523802176) (lf 14832804037) (lf 14832804037)) (node (lf 3293455) (lf 8191237149027105013768) (lf 3293455) (lf 3293455))) (node (node (lf 981871590588432522) (lf 1117009265149542484) (lf 909834889216999492) (lf 981871590588432522)) (node (lf 12685058205) (lf 8412580083304722071596) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 8265123246295321624660) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 8560081960708442816524) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3539327) (lf 7674755343157132083220) (lf 1204363)) (node (lf 125905692565637) (lf 136351522422836) (lf 125905692565637) (lf 125905692565637)) (node (lf 56629748359235) (lf 981883683269722164) (lf 56629748359235) (lf 56629748359235)) (node (lf 1859787) (lf 1103492972131467326) (lf 1859787) (lf 1859787))) (node (node (lf 112710479126669) (lf 963856087935844363) (lf 7453277323980437848090) (lf 112710479126669)) (node (lf 103915728511141) (lf 14362329174) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465227) (lf 112155286896698) (lf 5436465227) (lf 5436465227)) (node (lf 16712016057) (lf 6272631650169745866760) (lf 16712016057) (lf 16712016057))) (node (node (lf 1220629) (lf 105562444922938) (lf 7674737338654227218470) (lf 1220629)) (node (lf 34638307680295) (lf 918820094346887196) (lf 34638307680295) (lf 34638307680295)) (node (lf 14967038151) (lf 105561572819008) (lf 14967038151) (lf 14967038151)) (node (lf 3293467) (lf 6272559594774731063308) (lf 3293467) (lf 3293467))) (node (node (lf 990895282651873420) (lf 1026940568519524363) (lf 7674728344649111994430) (lf 990895282651873420)) (node (lf 105565935550622) (lf 8043744281021662281772) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025195735) (lf 1026938371241181270) (lf 123710025195735) (lf 123710025195735)) (node (lf 3424585) (lf 7453376395475658784780) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630683653) (lf 12214919222) (lf 7231871356900223533078) (lf 4630683653)) (node (lf 11208532105) (lf 13690830906) (lf 11208532105) (lf 11208532105)) (node (lf 117661100425350) (lf 100064014319670) (lf 117661100425350) (lf 117661100425350)) (node (lf 17248690353) (lf 5534653800828964536328) (lf 17248690353) (lf 17248690353))) (node (node (lf 385035) (lf 819749699509993516) (lf 8560199061995336056858) (lf 385035)) (node (lf 35737416622125) (lf 8043555121041219354652) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556881) (lf 116556688949306) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018049) (lf 8191102041038283653128) (lf 17249018049) (lf 17249018049))) (node (node (lf 954862087049461892) (lf 954868679756480519) (lf 7453376411968333201450) (lf 954862087049461892)) (node (lf 135802102669463) (lf 9150593952646429409308) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354475983060) (lf 117656200593480) (lf 136354475983060) (lf 136354475983060)) (node (lf 3260711) (lf 7305586270103599759372) (lf 3260711) (lf 3260711))) (node (node (lf 12819095703) (lf 125352782102539) (lf 8560181070686570725444) (lf 12819095703)) (node (lf 1153027620231151800) (lf 819754093060210740) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490641) (lf 1103475376321282056) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490133) (lf 6493947549655459119124) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 14362402902) (lf 999900282413105174) (lf 319495)) (node (lf 15637815433) (lf 12885737536) (lf 15637815433) (lf 15637815433)) (node (lf 99739700883462732043010058) (lf 100064014434358) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859795) (lf 6124985639985762959368) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 1116987274916986924) (lf 7231979450987862016036) (lf 5435957261)) (node (lf 3691421747) (lf 810733701679185948) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 136347898544186) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 855785093397463048) (lf 3178761) (lf 3178761))) (node (node (lf 7896026205551422750854) (lf 136347495497739) (lf 7674728336952530599984) (lf 7896026205551422750854)) (node (lf 136902151184567) (lf 7084369473998944649260) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 954875279644983372) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473717) (lf 8560027917512914272268) (lf 3473717) (lf 3473717))) (node (node (lf 2886000675) (lf 117658213859356) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 7822284277342989189172) (lf 15235342531) (lf 15235342531)) (node (lf 6778806309) (lf 134702523645972) (lf 6778806309) (lf 6778806309)) (node (lf 3440993) (lf 7674593213570546450452) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 7453340371076686266388) (lf 548883)) (node (lf 11611185315) (lf 11543756844) (lf 11611185315) (lf 11611185315)) (node (lf 125908377247941) (lf 7896161325630509187124) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400238713586335814) (lf 1103490772168654896) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 1269899) (lf 1138814) (lf 7453223280784909303834) (lf 1269899)) (node (lf 24741897609229) (lf 117661971955796) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 1026920779055136822) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130743) (lf 7674521149379438624776) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422740499) (lf 918834384642424843) (lf 891813892429758502) (lf 3422740499)) (node (lf 103915996995733) (lf 7896071240443822080028) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 9150539929242110165056) (lf 1761367) (lf 1761367)) (node (lf 3227925) (lf 8191246156226359771144) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 981902375839809622) (lf 909835988728627270) (lf 15944730714125)) (node (lf 35738356244535) (lf 963864884029227052) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 8412724220483030745172) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522881) (lf 909828289194442764) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 9060286475) (lf 8560226080294565445652) (lf 1597587)) (node (lf 30239724199971) (lf 12214403126) (lf 30239724199971) (lf 30239724199971)) (node (lf 47834057990211) (lf 1026919677932896308) (lf 47834057990211) (lf 47834057990211)) (node (lf 15168258218) (lf 1103496271069052996) (lf 15168258218) (lf 15168258218))) (node (node (lf 112711552835717) (lf 1008892087498440732) (lf 936849887898239002) (lf 112711552835717)) (node (lf 846773498580123812) (lf 136354072559706) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989323) (lf 8456306746) (lf 6375989323) (lf 6375989323)) (node (lf 2105533) (lf 7305649318299359805448) (lf 2105533) (lf 2105533))) (node (node (lf 10182836931262867980292) (lf 117653516009483) (lf 8560199068592405823526) (lf 10182836931262867980292)) (node (lf 65425170161687) (lf 9150539909450900865052) (lf 65425170161687) (lf 65425170161687)) (node (lf 14430036119) (lf 1008918473160097864) (lf 14430036119) (lf 14430036119)) (node (lf 3440925) (lf 7231790286609372577804) (lf 3440925) (lf 3440925))) (node (node (lf 253979) (lf 119855223881739) (lf 7674737351848366751806) (lf 253979)) (node (lf 12819284126) (lf 8412697176895033917484) (lf 12819284126) (lf 12819284126)) (node (lf 123160269373654) (lf 9150612001129799385178) (lf 123160269373654) (lf 123160269373654)) (node (lf 3195211) (lf 8191264172823892541452) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 1138746) (lf 8191102048734865047574) (lf 11074084997)) (node (lf 15637815463) (lf 15033172026) (lf 15637815463) (lf 15637815463)) (node (lf 57729796874311) (lf 7896071254737473241142) (lf 57729796874311) (lf 57729796874311)) (node (lf 974899) (lf 6272523563778688778248) (lf 974899) (lf 974899))) (node (node (lf 647215) (lf 94567328710700) (lf 7453232293481722200100) (lf 647215)) (node (lf 1369129474381430800) (lf 9150359765465805717532) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1728595) (lf 1008926169741606970) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 7231889363602151653384) (lf 3162371) (lf 3162371))) (node (node (lf 10256632915856606773254) (lf 1008911876090232843) (lf 8191264189316566958122) (lf 10256632915856606773254)) (node (lf 135802505322663) (lf 1026906485403975708) (lf 135802505322663) (lf 135802505322663)) (node (lf 16644833494) (lf 1026943867054456904) (lf 16644833494) (lf 16644833494)) (node (lf 3195179) (lf 8559964867118130970636) (lf 3195179) (lf 3195179))) (node (node (lf 4362330141) (lf 9329164390) (lf 8560289157077627813956) (lf 4362330141)) (node (lf 1597507) (lf 8264961099116549947444) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1103489669972656136) (lf 1859683) (lf 1859683)) (node (lf 3490135) (lf 7305604288900155785236) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1368199) (lf 14630469643) (lf 8560145016600784257046) (lf 1368199)) (node (lf 1044931881714614408) (lf 14227767368) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13758980291) (lf 918834386387435574) (lf 13758980291) (lf 13758980291)) (node (lf 2040053) (lf 7010429355525432049672) (lf 2040053) (lf 2040053))) (node (node (lf 401425) (lf 864790088797028363) (lf 7674728330355460833316) (lf 401425)) (node (lf 3959873587) (lf 7084369465202851627036) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 1008911876090298432) (lf 14430134419) (lf 14430134419)) (node (lf 3293449) (lf 936849886690279432) (lf 3293449) (lf 3293449))) (node (node (lf 50031738707987) (lf 1008918476045942860) (lf 7674737344151785357360) (lf 50031738707987)) (node (lf 16711688377) (lf 819749698637578284) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253801626) (lf 8265123241897275113548) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408183) (lf 7305658327697637818380) (lf 3408183) (lf 3408183))) (node (node (lf 11476967587) (lf 10469818396) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 864790091347263540) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1103509461987557396) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391845) (lf 7305676346494193844244) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 7453367392674450538516) (lf 1138821)) (node (lf 125906229436579) (lf 12080185396) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276964839618) (lf 954862085505450036) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66527500755045) (lf 1103509463866605616) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42334217805837) (lf 85765799510027) (lf 828755800259641370) (lf 42334217805837)) (node (lf 3288703013) (lf 14227914836) (lf 3288703013) (lf 3288703013)) (node (lf 114912724033677) (lf 918839882200645690) (lf 114912724033677) (lf 114912724033677)) (node (lf 206716307161192) (lf 828747002958528520) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013707411) (lf 1026920777309929483) (lf 1044936279760633894) (lf 12013707411)) (node (lf 101716973625493) (lf 864776898818342940) (lf 101716973625493) (lf 101716973625493)) (node (lf 65427317907527) (lf 8412697187890150195264) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227927) (lf 8560199052099731406856) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186389) (lf 117656804704342) (lf 936859785516154954) (lf 103914386186389)) (node (lf 69823350956079) (lf 7822338316140471222316) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701855) (lf 1026937270118940756) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195205) (lf 7305766414088694906892) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 10470088732) (lf 7231817313704694988822) (lf 872488965)) (node (lf 10847144907794593103878) (lf 119858981978166) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98530627489893313900199942) (lf 918834384642457654) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2105577) (lf 1103496271203270726) (lf 2105577) (lf 2105577))) (node (node (lf 7527046280383705464964) (lf 85770967498780) (lf 7453367395972985421850) (lf 7527046280383705464964)) (node (lf 846773498580074636) (lf 136354475212896) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750412361) (lf 1008918473160097850) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753864720572) (lf 6272640657369000624136) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 117110136283283) (lf 136347495383051) (lf 8560081977201117233194) (lf 117110136283283)) (node (lf 11437512780695877238806) (lf 8412679153700431380508) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976533143) (lf 112158642372680) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211553) (lf 8191020978444014092300) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 1117015861950873696) (lf 8191264200311683235902) (lf 2080595991)) (node (lf 106115691421881) (lf 1026915279886385196) (lf 106115691421881) (lf 106115691421881)) (node (lf 122610177982622) (lf 123153758863456) (lf 122610177982622) (lf 122610177982622)) (node (lf 3178833) (lf 828744804740546580) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 12886040640) (lf 7305703369191469744150) (lf 13221601413)) (node (lf 12416589989) (lf 1032250) (lf 12416589989) (lf 12416589989)) (node (lf 44535120437257) (lf 864791190858891318) (lf 44535120437257) (lf 44535120437257)) (node (lf 1666396739890462770) (lf 7231754255613330292744) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302673) (lf 963864887317676076) (lf 828759099465662500) (lf 1302673)) (node (lf 106114751766673) (lf 7084360458003596869660) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933395) (lf 1026943867054456890) (lf 5704933395) (lf 5704933395)) (node (lf 3227907) (lf 8560054936911655288840) (lf 3227907) (lf 3227907))) (node (node (lf 100615985488019) (lf 1116998270033264704) (lf 891813893100847152) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 7084360466799689891884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 1117018059967332424) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178801) (lf 828747003226963980) (lf 3178801) (lf 3178801))) (node (node (lf 6510092305) (lf 94568469331996) (lf 8560289158177139441734) (lf 6510092305)) (node (lf 6644392003) (lf 864790088797077556) (lf 6644392003) (lf 6644392003)) (node (lf 6913024035) (lf 1103509461182251016) (lf 6913024035) (lf 6913024035)) (node (lf 3490139) (lf 828752501322055700) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205138888510980100) (lf 15033524320) (lf 8191237156723686408214) (lf 9740205138888510980100)) (node (lf 1400875) (lf 15301640264) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 8265096208204882935862) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 7674512142180183867400) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 963869285364187188) (lf 7674755351953225105444) (lf 11879456909)) (node (lf 12148170899) (lf 8412535038512355262492) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 7822338327135587500096) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244301) (lf 7305766411889671651336) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 112158642372615) (lf 8560226095687728234544) (lf 85232590957989897410068490)) (node (lf 1414164371814629418) (lf 981879282807029804) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853205) (lf 9150593979034708475980) (lf 14832853205) (lf 14832853205)) (node (lf 3359035) (lf 7305676342096147333132) (lf 3359035) (lf 3359035))) (node (node (lf 12013854883) (lf 100067101294636) (lf 12013854883) (lf 12013854883)) (node (lf 46734412128323) (lf 981883680853655604) (lf 46734412128323) (lf 46734412128323)) (node (lf 125909316706469) (lf 1103490770692259866) (lf 125909316706469) (lf 125909316706469)) (node (lf 3285391) (lf 7453277320681902964756) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3473779) (lf 891813891221798932) (lf 286725)) (node (lf 1351717) (lf 116559775957036) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 7822338320538517733428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099004218327990436) (lf 134702523793446) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 79174032212100) (lf 835595) (lf 7674755344256643710998) (lf 79174032212100)) (node (lf 10994520702000933650442) (lf 117661435084876) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5167996941) (lf 963870384271835190) (lf 5167996941) (lf 5167996941)) (node (lf 8523800679) (lf 6124994647185017716744) (lf 8523800679) (lf 8523800679))) (node (node (lf 936845489248239752) (lf 1116991671687872523) (lf 828755801064947750) (lf 936845489248239752)) (node (lf 29140480991253) (lf 981870486714007580) (lf 29140480991253) (lf 29140480991253)) (node (lf 186922681532436) (lf 9150503900445091135552) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211535) (lf 7305793433487435923464) (lf 3211535) (lf 3211535))) (node (node (lf 8043492070650799079562) (lf 1008922873824018516) (lf 999903583229689918) (lf 8043492070650799079562)) (node (lf 12953559213) (lf 7822284272944942678060) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1117004866230616140) (lf 15101304989) (lf 15101304989)) (node (lf 3211583) (lf 7231916387398939181068) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1204359) (lf 3408255) (lf 7674737328758622568468) (lf 1204359)) (node (lf 15369412773) (lf 123157382692916) (lf 15369412773) (lf 15369412773)) (node (lf 1026937276964839556) (lf 8265123228703135580212) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1908965) (lf 134705745166440) (lf 1908965) (lf 1908965))) (node (node (lf 95117487743109) (lf 954848891969896476) (lf 8191120065332397817882) (lf 95117487743109)) (node (lf 103915460059301) (lf 125358687682646) (lf 103915460059301) (lf 103915460059301)) (node (lf 990906280989769868) (lf 1026926274868150330) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712130745) (lf 7674539163777948139528) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013756563) (lf 100064618856502) (lf 8191237165519779430438) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 8412634117704157593628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967038163) (lf 9150611986836148224064) (lf 14967038163) (lf 14967038163)) (node (lf 3195163) (lf 5682263784414951669772) (lf 3195163) (lf 3195163))) (node (node (lf 846763051944411276) (lf 117657073336406) (lf 1044957171689521246) (lf 846763051944411276)) (node (lf 96111964126363120197550110) (lf 8043735273822407524396) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364418639) (lf 8412724221582542372950) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260743) (lf 7453367388276404027404) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483134469) (lf 11543863340) (lf 7674584207470803320854) (lf 2483134469)) (node (lf 100066766635142) (lf 12214845494) (lf 100066766635142) (lf 100066766635142)) (node (lf 117661100425350) (lf 1026920777309962294) (lf 117661100425350) (lf 117661100425350)) (node (lf 1712305) (lf 1103509466014089296) (lf 1712305) (lf 1712305))) (node (node (lf 385041) (lf 85771236130844) (lf 8560181047596826542106) (lf 385041)) (node (lf 4228243499) (lf 16643981414) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502292496) (lf 981901273039798330) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1720444884563509310) (lf 7305658325498614562824) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 810733704834072708) (lf 105557948629003) (lf 8560145027595900534826) (lf 810733704834072708)) (node (lf 105015777091735) (lf 981870489130188828) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711868629) (lf 1008923970718318664) (lf 16711868629) (lf 16711868629)) (node (lf 3162407) (lf 6493929530858903093260) (lf 3162407) (lf 3162407))) (node (node (lf 10671579287) (lf 1117018060974129252) (lf 7453376426261984362564) (lf 10671579287)) (node (lf 141300197695665) (lf 1116987274044571692) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025212113) (lf 1103464381204840456) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375445) (lf 6051225691885624573972) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 13691314252) (lf 891813891356016662) (lf 1105927)) (node (lf 15637717129) (lf 119859653066816) (lf 15637717129) (lf 15637717129)) (node (lf 12101532530700077023240) (lf 1008906378532159542) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 2023651) (lf 5534689829625983565832) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 94567060521004) (lf 909828290805055524) (lf 1140957193)) (node (lf 1450129) (lf 8043591149838238384156) (lf 1450129) (lf 1450129)) (node (lf 6107586579) (lf 125352782102586) (lf 6107586579) (lf 6107586579)) (node (lf 3514795) (lf 7674638242969750470664) (lf 3514795) (lf 3514795))) (node (node (lf 963857191810515078) (lf 123154631229512) (lf 8560145030894435418160) (lf 963857191810515078)) (node (lf 12416639157) (lf 8412526040109193527340) (lf 12416639157) (lf 12416639157)) (node (lf 122610379350219) (lf 8412670172889455689804) (lf 122610379350219) (lf 122610379350219)) (node (lf 3375413) (lf 7674539165976971395084) (lf 3375413) (lf 3375413))) (node (node (lf 1335331) (lf 10469572636) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 98964502691892) (lf 15235326147) (lf 15235326147)) (node (lf 1859747) (lf 1103472078591655956) (lf 1859747) (lf 1859747)) (node (lf 3342687) (lf 828753600833699860) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286731) (lf 3375481) (lf 1044936278552674324) (lf 286731)) (node (lf 10773132750418740527108) (lf 125355869110316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289283) (lf 8412634130898297126964) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 134702523875376) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 352267) (lf 16644137080) (lf 8560289131788860375062) (lf 352267)) (node (lf 26941055131685) (lf 13691043916) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167947789) (lf 9150593966940080570422) (lf 5167947789) (lf 5167947789)) (node (lf 7986798647) (lf 7231799291609604079624) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422724115) (lf 100064886734902) (lf 7453277330577507614758) (lf 3422724115)) (node (lf 169328347742228) (lf 85770363158556) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832803989) (lf 8265096213702441074752) (lf 14832803989) (lf 14832803989)) (node (lf 3326223) (lf 8560172030501967134728) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 116557293273172) (lf 936856486981271620) (lf 1286173)) (node (lf 12684992669) (lf 9150449846254446313516) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 8412697198885266473044) (lf 1826911) (lf 1826911)) (node (lf 3375425) (lf 855785093665898508) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 1105931) (lf 8191264177221939052564) (lf 1335435)) (node (lf 125906229436549) (lf 12080627764) (lf 125906229436549) (lf 125906229436549)) (node (lf 47834058006599) (lf 8412724202890844700724) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859755) (lf 1103496270666399806) (lf 1859755) (lf 1859755))) (node (node (lf 112711552868493) (lf 963856091493089308) (lf 882806692369694746) (lf 112711552868493)) (node (lf 97318390243469) (lf 123159932829786) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 119852807815226) (lf 5436465223) (lf 5436465223)) (node (lf 9445854497302812360888) (lf 6493992579054663139336) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 29139004465171) (lf 9060286522) (lf 8560181054193896308774) (lf 29139004465171)) (node (lf 30239992635415) (lf 7896161312436369653788) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577716439) (lf 1116998269160849472) (lf 16577716439) (lf 16577716439)) (node (lf 3326235) (lf 6493920523659648335884) (lf 3326235) (lf 3326235))) (node (node (lf 8117414155484147122316) (lf 1117012562409111563) (lf 8191237178713918963774) (lf 8117414155484147122316)) (node (lf 12886466742) (lf 8412679162496524402732) (lf 12886466742) (lf 12886466742)) (node (lf 123710025195679) (lf 8412724223781565628506) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457353) (lf 7674737324360576057356) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630814725) (lf 12214951990) (lf 7305658333195195957270) (lf 4630814725)) (node (lf 15637733541) (lf 14227767354) (lf 15637733541) (lf 15637733541)) (node (lf 44535120453701) (lf 864791188845625398) (lf 44535120453701) (lf 44535120453701)) (node (lf 140753059315888) (lf 5682227753418909384712) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 385031) (lf 94567060160556) (lf 8560226083593100328986) (lf 385031)) (node (lf 11215908654132681342992) (lf 8264916049926136627228) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027432081) (lf 981902372551442490) (lf 14027432081) (lf 14027432081)) (node (lf 2105569) (lf 8560036922513145774088) (lf 2105569) (lf 2105569))) (node (node (lf 7822230220957683957892) (lf 954868679756480523) (lf 7674737340853250474026) (lf 7822230220957683957892)) (node (lf 105015642841255) (lf 1008892086894460956) (lf 105015642841255) (lf 105015642841255)) (node (lf 15034138836) (lf 1008926169741606984) (lf 15034138836) (lf 15034138836)) (node (lf 3309863) (lf 7453160222693544607756) (lf 3309863) (lf 3309863))) (node (node (lf 14966579351) (lf 125353654730852) (lf 7674755369545411149892) (lf 14966579351)) (node (lf 1153027620231151792) (lf 7822239241346715402292) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101305041) (lf 1103478674856214536) (lf 15101305041) (lf 15101305041)) (node (lf 3539285) (lf 828747003763834900) (lf 3539285) (lf 3539285)))) (node (node (node (lf 581639) (lf 14362001419) (lf 7305766419586253045782) (lf 581639)) (node (lf 15637880969) (lf 136352327729216) (lf 15637880969) (lf 15637880969)) (node (lf 12175202411205714526218) (lf 7822338321638029361206) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1859763) (lf 6272559592575707807752) (lf 1859763) (lf 1859763))) (node (node (lf 139273) (lf 94567060717612) (lf 7305766427282834440228) (lf 139273)) (node (lf 3959857203) (lf 9150395794262824747036) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 918839882200711232) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 882806691161735176) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 9060728904) (lf 8191237171017337569328) (lf 1269787)) (node (lf 16711622839) (lf 819749695013699628) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 8043744298613848326220) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506485) (lf 6272640659568023879692) (lf 3506485) (lf 3506485))) (node (node (lf 3422871587) (lf 119857237147676) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 8043645206227906461748) (lf 14161633475) (lf 14161633475)) (node (lf 55531981545509) (lf 1103489670777962516) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490145) (lf 8191102047635353419796) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548899) (lf 3473785) (lf 7674701299961603538964) (lf 548899)) (node (lf 12148056227) (lf 100067638165556) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289221) (lf 8043735278220454035508) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400238713586335782) (lf 1103492971191943216) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 1400971) (lf 774704906874748956) (lf 828753601236353050) (lf 1400971)) (node (lf 3020251173) (lf 119860995244116) (lf 3020251173) (lf 3020251173)) (node (lf 121509793849541) (lf 100064014680118) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577650871) (lf 8191029983444245594120) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570224147) (lf 954863185621057590) (lf 909828290939273254) (lf 5570224147)) (node (lf 99517816152213) (lf 8043645193033766928412) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641470535) (lf 954868682575216704) (lf 52232641470535) (lf 52232641470535)) (node (lf 3277077) (lf 8560181037701221892104) (lf 3277077) (lf 3277077))) (node (node (lf 1946329101) (lf 1008923973335646294) (lf 936857586492899398) (lf 1946329101)) (node (lf 69823350956091) (lf 1026915279751938092) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690001999) (lf 1008922871609426004) (lf 53332690001999) (lf 53332690001999)) (node (lf 3547567) (lf 936849886958714892) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 117656804573195) (lf 8560289130689348747284) (lf 1597603)) (node (lf 56628003266595) (lf 112162400469046) (lf 56628003266595) (lf 56628003266595)) (node (lf 56630151012419) (lf 9150611980239078457396) (lf 56630151012419) (lf 56630151012419)) (node (lf 827469) (lf 1103503967650562116) (lf 827469) (lf 827469))) (node (node (lf 112711552966797) (lf 1008892084880637963) (lf 999900282681540634) (lf 112711552966797)) (node (lf 792728653582860428) (lf 14630764634) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 954875276826345530) (lf 6375989319) (lf 6375989319)) (node (lf 2007261) (lf 7453223270889304653832) (lf 2007261) (lf 2007261))) (node (node (lf 10182981046450943836164) (lf 119852807700491) (lf 8560226090190170095654) (lf 10182981046450943836164)) (node (lf 65424633159703) (lf 954848891365916700) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650839) (lf 1026932871938015304) (lf 16577650839) (lf 16577650839)) (node (lf 3490077) (lf 7305577262904345001996) (lf 3490077) (lf 3490077))) (node (node (lf 253975) (lf 119856096591962) (lf 8191246185913173721150) (lf 253975)) (node (lf 1581121) (lf 9150566939844758159404) (lf 1581121) (lf 1581121)) (node (lf 1008928926708973726) (lf 1026940570264436826) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244363) (lf 8560199054298754662412) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 12885426183) (lf 7305676347593705472022) (lf 13221568645)) (node (lf 12416508041) (lf 15301640250) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453641) (lf 8043645207327418089526) (lf 44535120453641) (lf 44535120453641)) (node (lf 811091) (lf 6493884492663606050824) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 918828891312324652) (lf 828755800930730020) (lf 81605370723245044590002182)) (node (lf 12953460909) (lf 774704906270769180) (lf 12953460909) (lf 12953460909)) (node (lf 5839167571) (lf 1026940568519524410) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 7305676339897124077576) (lf 3187075) (lf 3187075))) (node (node (lf 10256777031044682629126) (lf 1026926274868150283) (lf 8560199070791429079082) (lf 10256777031044682629126)) (node (lf 135802505322647) (lf 1116978477951549468) (lf 135802505322647) (lf 135802505322647)) (node (lf 16644833492) (lf 1117015860944044104) (lf 16644833492) (lf 16644833492)) (node (lf 3244331) (lf 6051225687487578062860) (lf 3244331) (lf 3244331))) (node (node (lf 4362313745) (lf 136348502573176) (lf 8560199086184591867974) (lf 4362313745)) (node (lf 4765294659) (lf 8412535051706494795828) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 1103490769484300296) (lf 6913040483) (lf 6913040483)) (node (lf 3359067) (lf 7453178241490100633620) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 14630871130) (lf 7305793441184017317910) (lf 1630343)) (node (lf 1044936279761125512) (lf 14362001480) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14698520779) (lf 9150503894947532996662) (lf 14698520779) (lf 14698520779)) (node (lf 2007269) (lf 7231790284410349322248) (lf 2007269) (lf 2007269))) (node (node (lf 663569) (lf 98965106786356) (lf 7453376408669798318116) (lf 663569)) (node (lf 3691405347) (lf 819740898920677404) (lf 3691405347) (lf 3691405347)) (node (lf 14698569923) (lf 1026926274868215872) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 999900281473581064) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 1026932874555457612) (lf 7674755358550294872112) (lf 85231410240267290920763402)) (node (lf 1116998273120780468) (lf 864785690750566444) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 990912328639266970) (lf 8412697194487219961932) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3424567) (lf 7453232280287582666764) (lf 3424567) (lf 3424567))) (node (node (lf 12013838499) (lf 136349911810076) (lf 12013838499) (lf 12013838499)) (node (lf 42336097181763) (lf 9150449850652492824628) (lf 42336097181763) (lf 42336097181763)) (node (lf 6778560549) (lf 1103489670912180246) (lf 6778560549) (lf 6778560549)) (node (lf 3457381) (lf 7453250299084138692628) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 7674728321559367811092) (lf 1204357)) (node (lf 12148121765) (lf 112162266251316) (lf 12148121765) (lf 12148121765)) (node (lf 954875284410613892) (lf 8043744285419708792884) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731273498697) (lf 134702926594110) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 80999653353768227677749252) (lf 864776894657298443) (lf 7231889373497756303386) (lf 80999653353768227677749252)) (node (lf 3288702989) (lf 136353669906516) (lf 3288702989) (lf 3288702989)) (node (lf 121510062301325) (lf 954868679756480570) (lf 121510062301325) (lf 121510062301325)) (node (lf 206716307161192) (lf 7010456377123196321800) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161191059) (lf 1026920779927552054) (lf 7453340380972290916390) (lf 14161191059)) (node (lf 103915996881045) (lf 1008892084880998428) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641372183) (lf 9150566950839874437184) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 8191291192222633558024) (lf 3277079) (lf 3277079))) (node (node (lf 103914386186381) (lf 1117010364392734806) (lf 999910180299456586) (lf 103914386186381)) (node (lf 34638576148527) (lf 8043699245025388494892) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909938767) (lf 9150611997831264501844) (lf 52232909938767) (lf 52232909938767)) (node (lf 3342661) (lf 7453340366678639755276) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409359877) (lf 10469212171) (lf 7305604289999667413014) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 123157516910646) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217785703672605851654) (lf 954863182198292534) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908945) (lf 1103503967784779846) (lf 1908945) (lf 1908945))) (node (node (lf 7527046286980976582794) (lf 1116978478555529244) (lf 7674728324857902694426) (lf 7527046286980976582794)) (node (lf 3288719403) (lf 15033417824) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 1026932871938015290) (lf 53331750395977) (lf 53331750395977)) (node (lf 210015244697694) (lf 6494001586253917896712) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 99516339626117) (lf 136348770959418) (lf 891813892698193962) (lf 99516339626117)) (node (lf 105015777091763) (lf 963856090620674076) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804653068439) (lf 1008922871206674504) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244321) (lf 8559955859918876213260) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 1117015860944044043) (lf 8560199081786545356862) (lf 4228112411)) (node (lf 106115691421873) (lf 9150611975841031946284) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843297) (lf 125352782119012) (lf 1843297) (lf 1843297)) (node (lf 3211601) (lf 7305586274501646270484) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 589831) (lf 7453277321781414592534) (lf 11074183301)) (node (lf 11879620745) (lf 12885491776) (lf 11879620745) (lf 11879620745)) (node (lf 57729259970569) (lf 9150449851752004452406) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023669) (lf 7305541231908302716936) (lf 2023669) (lf 2023669))) (node (node (lf 1302667) (lf 963864887586111532) (lf 7453277329477995986980) (lf 1302667)) (node (lf 12953460909) (lf 810733699665920028) (lf 12953460909) (lf 12953460909)) (node (lf 6107619411) (lf 1117015860944044090) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 828759097586614280) (lf 3252619) (lf 3252619))) (node (node (lf 118208171532435) (lf 105561572507659) (lf 909828291610361904) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 810742495758942252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275530) (lf 125352782102600) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211569) (lf 7010456379322219577356) (lf 3211569) (lf 3211569))) (node (node (lf 1297071879068286992) (lf 98966515908636) (lf 8560289163674697580624) (lf 1297071879068286992)) (node (lf 97322144410151951708749891) (lf 918833285130829876) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1876195) (lf 1103463281961631756) (lf 1876195) (lf 1876195)) (node (lf 3539291) (lf 7305649324896429572116) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740205138888510980100) (lf 15301927012) (lf 8560172038198548529174) (lf 9740205138888510980100)) (node (lf 32438747504683) (lf 835656) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921925) (lf 8412670160794827784246) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523817079) (lf 8191020976244990836744) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940557) (lf 981883683873701940) (lf 8191264186018032074788) (lf 14026940557)) (node (lf 12282388643) (lf 819740902544556060) (lf 12282388643) (lf 12282388643)) (node (lf 186922681647172) (lf 7896125303430559924288) (lf 186922681647172) (lf 186922681647172)) (node (lf 3260685) (lf 7453340364479616499720) (lf 3260685) (lf 3260685))) (node (node (lf 120407194837147) (lf 112158642372619) (lf 882809992917844030) (lf 120407194837147)) (node (lf 1414164371814629402) (lf 1026915279751823404) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853197) (lf 1026932872072429644) (lf 14832853197) (lf 14832853197)) (node (lf 3391803) (lf 7453250294686092181516) (lf 3391803) (lf 3391803))) (node (node (lf 15235080355) (lf 11543199788) (lf 15235080355) (lf 15235080355)) (node (lf 46734412161093) (lf 1008905279020531764) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474179749) (lf 1103490771363348516) (lf 128108474179749) (lf 128108474179749)) (node (lf 3482023) (lf 7674638249566820237332) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p38150 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b7e07884b70c1e1b7a9c2c0ff05791c3e38780d6a707035c382881d0dda01fa9c0c5110aad4dfe0348156a6fb0e540ef45cd8b8217329bdd30d0f811b7e22c80690dbd4de61498284a6ef1c1406b46d781ae0ee436b5375851a0b4299ad29b0479200e41088030cb91d3e04f93350e9d4dce24e83e10a22107a9b5c06926d54dc69868760888f0f84223536f81de4db60348082a6d7010403d536981de0b04954536780d24af29b2c0690086117c03e536381e24d861dc82d4a5af170426452a980d24b1c3f2874f0476004c00392a8a58f01a437a872125ad090696382408f131ff43c4535f822606f40478379066205dc9a4935da5961ca2957c01901ae4abc36c535b80e6073c2988166a6ab06fc0469354a6b307d415c535782324c623d5c78d0f554d561d381770f161f9439652e7a5ce035a9a9c70701ad4ac61bc80d7256205da2e6c0d7099217343825351807e01a4077819100fa1c4c09a534fa61e077a9a6c17115614d2e98686fca693044c0aa534789be16442b053458b2236ea9a1c39707754d06413877f90421dfa99fc06901de06dc0ef8155267b4b2c39f533b8ffa1d6299cc7c50f1a1c0a99bc75b266b1f943805333812603f415792f2a513136494446e78dce1f32998c67f0d3d4cbe41387d990421f62409c81510251c3638680d68f9320843e4532d85de0c2a913c753244e0b3a995c1ed25e34bc494c525d87761df692e877ca65349bc18453278d121664361532585de0c22991c1c907694c8617283caa63f1dc43cb881b0d414c7617a83a306fd208e412882324e51c4e389881f0ddd4c6e177837f0efa2094407869e97632edc2d08bb0a58703ec961529381ba037c949531980e607341a38164a60f0bbc983531785064c5606b92af0ea94c4e40e8752a62320343a5530f8e7e4c3640686f0a61706440ef52f980da4be2984c06b01ae4b240ad46d78e0a1b5c3ae82d4a60f0c24927837ea60b20943be530386d60ed2980c29305054bfe18492d1a4de1a7a37dd2d10df54bf614192fb8eaa4b4696882d0a5f300fc03d5271a4e21a7a97bc81f0df54bd6382875301ae05cc14352f380b602e296ec08f00da07b496e92f185064bbe3a492ed903e1d52963d2c70e954bae03692dca5d306d40c980d701424b9e382881d0df14b96075829b05a14b0e049805101712d465698aed04162d42371c7470e9e1b5c37186ed0f524b0a971c70901ad1b7e06b87050e121b5c36f86ed0f4a4b0e961807ea5c320343d252df8eca0b4296ec1ed04794b6e1ed851f08894b6606b87050dae1d7416852d780f600140aa52d5813e0b3c969c6fb25a3207c3af52cf8132038a966d2c901ad4b1696280d6a597203438e52c98e3a4b1e4068708a58b1c2c91081548ecb1b8c3b252c3801210fa960c81d0e311b6e03586daa57f01ac02080ef257b01ec94ac0d7252a1bb295dc7fd0e554ae619583aea54b4a943a352b7837a055295ac81d0e8d4ace40f87268f4320743d052b18e4e4abe40f87068f731cac3fe87b8a55b1cec0f04189812a062236dc11301ae1c1438387090dae1b6c36f873b0e4e1c740f081790b22055a955c11902c91c7e38f87fd0e994aa60aa807b254f1c64952c81d0dd94a8e39e92a1903e1c4a94fc2e507a54a76371874ea5371d3c06b86e30e19063604a818ca53307b411d418d8242063294bc2cf01ae1d7494ac81d0e094a4e02c80b8a52303741da528f8a2205328fbc09503191dee33f91f68dd31ba43bd528d8616493e927877ca51707f40ff8672a5131404943c7cd0d421b9e3738818a50b1bac92c52838cfe49cc375c6eb10454a06172927f8da2193a93ec37f24f7196c2b05279815a12aa93bc6810c421a7293ac7cd05de1b9c3b7830aa4e719fc3615247a48e1df2938c30b24df20443b4c8210ed149b640886a0a4cf19ec93346e590261b943c983ba8dd71bac40786a0a4d71b5c3de84c4a4d31a342198522a4cf0be419152658cea1b2431586aea4c7196c18552618cfe1a8292fc1f700714976375878ea4b71f2c28052598d161b0a92bc78f0ee720943b952558b861f2441087eaa4a7137c2b052519046493e4128766a49b0bb4185524b8afe1af2402c8050cb91f2e40a87caa4931f743f887828faf20943eb5247904a203a922c6e50eee0cea921c65d0fb6205440252418a461f1c3e8c8250fa11dae40a876a85d30ba4071523f87121af291ec589082a128a91dc57f08ee128a91cc5c3246f204c40a87ec8c0319dc30052358d160e6c19c523389ae13fa918c01f006a107a917c1f5054e0a2a916c317023a051a915c3e908f548a61688747244f20743ae5225870e1af2224c0770891488e3d392218ffa1c7a0fbc1f703f219ca90fc077088d487634985b4a43716142535219895a131a90bc071010d1f8640e87e0a42b04640a452138b0a12aa908c7a10b9b20743de447b813211ea2e3c5cd0b8e1af2907c67b044e1822903c09907c6481a906c07707c21122905c071089148260388103010d481e248847aa40b08bc10e8038a4071634900c38f0d7947fe331838923fb163435e51fb83f60a2a3fac8210fe947e62c286bc8b47168c35f51f78d3e47d636091f3901e47c64128822a3df04a40c351ed8d0a1a828f5c4ed09de00e28f4c2f5072a0df28f3c1fb048d47962c891e389be157a8f0c43308c5) (ReplayFast.packedGroup 6 0x1d7c9b192fd023205940b493a701e24f0e1dc82c305a94e9e0e781bf05863c6c07a80d7096e14d47885363858607b4086819123554bf6161808f03da0de41438755103e1d7c9b18e7a8e4f023c16180731d92426c07881bf06f20ee49138feb023205940b480dd039e44cc97e881f0e4e1d5414392f300264e9a97ec0690e0e035c25b85352255489e0c8874b03bd1c2607892f883531b3c32740878106021c856910f22760b240f692271f1603a40c992f1052a437c131915e810f020c161870925fa428c04680f50772489c7bf81932786021c8a041a783521aec0d353c38076015486c829b25a9021e03993c30232059406e8086a7873dfc7fb80452146064c07a808d25aa0a6c9dfc26321b14bf6161808f03da489c97e8f6505224bd697a8282a5fb07b416192fd1f2a4eee075829103264bc29c5c109023246ac9a4c19303223ce297ec1ed25fa0a44147930184c63daa97ec2c3011e0de414392f58eaa207c3af823ca5e3023c1bc82870eb61f9438091ab000a027a11ec2c304794a660c89008847b03d411e522780a203ec0398086a37f0a441478f6aa357023c0df8379277605da384d10921360ee407a837905861c2488b474b811e1d0439e87fd103e1d64393938a8e13023c13190d503d60a3c91382868107020c384911f0e5745948a29183217202343a580f50e551d2e147826321e11cae0f682c125f91136038844c8e131c24856910f2276417c38ec08d06f20b240f682870eae203438e82d28e130b0c22387090e5641647bf83310e96436413191408e9703ac03681e9053648a411d472b8586023c0f6872b20823d3c1bc82870eaa207c3af829101d60b42395c33103da023c03682c30e563d9414892f08e570cc40f6808f00da0b0c1bc92988e130b0c884909b20a23ddc04781bf06f2044c14882850eb61f94396819302ed11360288086888f014407d921685a706fc0368331269108f61dc82d281071d2c395911f22ca42e48a28eff20e2460c3848113037a03c40f6808d058208f480a844d047a405402c81bd01e207b404682c100da1d1c9b5807b0106111c878804301fe02b48d591bb08ae11848d991bf07c21d4e2ff84208e8f023438cc6ed103a1d4c980444781e24bf4078807b008646ac0418093051a02f423e849d23764ea422b91bd236601dc2968446847b044c0de80f103da0234160806d007e4be4376881d0daa1c643a392f50032055c11e83d5086e14549bcd21f23651c2608981bd01e207b404682c126f2063c0c89015089b4bf407882c100da024c146828f21e2016c05c80c101b603fc23e831d23764ea48de93bf101a1c2406b84af23664f04296844ca78300dc01a8231247a053a223c07b0086111c8d553bf80da1bc438e808326fe115c28a844b23654ea69d484b10b821c1440e93bd8f7a131a9bcc113037a023403681790e521c9c406881f0de21c74383807b01064dfc06b8043085e4ef2395d3bf221e4424764909b20a20b0c047837900d203c40df81130e5605f42ac83b926f244cc9e087570eaa203440f871d0e7a4dfc0f285150b7e16d29e0c0f100d2023c1618287000e01ec9d0c6f1101a1d849b053798226023c9d09378a5e7023c0498287050a07ac14692f321a94e863ab8755101a207c38e87072782055a395c0f100d20de404782c30e521cac40687fd0de21d649d052c7837e03c4034837905864d2438c881d0dda01a404792c70fca1d6c9d0d3a1050d4efe16493bf0662410482f8e9320b20234078837903da0a1c3aa881f0ebe4d829dfd3bf1d4a42b482081c326d14efe164806d011a4f1c0df93c322751e2e33386348e974efc3a5878b221e4424764909b1eee0b0c04793c586f203c401e8291050a1d6c3f287010326027a995c2c305a51e2e198878b20811d2e9df932b277e02340df874b221e442476490511eee0b0c1bc806905220a143ab880d0e3a4d223a5c1bf011a01b416493c51dca44ec82f8f8b06f207b408980e7007a0a1c3ab8755101a207c36e871d0e961c1c00c815b0486035c9e5c3d5086e4f2628a921f22e54f16164806d011a4f149e3c37903da4a661438757101a1d2c94c53c5837e4f0e82c93691db14f062cf80d6a77f447c8b290b9228a3bfc7cf82c1011a07b4078829125f94ef68d5920d23654cae84d90ad1eca428c03682c901160a4499553bba6760a1a9dcc5b90b764ede2788576a6774cec395478b811a0b24198905f1d2641647a780f106f207b414892fb050d0f463f2878a87930f4435a83c8a76b0cc483453b385ca0eba5d6c59917591eee3c687ba8e4b2074392474f858203ac94c82910e9d4ec60858154a75f02540e592e6a62b4c54143520980ae48229d6c29b01d64a5a9d5c06d04794ea607c84b101ad1c2e38580d6a74f063c0bb535f80da4d7a9d2c06d06620902973c10501c52c0697380a295e72bcc1cd8b008e2f1ff438b539980ee4e629d1c7a10dd949ae06b926b0e094cf699e81e4a743001c03d42418482035a9cfc2c525314e763d187b5903e1ed29cdc09701c54e6629a816685c30b84071539388fa1312964c0d72592055a3d2c0d70e0a1c2440e880d0dda1e949c9843ca72f01d4071539588ba130a9c6c1bf011a4e329c9c00900fd4e462df84c8a71f0cc4954538d82260cc4984538b850e004c0bb5389807a028a9c3d30d0ead)) (q (ReplayFast.packedGroup 6 0x428c0c993bf20830b04716c0eb008e0a6c8fd4789a57e059a3c3c03d0df703ac1d4429f8dde4bdc14f809e87531bec04f423d850a07b4160808700fe0cac11e8f6505220a0c3ab93110ea908f60f682c10f0e0a1c141837905223e7a043c28500fe0cac9168447050a01fc04390a3228a3b6404681bf07721d6c7fb832b0ffe416408c8059228a03c470682c1012601b48a0935b22aa08f411d81e921b24b1c8a686df0e0908f61dc874d253a4ad43a087890e1a1d741d484b1047a166c8a9828d03c603fc0c780b8810f0a14160844700da01fc195808f03da410477f90b901e21ffc0da80870eaa41c480a8749253a4bb43868283051e43c408c80591c5a024c9ad91bd096e46cc8c192c7823201cc1a68343063a0534285867303ee0fb401c504183da023c160806d06561d543a4874d253a4bb43a08789050e0a0c1bc828d051e3a9484a80f126c60ee43ff81b91fae0ea4820870d02324b1c0c781e30b364d6c86552c78232016c949872b028e059c18e92bf8d2e0d6a95bc10d103d48b68b290ad22760b1c1bc81ed244f0a1c3c3c75706c34c4411d435986b219ac1b04285a136447c884910f06f20b1c3c38f77052203ac97d82848f0f426c88f81bf22120b1c1bc910f00fe0cac04984471d9203c4963905100e60ee41d392270f0e3fac976805902320a1c14281e7002607ac146803926aa43540c792f3018203fc916831d222d4aae07c93a8a44f06d491346db83821b6a917c2c725e148b601193c0a3f7022c96a474f81161d3a8f7c08b27592c060458b00a3cf01b499a424180da09028d5c6852635385e07492e8904b014c90b46df85821b7a371c06f0dc520860db92be903f0b1c8d5481d81e64e5240ac4b125ad2036164938c901712d496d4809821a4d42403c1b7276120160db937e8fff06dc9b447fd81164e223fdc2c525b901ee034807a810301a4040407d80d201f20bbc08d02ed08ee036823a8147022c0514283811e0a0a0bcc08d02f105f6046817c888301bc220443f80de10fa04fc08b013d11be048846e887b01bc21e444580de1112221c06f088505ee046817a847f01b411f424380da090a0adc06b02b5055e035815682b301ac0ac415580d60552236c09108d9028604580a0814b022c0524287811e0a1a238c09108e10a1604782848ff3205440247f1902a1fe23e9c8150fa51eb640a87ac8eef20543bb473390421cca36ec80d0db91d1640687448e2b203438a47b3903a4dda36ac81d0da91e5e40e87b28f2b1e5c3ca47858f2e1e123b8c7970ee11ce63cb87388fdf1fc43f747dd8fe21f723eac7f10fa91f363f887cc8f631fc43d847378fe21cda1efc7ff07bd1fde3ff87fa8f5f1ffc3d747e78ffe1fda370c8250dc11e363c687e68f8b1e343e2479f8f1a1e7a3f1c7fd0fc51d063fe87408db3207c36c479d903e1e723a1c81f0e851976405865c9003202432e4799900e1972370c8010cb90f7e3cc83de80331b8400c46dd8dba006236cc6d900311b5636a80188fcb03bc03492fc8ebf0de40df82c7074d1d6e03481b501e200fc0c892fc8eab01b49cf472d822601ac95b46d7836a1b5a395c05f24591c9e04b922e8183024c06040bd812602f2301c6770c050c9633d8324864f19ec193424780ea091a145c09705151c6604b91fa82cb01cc0b2416b80e605aa0b6c07302d902ee04980ba8173024c05c40bf812602fa0b4c07302d1059e03981668c1319dc30446058cee1812303c6770c0d144e33c8512864719ec19143298cf60ca2190c67b06411abe33a86ae8e0f02548f74187812a061a0c2c0950309062e04a818a889701dc22540d787d2487a041c07523cd01fe041807f223e459485c81b5228a02343958eff010e405408c80f51c5a01cc0b28169039e46f406b828d051e43c49a7918281af07b4160806d05061d5440f870701ae12dc38c408781ea07b404682c1010d1c6629a91b2810f1c6497c407f8106021c03f8727215a3b9470b910f22763e2c04681bf05920de40f680e7050e1d6c3f2872d22be064c36b92f11ffa0a3414a934f21bd1c9e161872721363d94851808b052207b497a4727858602340df92ab0ebe3b647068f7f01e200f41dc81930e4e4b547fb828d053643648a0934f863a017c08c807302ca05a406f85350a5614dc0a681f70a2208c401c85e107e54bf69a7807a8ebf01b40df808d058601cc1bc81ed27160a1c0b281690eaa073c40f87070ebe4bf407880d701e24e8414882d0a7433ed425b85351f594bf616193bb1cc14aae04682c322123b249e28f76a2f301cc955407f810e020c03f90ad1dca443c89d808d037e0de403482c903da0a1c3aa875b103e1f94383872d01de035c36b8ffd023201cc0b28169039e45e425b853522e51b5e046810d032205da03fc08701061b5c85191091db202340df806d07721c9c03f8ff6a51f179401c407f823201641dc82c300e605940b480dd228201fc020804321b2452c18e928e8e4f03c40c8934f25f11c16132915680ff03c404985350a6245348aa84b701ae4a5c382828d103a02f4376807f08ae114c8a9849d22951bc6378880d0ec20b5236bc087010601cc393806d25fa3a949b18fd7023205940b481cf219606e4078808f05861b5c25b853521854d8e07882c327424be297ec1ed00da023c161807306f20a1c3aa881f0e0e) (q (ReplayFast.packedGroup 6 0x47ec96f911f20a2010401f90d51fd64ccc0d281a32267191435e505181de06d43f2807b076e1bb437992c10e4a1d040f0917320a2044c402872d02f21644195913303a20eb2980c29724594ba62c486bca5bf4b6c376807b000a001c40f52db86f20b1c3929313237e004c14351fb81de03f40c7819126663fac86a8059008202e403d828d0dda48b496082c7223e0b5c1d881cd20a24ae439651bf86f206fc0bb51bd871e0aea7fecffd222d45ee0e880e2810f07ac1418087042145de0f087410031457e0a48151023a0c8289dc3d708793ff6134807f80fe3ff48af512380c6107a887c167006a487a86fc32b0ea942b60f080a120bf4bdc39e4ffd80fe4b6c8a04f8ba2ca108a772d3ab002e10fa3ccc35706a219ca1efc3df0f310ea62ef863485031c5437e423da61e07820f3d18d093a467203fc07f03ce08f488790ad22763e2c04681b501d20ea4772803d05023ff49ab912320bd0ea67c5910f058a42b40c980e9053e098c86f429f852a47ea140c195021a00f407381ed011a0b14036807b0dda1bbc95a93130daa4a843aa92eb05060a1c34785db052a0dec26d423d83ce01fc140829f01ea428c0f682c11eca0a4411e429f87524cec7bf803d032603d414f807a8e0b0bbc1be443b83da01b403d86ed25824ad43d986d5100a4bac1ea851508764d3a1d4c0f50e0a3dfc76c819304c60ea402390d88ff7122c05043a98582098c86c829b07511c160f682c122ee1c143fd8e611d2601149ab8e7a8ff703d43fd93571e9e0a440c991fb04c641123fdc0f50ff545de0f682c122ee45ea7dbcfad0c1e3eda8bdc0f51cc20a440c9937f050545de0f680f504c646fa3fdd3490ff645dc0229300a2ef03d49748f388ff70a3c8fd804b1e711c160f680f505821c1473092df26011c1607a8193052246f2140d09b050244220f3c07f088e079c88790ad22763b9438287fb22ed45ae18487690f220eea3fdc0ff01de06d404680930ff645ac82f917380e60734071516b811a448e08991228ff703fc16281ed00da00ec021916b093a02f414682830ff61d5c976930d26a648349b6843122e5448e16281ed00da01ec37692c1256a1ecc36a815727964baa382c0ef036a45ec82f81cd26ae3ff401f9123076e1c128bdc113011a4dcc020804321be45ac9ba86ed26da1184132917aa6eb0b1403692c10f66055c257851526c645ca9b9c2c503da01b403d86ed25821ecc36a8157095e0f549e452d582ae488400c514b8c921af2382c0f3058a01ec9a886ec83cf111c03f92db2212428c76c806d0582023407893bf1fee4d5c82c81bd02261ffc19592d522a64e7c86c8705063a01649ab905901e20b0403693730dda1bbc37a92c10f661e743b281572782079c00b800726ea03fc05e823108fa12742f4914b08be10229e0c515256a01b49d5843b229a487c90683d52296010c36a537380b24db49b2845922964dcc8a6539f80da07a49b580410dda1bbc36c92c1256a0f540ab93ab0a2a10e490f914ca5ab4d5c82c90a3037a0164046809325aa4a449cf52d58f66208437690d900f64db4021846108ae452c8ab92d522994efe07890a3011a0b040368393021a00fc0da81910e121bb437786f30e4a1ecc95087410dae05e409a813703c20bbc1be84d90b261e0c3ee855ea73f4e7c257807722994e9e15986bca6ff1d5c9bf92cb06561cb296dd3a705264b6a9ddc3e1083d4ec601b8420a75b1ad432753a9a4524eaa9d3c28121354e863d992aca73f12c407181d122a94e560198230a5b703d496d538d831e053a9c5c4b1095e3c6c78881d1271301dc071538780b2485a2cbc5970b264d760ab935d02f14dfe0da87590e824dde0ef83b7075d4da6195834725ba3a4a38bc1370e2e00629b1c3e1243d4d5614680bca6a307b495a823b06560eb29a7d21f1f594cee078829325b54cde0bb933b050d4cd60fb8230a6374c3403e44db826a136c09b52fd893a40b297dc5ff04f14be633d867506ed136e99284db25eb1b843b352f3a342183c8ca52f18f664ef2974c29125ad46fe8df92d6a5bf07b415f828f04794b763aa871f0e594b6e0f692d7857e08f295fc5ff08451f563ea8800a47b044c0da86fd0dfe4b2c3a0815503be0cac1a6c3b707590a0607a807f069a3b241408f770522064c01e809f244f44ac37e42818502445a898d30d26d944ae986807aa24706d40c8803f0fc90a069138feb26ae414402c80f5257e0a3414790d5063a48f40c7828100f64db40219123225644c489ac0ff093a02f2895c46108ae44d489592d58a224b1e2ff874787c2108a140c113036a0afc376872502ee0a043a3523d80b205440a380b9018200cc07f923d04614afe07a82bf257e001c11e52bf857e03d403d92df0de948b60f5804105064e1c03d522781ea0afc01f807b0dea1d9414982d0a3f7011c0f591bd813e4cdc141434d81ea445c15f8263069a43528d9d2a700f50a1615f8284a2cb0f9c1f28672a08301ec953872c9c1b0afc1a6c28f050b07ac11ed2fb0505021e3a2875680ff01fc1428087215a44ec8b281ed058e0de41959226810f021c142807f047a45141a691408eb71fbc2e1434d9efe0ee48518193208243640758e0d05820cac8d98ed9007a1ffc3ad91fb20b23fdc146834d0686046402f831d029a142c0fb86730bbe08c28d9cf7f0772) (ReplayFast.packedGroup 6 0x1fc09a82691dfe4adc73d4135a53209a4764403b834a01fc01d817b065a45048518135041e3dfc01e807b0dde4bdc0c9809f0c760282107cff726ae416408981bd0782023403680fd04ba016486c81e900824dac82086ed0dde1bcc1958337065e4b0439286d50e861d040ab84e1041e05e41d681d122aa16440f0420f831e02e4146820f04220c2c2ec92f4826b00fc03d86ef2542428c086825d21b2064409a830707be1d2c82c43df807e01ec37987410dda1c94960810d072606f40ab817702f20df43c187dd23ca0782196c03b228200ec0d2817b00fe428c8a2840d1efe00f403d86ef25424bdc0df806d011a0b2437687b3256a4e3c82c825d04d643648ab81e9086e4eac195832d0666183c1ef914d1fee046429a8168881b451420690a2886f07a49b592a50475103607e8093059206fc9c7905900e60234036825d21b24dac37687b301c6073c8aa84b10c8e454a1fec6670d5d079e17c832082f700ec03f8ed902a709a48a0403b834a01fc0bd8153007642cc16283c104ba42549b581e70dda06cc9a841e7858a023c036936b0dda1ecc9a886db03a2432a01dc1b50076079a14cc4b10f65079e0f682c507fa0a0c0f382991f290e861f08535243d079e1e0874b04ba07b416283fd05061034047806d07421bb437987b326a21d040e8844d208a079c87f440d858a023c02082951e9e044c21d43a1a6d601ec01e8f6a80770b1401d86ed03da4c4c141828d0de61d0495a875506560e8420684372011103607e80590172063c9bb43a180761bb495a875506560a7e1e083ae83cf0784089859680774dac03d936d0076010c01f829f01fa439c99982af04c202f42c683a10346079c1e1864d07620ebc0e6832b233a4b74230908883cf079c72286bc83cf11840f343a1a062407423092fc853f0974135829f21e63f8488083e108c243f4288849d083d0a7e12e826b21ee1164880415382f6069403f815321720a7c20684bb07421bb225dce0b1ec910360bd815300fe069414f8f65058a07b41fe8283052a425412e90b2853f42e40dc829e87430b140f692b526261d541d08286853f42e485982c503da0a7c20686ed0de64ad498987410eaa4df4143440da6d6097484a429f81fa0b140f6818f26664254916936b051a1bbc05f80b90e861e7423e805900ba3f5c85e829f04d643321e2c3c50d790a7e02085f508be084c098840c82a705ec0d2807f02a603f425d8f9f03260b1414f90f104ba460a2edc03d08ba122c03e84dba696028225dc1b5058a07b41bc83fd050d11360c98f6a886b073c0b24153836a01fc0d2817b058a07b4047806d02a60ff414383791f3e00f403d86ed0dde1bcc3d992f70e82064c05081e10976191c8dd43df8e4a0f7a1fec2c5011e01b43ab92ed261a4c449a9807b26da4bac021803d08623e9c9068fac82a701fc0d2817b086a0ff48c183fd058a11340a982cb086e405402c80b9031e136c78482c503da4dac37692b526261d5497582870d1e0dec19d92570775136e3f2825d008243c221bc2c503da023c036810d007e064403d93370dda1bbc1bd92b50daa4a843aa92eb0bb61a3c98084da87fb0b140f6808f00da0de496f8287031e1d5c9769333261a4c449a9936b00f64db49758043086243cc90690f687bf04340ca86d502f2028409b85db086e13941fe83de886b0b140f6843520e20de496f8287031e1d5c986936b00f6411401e8eb6886b0b1484d92a90662460c08984351e1309748784435858a4aa419881ed011e01b4020936b0dda4b043d986d502ae0f5428a843526f13ade9998f4e889b0a34157922d21e105ee0d2807f02f6113416946db8962191c864444d889a037408083b107823bca226c44d0db63a4c3a58ef28db73bcc16286db1cc2064c14f825d1d6d1b6e1e082c5011e3c249b483ad03a23c6c8cf86da9e13024c0de82c503da023c036818f1ffa0644999828d1cf63adc141805925da02ec9a9938b1e321274784804f04d6021c2f98f1c889b442422651fba5824ab2884c2c504d2064c88451a18bbe1802884c29f04be439a3a5c1cd07820d1c1d6417b834a0b140f6808f00da01fc0bd810101fa04147528eff1cc206d478c837903261d2c99b828725b6078400292ed0df24d4c25d80a082f701fc0bd82d385a63a923acc06d100e164e390929d0ea90b4e13490b282f706940f6807f02f6064c1698eff053248ba169c2c5053e097c13490e682f7069416281ed011e01b416981b522123bfc730837926be024c3a582871d2607843ac92ed00e64aec9a9817b0b263c6c0e780e2a21301fc226c44d2211437e98890dea1ab460c0f6881f021a4022169c07f034a0b140f6808f00da06d486a8eff1cc20de404982870eae4bb4965935305a63a4c03980e3039e3c6c8cfc4b1223f191c78c50d5a1aa44261348f94a1ab06d40c782c503da023c03692c3051a0a0c976935321aa09a48c150d580e2024c07181ed058a063c961828d05061d5c988805101764ccc86a849d058a09a413690e7234246342fa804f010d435686a81cf04d2467c258919ca1ab1d5413493b4a13706fc0de90709ffb063c96180b900b23b260c88e7a834b426c8848ffd1d9206947bb819301ce00f403d86ef25ee0a6404f50518c9a1af27f5c0e71c1700f403d41a580fe03f40498ffd1d92426c8848e0b01de)))) (q (q (ReplayFast.packedGroup 6 0x271604c80950b0215d2463c8c707121b344e2867505a5271628a854e936f1634a06491b805e091a463c515119a3f3406f8095283616dc1da89b7216e461c1d1891b02e2231a4dbc9c5135616644db49c58b2216844e2541f82e242daa0ec62b0d5d506e28a86cd1f9a4fc4a0c86af283650347e586cd0d5e247ca06c099012600c400e86252819506e2bf8fcb0afe247aa0cc0df0132025433485bb0af1505e3668fcd01be4f9c35d83b50799505625f83ff231d4ffe2c293fe900320043e684fea827162c84a540b8b160e24a0553e58b1a129a45dc099012e22ea48fc63b12ed211e423941127ca1a14350880f23e218e44e7891f0d81504604c809707513f3e7e781931e61503e408876926593f2e7e588d69f9b3f349f78846a81b108c254540b8cf242527e5c099012e3f2aa04d31f06153f2e31b83a911c93d067e593eb06f23d02a03c38727e51f9e3f3876c9f9b3f3442a53fd8712024c04a93fca7bf026404b8639075224ea7e6c3711f9a0e241ef4fcd8132025c45d802d003a0dc40a3828d0132024c04b802f012a3f2c9ef8fcd032e212c1d482311106082c7ab53df86e200b400e81471f96037c04993dea80b064c79453df86f20ed49ef4fcd812602547938291052a3f3412e8fc6a8070e8c3bd491f923e0e8c4e74f41812602547a093eaa80320443b49324a7ff026404984cb094d3f2e7e581931f96024c04b81911e594ff62c381ac92ef026404b863912ed4fee26c8500a7e3026404a857d27e14fe628093f786164fd63b887ce87bf024c016801d012a0f7c0d353f38126025c15c53f189d615da7ddc093012e0aea7a0d3f106623eec0cb8f40a7db0e2c9f653f1812602547e481971eb14fbe1c393ee9f97024c04b80951eb6065c7e5491b936e0e8c48d48bb875218e445d53ef8126025c9f748cda7ca23324bbc3a912ed4fbe16b82b8a7db087c15d53eb812602547afd3df1ebd4fa634293e8a48b491441453e986761a84374881aa20319ec88053e58132025c31c93e4a7cf026404a93b6a7cb0ea448f53e3805a037c0b24f67832e06447b353e18ff220a297ac38725e93f4635d83d29ebf3f440cb8f5ea7bf06440c98f32a7bb4a9c0aa53db80ba02f2328c6510cae148a101c201040619ca9ecd25b071e02ea9ebc06d03d21b529eac11325914f4e2bf92b6a7a3024425a87b2a79f03f415280bca79b07240c253cb8d0e1b029e4c50d082e4adc23d53c785424f160fa828a8873044c0de806b26a64b8c98486d9262210e4121405580aa485a5e1c6391785208e411880ea783020c13a53bf890211fc79a4e0b9c1610f2997d32f0ac14ed601e848101414e8e2ad846ca73f017c0a6538b8d961af29c3d2bb0dfe02829bfc1bd022605da9bcd1b302ad4dde08581131e4d4dd636c86eea59301ac964537380c600e29b4c2bf03d60a3c141535f8a5a112a966c1b7259a05629abc2f9071a0c8a9a8c1c907594d3e2a2841ea67703f405e47938ed61e4a942c3a325094cde2c680b703614c5623f85c2a6031fbc41552fd8f9620a297ac2d707a54bce10f8320a5bf1b3435e52dd8b061af295cc6c90d5d4a2633f9288a56f13c42b94151823606120a5c151003e052a958c675251d4ab61f48448a53f02dc15e52998c52180a213c223245d107620e8023084d4a3e36486bca4b703fc05e525780ba126491bc3e3083d48be3128ff6a45b11dc25d51bb902249828cfc4d70f9213fa8abc4eb0a2545561cb8380a2a71054289514d8d2e150a8a2c69706b9450617283c8a23f0bb41cd833aa21319b4301860100c60f9420f5101870a1af287fc2f9064943f620a8606a1ef1e043b5932ca1e7163c2b950f18d9e1af2873c57f08ee15c286cc7eb0b85435691b86a0a19b178c01c45638b2a158a865c08d01223dac864c4d9217b496c3ed50a38cb60e0a84dc6d1253d425636886bca113050428950718bc6178401c50698972170a82fc501025a06c282cc4eb0ae1411633b86bca02b132c2e9500982860c9a0ccc13103313ff698287309fef177c3014fe185de0e0a7ebc2d707953e9e3c088130d413dfe26880e29ed713642b247a980da1ea4970929d1e374b8c00793aa9e131aec2514ed98afe15da764c05d01751c3697b87a2874f0b0c1dc870d07a20e9a75bc5870361398602184531c8b10fc705d3a300f91f962bd8585030e007c05d475980a202ea3a5c1c70242061236dc09f20be0782326c127030917661dc81b90fc9165e0e1833102a912ee278857b0b5a15c2226c0ed0092122c051443b830a06240948570881b179c94743078cf61af2169c58b0d79083e1f683eb0ce506963d5843c82f7023c16392b082a70e341904135811e0b1c1bc931480ff1614251403b807604d403f80ef1db101fe03f8153026b00ec077807f05a600ec0d2807f026a0c1c0bd820e87bf0534196c58b035905ee183817b1de60f049b483ae860f0c1c196826901d23e52183c3071cf63bcc1e0874b1d264ae43ac430781ca09a404991730186031c072825f21ce09b4834805103da044c96e90090656012c183875705060a3496180bd0b1a06ac1df83ae860f07b403693110dba4bac1ea920b25e504d601d8135060e083e107832d81d23982107c053041d0c1e09a803b00fe05ec07b911e841f039490b417b81ca4e1a09ac1a500fe04d486a81a503da) (q (ReplayFast.packedGroup 6 0x13062609465a85e1552a2bc6830d461af4408880f06361da43e888490616196c29144c1a8ae1304a2e54638afe239aa2ec461052612fca17888b10ce1a8c40b87f728ba21fc2ab915389d216248a9545da8ba2212a30c67f0d7d517634085d70c291306a2b845d08c20a4c25e84c1285e222c3518811101e1f248f8882f025a145403b807500e6019c28388690a2241dc89092cd24e62242966c33105924b32a2bd42f00ee0a4c0388557097e515c78b845b1e0e222c4338623082a21faa2bc071052601dc0398e91036e50bc2aa85150aae01d476384bd097e130425c945d1cf2042ca2b82c10c823b8aa2ec5110a1e5174433545f8da248faa2ec07100ee375c013801b095651740a3831b28b5517603b80711bae068ca2dc63d0d79515605b84aaa3bb07a4a0d4293897a12fc149942f23ba155428a80e10b72115422b8071285e113c78793811d0250dc8ee81b70ab2042c7e681571d521c6c2b687b5120a3c72a1fc0e106560ecca1f429385261b4422a942f10b2222c44886a3101e47c442889d1872e49ca477c08d11dd0a4e2278457097a1304a1780e100e20a4c7778f0d0aae16e40388dd500e63a3c03a8ec5285e0384275857d0a26155428a89d11d42203477d86bd13af0ef41d849d180e23754013801b0d7a0c6c0ce8146920b0f6c23648ef837a4f52473c0e1004e47da467c19f03090a4e015801b0526189c21148c981c223161de83b29063019c19882c910624b3244bc31b07120dda149c50d28aa115c33c861b097e50bc03880290d7a225c1c7838d051609ac132862705262314351880f23e2232414e82971da1232647386810d7e23ba462c8e9120a082c4e3429380e23abc03880751d560a4c40888270d46274430986bf13ad0a4e0388029071e0a2c756838d0ed20a4c4649325119d22f63b48308912f50bc30d85110a1a225ca2d88bf0d46203c8f888bd0d021afc462545b83b62162a07d40f0d45225e33c86bd01c2036c038802700360e1c1c480b9030a225ca2cc8a51c96064c73448a5832e06447274897912e229420a863911715156227845700e23bbc28884bd098250bc03a80711d82515403880731d1a39cc08585550a2a06dca2b428181420a0409b5457905e4b22a2ac2c10c823b7aa29d44d1de150be315942ea88b01dc0388ef108aa3be2a1dc07700e23a0422a8e789c8b005c0038e44a86f01dc03980711d321154748542fa87650dc43091dd288a50bc448543b90c21b24a1d54518afe4402a27c077289e115c22e901aa89f01dc0388e79089e39daa26c45708ba462aa25c6ed0f4210f21b6c69506da23328eec07700e251248ee84611e2950eea1b80710d5e5114a1d944988ae11547915447a6d61bb411c87b2a2d70bb48b54e6187ae3982a22c0e10d2616eaa21c027003605241c6814c8e3f090c38f815aa883036c92584d2a87f01cc0388e9706623c0aa1ec373029950de3159436a87701dc8cc54398eb61b0aa1bc0e110f22244a1b9439109a50f446686930b7650fc1c9943aa87f461c1d18850a87b213443c889110b20e6ca1dd2590eb71d6c415543981c201d403983590d2a23341d8543791221a9ca17543587364964a19c3bb28631e54416542f80ea01c41b9897106de212442c884d05da0e6c34586c3104e20b43b48795061250b41dd5337871e4cdaa16c207059609d2a15c331075a46a2389c1370e2601eaa14c38d23f9509e424932510a150962c086bca8472214430843310d91f5634687d524d1508637987a708ae10f4004807ca83f4a9c0ac541d85821ea2a0dc2c123cd1b8e37193aaa82f071c9cc531b89864c6c3e05415893250361f1847a82fb156c0be53f9837a044c0ad53df87e219ca9aec56d245548de1628242a16f066c0a84fcd837a044c0c8935c9f37106c02f86069e8306740a849c5945227cc0988a9a936f20f443481311091269e0398167005a038a4ccc6810d39265627489898d2e19ca4c1c6d32449194e329865527f125de2c385d292eb13c42b892ad0a8525c61ba88cc92cf1c9c1d4496588ee12a248dc6030c02018c91b48df8b2a157a46dc38f016e0ae246bc0ad094d235602e80c091a73b0488984532229233636686ae9133024c04b822b0575211e42393df11a5211e4668899108e4ff4420891b27fa152c4c1478b8132025c3c5484791324ff446688471f9a23b446193ff0132024c04b809512f602741d488d711aa26c246bc9cb12f6037c0498031003a4fc44c68425076a276c20283a31f3523560b88f5c9133211c44c88ed0132025c1d488c78c72272a457c29b1ef122667e680d9012600c400e86cd12ca226445788c70d26505c35789b709a6107c46a898912ce26ac4ba84d907fe13fc7c887c70fae157c240918e91ab3f3436688c7113222bc018801d0d261abc4db841f01b2134c1c4867511b62354a0a897711ad23564b888d491b725c446d48c78d9a231c44c83890cea237c4b8d1fd123d22ee0968500915f0e24196c093012a0cb244cc965118e3f3444c93f10a8e25c44574899932a22ec44c4995923623344c1d3e301be00b400e8149076a3d024b8c0df012a26542db941e92cb231c06c8099012600c400e80950b1e269c9f894170aea271446f8999115e260c2bf841f09a625c44b2809d07fe12fc7d449a79f9a1b34463941d0d2626544cc8595134d) (ReplayFast.packedGroup 6 0x1ab40db80f70636263c0a382c5112e4b8c1958360922f249c48b86bd0d5a24644c74927804e006c33d8926931f01c4013801b00520c6ca2181470a220e3c1458ed4922f01c46ee89171e1d24664c7826b1231263e25780f9087310e433d8996887307b4162808f00e601c4013801b029a051c33c85110d7a3a3c0ce88971d420cac21c49278cf2053248cc0711dc2373c48bc5111cfd214627185cb0b8a045418383370a4601d40388067004e006c0148ddb1d963bd479086ad10a2144478586bd0636051c0c7838f112e068c145832b1cc63b6c024826b0e9e3b9a428c0711bb6172c2e28e7e8a4701c4015801b08aa11447858f1f0a22107c2e59492866f0c1c271811500ee01c4015801b1e263c542e5833708b6271c7834337866e2144183807100ee3bc478b86ad11161a0c34e880f0fa2148c26f8872866f0c1c03880771de23c5c35684e31e2a172c2e281151bae0cdc4cf85451cfd0cde428830700e201dc2718f15022a01d476380731d22245c19b83310d3a204440787c923e249cc4368545131e4fec4d9491780e201dc77880e1004e006c48b8efd0b7a15140a6836706e20eca48bc07100ee3bc41c980e100ea01cc013801b0b7a1514297814d06260d8c48b892725122462428c071060e01dc77884e31e2a3c5c35685ad10a126e61d88efc90a3222c43688910d062126998880f23e21afa183c4e3022a522403b807500e60c1c22e845f08a6212433c85450a96160c428912d210203bc0db888b10da1a0c34e880f23e22244a4686c290a301dc2e485d12332222ca2b886c9093114c22e83f500ee21242e485cf0ba238fc73f484980ee01cc013801b28ee42040a68149063a063c07781b7137243e2109c02b0036108c2f480ef00ee01d4039802708ae1184833919b222a06dc95f90e5008207a49b586ef0de61d0c3a0821303c20c149c6430789c6522408a89bb0b96172403b802b00360c1c4e3944d231d0c1e08a84e3291226ec2e585c5060e19e42a2854b10da222c34186bd063621244288fe5a63e4cb2183c0270036510c183814c9f8703bc039907b21ea06dc4dc49c78a22271a4ddc07700e6009c00d80ef1376472c8cc90830a2206dc0a68149063a063c4dc90fa937703bc03a807308ae11644dd85cf0ba23f0c2a2854b0a2221b4417888b23aa41f48c89127086610bc341851b0d3a203c0f7861305823f6e135916e9f8739d471b8e7fa8861af273ac02b0036271ea49841e937703bc03980270036474484591df0a2206dc95f81492206063c4dcc23d26d5265e18d86bc91c33be42288eee91930e3c4704115822a138ea448878822b045403b80711cf22324813846108ba03cca27898700e201dc73c902b200e1ab403a8fe91116138c4348891266220443e4850689c720bc0338545082a21b443f86830d3a204440787f50fa2194429185f909c2138c02081e926ea4daa4c3c07700e239e4230902b28d2513a464c077022a40a42e488c88fe701dc7ea81a70fe63cda464d489022a232430d84b901b6134c31389b9137650bc4de86810d3a205c40787af0fa2118c1fa8403130e162428984d509d249a44cb48c980ee40a481585c9285e26f431089ba822b522406d807500e6045422b845308b2232481a90231fe23f1481b85c91072134c248849d20623cfc25989a3807a039c80048c9a91221e408a845308ae508c03a807300ce00ac00d8545119240cc7f78fc320424d3c95f84911fca03bc9b5882f097640bc02081e90dde239c1ed8fdb02261b62464c5450a2a01cc2d685c91f82407c95f8fe311ce3f64077811326d64a9c40247f3832620f208ac11500e239fca44851500e201d473680731cce371473988790b5a17142e485cb1cfa06dc07b943b095e20dc47386bd1cd20234089880d261239d419588c8822b01c473f946500e201d473680731cce39cc0db85c91cfa513ca1d84af08aa113c07b86ad022a10cc28d85210fe620dc309808b012202347258e7b1cd215b4a0a483780e201d473682c104d639c23f9c0711ce61ab403a8e6d03d207c40f78e6b0fe6203c2ff85f90d3a271a309c1b723cd07be0f881ef0dc1045603880751cda01cc7338067106e267c4d182c906624b8c98492e1002a045408b84450c261844a4ec69d0dc2203a4d1c77b13451e9e3d392e124424b8c0068156a91316fca44459380ea01dc0388ec700e63a44013801b00520c6c0a38377071e0674195828b1d463b5c2c993f8a937009c00d86d10d7a44041c48146a93311447855497911649dc4425495840e01d40388270a927009c00d814d029250a633d9428a9231a8c23487b18f622062a47c08d1c2d415e03b807300ce523c7a6905d0e9e415aa47c0ef0ffe4104855548d85924e3aa45c75b0d7d52261499485a90a50bc44594878c422212a42d42f110a222c91c8998a9071dec44850018c8e40041608067036e4af2a40c769061d51fe1328fe2a8fb09ac7ff547ba4721a8aa3cd47908be114c8cd5479a31611648c95477a32e51d6229918ea57f00ac00d92bea8e7068c05c545da296414413c44c181c23d02149d42f00ee01c414984c11de25134a2e9381200d51c628a854ca8bb0a4c038807709823bc4096942f28ba1552a37d13f05224572140c197050151b60c28f63832e06447b1546b8d461b9c91954698056006ca33c6270841))) (q (ReplayFast.packedGroup 6 0x268e135916c933b21b4417807500ce26148948e7f130f191c8b84985924e01dc03986ad0aae142c28785432936452c34b885186360dda281d01f0c7e408a26ec86d038a16fc2a48545111621a435188110f92140c26e84d902ae20c62d4878d0e45202e039907b098318fc83f42138426508a19bc32b0481084e109845708a6053c19b863f203d0cde08a858f0a2a084c22c845708a612dc0a7807700ea01cc19b918f20f64494356831d0aae142c2a18697078f03bc445883129050c7622b8453029e463c013801b0b7e15140a4814d031e0c747e14337924e036c26985cf0a8a510c8a5421388b2115c2298115096e053c06d807500e6019c81191d31c7241fc89484d3038a147c2e7882f10da39fc2a29171288641420a7c11501b601cc015801b0426053c20f8511066e0f1c22b84591f8a40d428f84d3269e21b21e3c0710056006c20f851101b601d40398e671cda50ec740851f1cfa183c269934f13390cde015801b28ce053e0a783c70a22009c00d814d063a00ac21181150b1e130430186ad27021b3c19b44c18a221fcc19b86ab0aa50f1e26080710426045403983c70a3e399c7e084590c7e3f121e3c4c1022a084c25b814f00ea01cc4058459130a18fc7e08fed038a0f1c79d8499205a09ac7ff809100ce39fa1e3c63f08fa2144a3e43c5878e0f12428c0e7007a01d47f6806710a251fa4c2c80b096e01d403990351fe23f14248849d20623cfc04889a291ff1ed4237480b80e211f425b807500e6019c73e8e671cda124473d83db0c7e3a04307880b0f461ed423685590ab6239c73444c18426115c0a7845500e204540398e670a3e11f425b84c100e23a0441b80731cce071403380f7098e1ef43f093d10f6616a473d808b0ab2505472544c18b820452109c14f022a01dc2608213204e170403b80711cf21184815899300e63efc0e284b101e6019c015801b130a23fc38787c5130e1084768c47d098d261e2ff88211fbd261603b80711cf21184815898700ee01cc7df80711cf2264c0e280f30b1e019c23e857f130a3cdc24c90250ae24f4427586ed257e4dac7ef498580ee01cc7df8993038a019c04592ab130939d60f4823a932701d403b8fe9058226161358ffa91ff01dc04580911e6e50548124213829e00ac00d8511083e0cdc36782128dcf1b9c35147f380ee01cc354c66d0cce150a260c14f022a13042e886a90a2239d2354c5cf00ee056c2e886bd0b7e038406d80730056009c00d8fbf038a132c9ec841f0a961fcc0c2807100ee39e407780751fd200a40c7838f07120e340f0828b06ee1cfc86f8ff4898304542c7814f01b6134c10984910d52126c2848571093a1302354c0db09a6084c24e80730936155c353854f12ea130647387f284274e043558336829f056c1fa811500ee01d4038802b0036053c1098993083e108c24886a9200e23fc260945c91ff01c403b91950b1e01d485885750ab626143138277040e089c28388ff1d731f3c3b8830e8d53084c4c9814f00e204543548e7300e200ac00d841f09223bcc23e815b1d723be495f864b292a3ac275cc3db00e201cc74681c500ea3b0425b80670c1e202c3d187b508da156c74e84c120a23b7c07a941c8d53084c015801b1326107c3548eb9066e1b242ab4eb98ba239d2354c459042600ac00d8993083e127423e811500ea01cc0338fbd1fce3cc480781c5007a039c95f8fdd10a21aa24c9c21300e2045403b80730a2239cc8038fbd08b212dc0e2851f201e01d47f380731f7a01c47398067105e39fc354c64b1ff1084e03b807104261444739900708ae402a109c071022a01d40398067042612dc3548ef520d6446422c81c50a3e469495f90e9008203bc03d86ed0f424b040ac8805001a0054a2384448d530454109801b029e01c42c7807700e6009c22b94451ce64afc4c985d30d6a1aa40a685531d5a0c824c9c9931ce9084e08a8077200e465c2e0821293271aa42ab421380e201dc1098ef0829f01dc359850d1326053c73a9006932701c428686b31cea39ca0a7c02b0036143420f857f11ce125c2c6849b0d7604542c7807700e6009c22b8459201641ac8ce90b5234a053c28f855b257e0c844c98ead8ce219ac2a14ea18dce13fa73fc0f105821ecc96486ed000a01ea731d34b26d5394671e845d1c61271e013801b07160e3c0a349bb83da479a4d9d48d225d267e078807700ea434c7ba80410536489c3fe4833858206dc0338331077208ec419929a9047208c99849978b0a107a48cc1851d45214616081e90536214248bc0db003651ca428cb01014610c437e931127551d361d68efc8a4701d403882c1057e3af21b0c07100520a3414583611ca20a3c72a44e38d0a4b44926436185220a6c7564307852a3b420adc02b003619e433b8422822b138c08a807700e200ac00d830702b617242e88f150c7e3c8c22889c71e190cde288949282b70c1c271811500ea01cc03880670056006c19b852306c23c7c77b8f231d9a3a5c22784af0d5a3c34288841f04ca154ca498eb90a2a1b4c0f4943f036e03dc1358ee9058208ec3a6931124424b8c006815a86c304542718307066e148c2e285cb10a2113c038802b0036245c1b089c71ddd245e03a80710056006c4e38ec486c312bc015801b122e000c00389c7124e01cc0388067004e006c7878e8f0d7a) (q (ReplayFast.packedGroup 6 0x1c403b8ef1029e16fc1b08f1301ee0c1c6eb86bc860f01c403b80731d2206dc08580751d8e0384033883303c21cfc96588070b2e0cac183483381c201dc0388027031e167e0c889188b27065c8564361829e18fc1b0888b0a96132c281c86900ee01c4015801b10ce107c1ff8f0686c301dc03894871e2d0cde02280e90501053e0a78114860f231477e42138cda144a0a7c51500e201dc2aa942f029e2614789414f8a2a1554a17858f0a9e04b406d84d30b1221e42c8887309d615c42488512822b036c03b807500e601c40338027003600a408a814f04260c1c1b084d308fa20cc19b85031e0e3a447638e79038a164c28a85550a9e1aac28786bd0636210c4e381471cbe063c0ce808b01d20124050828b1d461be476b81130e4a0b140bc859f1c2d164e32194930a1e1af4a4d85930a8e21b2281c07500e601c425b850310a23b147478f0f038a147c44b86471dc1225e30782c101ea1ea42228011002e506a428c503096e0cdc06d84d308fa01d40388067004e006c2288e811d9e191c3218eeb29260b0428786bd0636210c0a38e65033a022c0248e171d51140e06d84d30b1e1ab428185570aaa20de2c484e90a2520ce1b08213029e1d3e03b80711de218fc47043618426053c03b807106c23bc4777844f1de90d860a782130e9e0d8418381150b1e01dc03983370d5a155c2aa899d0a16150c34b863d2936214435e474f80ee01c41fb8f071e26116c78b43f788723c3c2278f20860f084c0a7807700e20c1c7788eef11c2113c31f8ef4863b4f3474e4307863a084c0a7811500ee01c40338029066e20dc1838f071cf20fdc78b86ad1066397c02488d90636271c7df826b031e225c771828b06561d3c76b48d98b1e2164785483380e201dc0398e910b1e038442188590ba63c4c36984b101ee09941358eb51dc607a441989b890b3174435e43f780ee01c422d8f130ba20fdc72f86bd1087271c48b43f780e201dc22d8f130ba201cc74880670052022c07480490d7a0c6ca2189c71f7e152c0c7819d112e0a2c751832b1dae044c16281ed04761d2497b86d907ee0282183c14f04260c1c41bc0270036173c2c1858702920d8226ec07300e23a3c2278e9488731154a4c4307829e084c19b8115063a0c1c878436180e2513c73e433780e2009c00d867b0cf205346e24307896e06ec039807100ce00a419b83071d1e399c74c831b1f7e1ab413289c7031e068c44b8e8504d60a2c726832b009e3a2c3a78e88866f01c430784511cee0c6c7df9443131e068c1c4854b011e0b1472e837701d20cda183c51f00e200a4183836104ca3a04732944304ba271c2a28eeb051623741488edc86c301c4159891704ca3a02183c51f0b1e1aec35a85d3096e06ec06d801b06c20c1c13593d9092a10e426e831b03463efa26ec1bb00e2019c41b8e711cf603d404892d8887301c4014828d122e39ac738828b051e39ba1b0c0711d023c3c75d86090636510c4e3854509ba23f4105899a860f1ab41b0826b00e200a47388ee11d5e395c4e384dd05160c1a1b0c6bb0d6a01c407a82c106c2210c73b8e5d1d66263c023843890870384038802709ba0e3c1c58fbf030a392c734808b27a9137646e87f30a8a181c46c840311c50c76109814f022a01dc03a807300e23b1c7608e871cda3b1428f844f08a23b2c76785cf0ba20c74a2189c704ca151448b826b11ba0d8475f431d80e201d46e586bc842704542c7807700ea084c26e845d08be0c7488a8fe9225a382489786ad0a0626742e886bd00ea01dc4e38265122e09ac42190d31eea0a6c886431d89ba010c22f8213022a038403b8e51063a16fc2e785d101de06ec42c90071c461af44c98fbf07163d0448b823d2162064c7c94fbf804e006c0a3499381de264a42cc0ef0ba2173c2df8077004e006c42c8e4120561af418d81471327063c11e485981de17442e780e100ee01cc42c8df11f7e264c35e8fc31be20f141de8ffb1f8a404a7e1c26b1ff61ffc9c7832b075a404a42cc6ad004e006c01489270d7a0c6c4e38147122e09ac0c7819d112e0a2c1959056863b394426e845f0426053c08a8077063a01dc42c863f2055216606d84d30b1e009c00d892710f2216435594930a16143c2a386bd10da0c6c2c8814710e606742b9485990f2249c03b8073133a155c2aa949b0a1621642a181db0d2e20f40a183769ca3137422f845d0426053c08a858f01c201dc0399197204e420472891db038a1ab41359175133a3f0c2ab85550a16150c34b949b076646d47e2c3310ffd3f0e16080f100e601dc84080e10ba61ffc369938f06560ecc8da423d847a01ea4cec0270036143c0a485870aad213614d80a289bb084c0a7811500ee21348e48461133a01dc8c591cd0d5a4724258901b00e641dc2c784dd0a2a154c2878f0b8d9e174a4cec077239226162e08878909b01dc0a782132316406c08a858f130a140c03b91cd00ea4484039907701c2521c44586a712e20dbca15884c930b01dc0a782132316406c013801b130a521c445854b287926160a7821300ee12e48c591cd08c61ab43d7888b102e1a8a405c2c11c2d140e35689850aa9084e22b814f00ee084ca3b831d8c7e51e2109c115029e114c22b84590426202c28f81c5096e163c436850309960c7480f4503905e01d40338503133a44948e98ee99cfe) (ReplayFast.packedGroup 6 0x454039882f0dda4b04377814f08ae00fc03a806720d6446440381b70216055c215842f11fa1b6248bc11500e6056c37792f7029e115c01f80db131e134c43c847d093a264c48b858f2909264e4218f48931f1bcc3a0811500e616fc2e885cf0b921af448b906d037607840cb81911e920b5481d4917905e245a4c2c1c51233147c0ab4917822a042c37692c10dde00fc0a7807500ce201440381b70856147c21786d9223623f611a87b291c7053c22984570c7e463a470c29b013d236646c845d08be476a46cd1c908c24732458c25d0c05216622f8e308503070ca46414f822a053c01f807700ea01cc07782811162216446c80d101a606dc0dc9067209e420482e845d08c20a4c3849077210a1bb437786f70d5a4ad495087c511c213ec09b8013021e08ec9f4888a91c300ac00d8ed1083d23660a7811501de00fc03b807500e62384896908122ea042c46c870891c3053c08a80ef007e0a4c11e48599162053c0778115007e01dc03988e10526238c42c906691c72384149814f08c222c408a80ef007e216447142938b7e0a4a471c07700e609ac84248e191620a040a7811500e601dc84081b7021603bc01f807b11b308f437686ef0b7e4b049508805026e145427d854e919f03bc03d48b1850204540708077004e063c0c888b1030a4312458c027031e038408a814f08ba11840c288b0918b143420f48b98afe129a458c191031e03bc03b80db00ea01cc033801b1ec64264858903f2176431c05d81b70932430c1358091095a42ac433c70905824a5242cc1b704791f5614988b4897b03841d64307836e03bc11e42d581c2009c467428181c201dc0398281036e06e4833906f13ae0a040db807300ee06ec84181b5207e37e40a781150b8e01cc03b8df901de00fc06d84d308fa0b54842845f20ee01ec24e86ef1e9a4bdc42142d5a8c6452a140c14f022a03bc01f80e101b601dc01384bd09a611f416a83070faa0a0419785890b1a15fc24d81871ec6229c42c845f080622e443386fd1086189c7d8486781de00fc895485981c201dc0398fa520ee42ec421810b247a1bf48d492cb0b2d21469a58708850304b403b80730cee1adc0ad8df91c6237840d8810b032e0a0420188b88fab036c2698077093a127c1978e3108be18fc720432f8c861af2183c0db09a6053c03b811500ea382488a83071eea127424f91212296117c897430780e601dc03a904f0216382406d84d308fa03bc01f819710860a0437e86ff09f64b2c3a0880503c214542a6942f0d56164435e94410b1a22c216ac0db097a134c23e814f022a01dc03a8307065e192c16a9115221a09944cf42d58c9603bc01f80e100ee01cc033807b0dda1bbc37a92c125ee1d944218f4d1f12201c9e182c105aa0cac1a68f9c865f0c1c06d84bd09a611f40a7811501de00fc03b832f08be0f747d8432f860e036c25e84d308fa053c08a80ef007e01dc03a832f1eea0f769138842865f0c1c06d84bd09a611f40a7811501de00fc03b807b0dde4bdc42183dd1f4a124419743dd80ea01c4014828b0e4e0a8c13a432f81de00fc03b807300ce01ec37686ef25824ad497b88431e9a3eb47be810b100a201c162886725d60cbc9e884e107ba1f52183c0db097a134c0a7811501de00fc03b807500e6019c00d8029093a1254183807b0dda1bbc9608725256a4a8442882b301720e340cf828b0462189ca3c860104ba175442c9077224242ec8b491c72292042c40282c126fe0dec9e892eb026e135c3ea4859807e01dc03a807300ce117c897908523ae454408588d890a3191c03a80710c7e09d225ec14f022a03bc01f859f09791f962e788588b3f44ac39f44bd8b7e053c08a80ef01c201dc01381e1031e51b40c8818f01c2036c013801b0176161424e8495060e12f40c380db003602ec24a85850b3e198c2e485708b3f036c00d80bb0b0a216225ec0771bfa2162183c0db031e006c05c819101de00fc070807700ea01cc033802705560acc0c290c32126428485d9099207e0f649b5810b10ce1bba0a7c07700e2045406d801b1bae3bc40a784bd0b3e3c4c2e7830701d2397c42c84cb27b10c1e2e785bf00e201dc6eb830710b1167e2df807100ee01cc74881b70216055c965873f0e461e346eb80e101b6009c07b81e1060e063c0cb81911cbe3a8c0c387e50ab21af42e58f15096216a225ec07100ee01cc7488115029e06dc085815725961cfc39087650e36214478980f7052607840c78197097a397a149c5c1052512f6038807700e63a440db810b02ae1c843b284bd118a3b5a25ec0f700e201dc0398e91036e042c0ab92cb0e7e01d476380e1004e023c16292c9097a167c0f0485180e201dc06d84d310a22384022804d1cbe127478348e188fa4bdc038807700e63a4408580751d8e019c4218e5f093a3c1c24a88c51e223b5c46cc3d910cd231606d801b01720a3403a807700e23b1c1528ee3058203d41684843832e210a428c47d25ee01c403b80731d22042c03a8ec7025a019c014818f266e214472f849d092a3c1c788804d07b2219c1458ed690cf023c0f686d890a30114421c0e9014120ce0228195026d1ca609b85038e2a1ca21b0c02b0036160c4cb414f80e201dc1b08f13029e16fc28a8ef1022a03dc18385030b061b3c419450380e201dc6eb85530a061b2c8fc4833822a))))) (q (q (q (ReplayFast.packedGroup 6 0x10ac341941b27561a743a4880f0db21f4408881bb0a49043e0a781ef00e608d422b8459211a1ab407781ef029e11640398457211a08d4445810f063309ac830410f905e07bc039814f08ae01d48298459211a045401f823500ce0b0438486ed04ca4ad482381e9086e4eac342842d0c221a7436a88110222043c401423780e61374229845720f507be11a814f03de114c22b8459046e0c648e98075224a045403388a713450c7633c86750aad0c6608a81ef029e11642298237046a04b406d807500ce0c7418c84d3106e155c3569129114e261a1fbc5890a250c7608a81ef029e1164229803f046e042c11a807500ce16fc2e481b701de0c7489388a711fa238a18ec5bf022a07bc0a7845908a6042c25b851f130a21b418e87230a9221a43c6888b118a16a21a6c6630cbe150a0f7c237046a053c08a81ef06320fdc2ab942f069a163c3f943f7825a038406d8071004e006c27485130b1616242be883d030e02ec452434d80e21ab42a38869110a180443f84030c3e3c3a18cc34d0aa907be11b8235029e01c40f7888b0d5a15241fb886d0b92147c78684511e4507be0a79423046e521c08a810b029e151443486a310221f240f7844f095e184c28a85bf00e221cc2d68f0d038a20c44c241ef846e521c35188170f5e20443b4880f022a1514434882f0216053c03a807100ce11a41eb804d09fa100c43f8677112219fc0f78ecb0fca172418c41efa3e207bc00c9221130a165c36143198fe60c643034237846a0fd421782370c361ab44459491046a08dc3568115036e042c01f80ef0b261aac2aa4593829e164c0778115007e08d411b86ad036e042c2a986ab8a2a4de2309c4d909fd0d3648b942e846f10bc1fa8115021604b40db86130b7e08dc2aa85571116525c28a881702ae1ebc91086f3069a454c43f862308d20f1e01f88ce869b184c11b949710321fbc40b87af111616fc2ab85090aaa145421783f5029e036c03b807500e6134c2e1858f096e150c34b88850c4211a41e39136846f184c2df811502b60fd411a814f00ee01cc015801b0d4e1aaca17858f0a3e21b42a387f30a86108c20f88690c06135427884ff11ce1f3c3b883190d7a126c250823706990c6610382350632509a309c14f10f2184c2a494228c27045443c81b707ea042c0a7888b0c26154c434851502ae1c8c3c6899f0dd61a8425b88070b51267e34088848dd7222c350880f23e21afc4484613829e164e2a294228a471bac35f442f829e00ac00d829310f210bc290d34f284510be08a8293105e03dc0db814f08aa115c11a807500e211f425e842f1cca3b3c24c8f1d0a463bac290804b04ba3aea291c2c113ad14860a783db00e2115c22a80751d9e045407b8293105e12bc08582351dd6097475d93d7277912f60228592885f08d4356847d022a0a4c07b81b7029e12bc085842f082a154c28a815713721c8a217c115046a1ab4445829310f220bc07b81b7029e115425784570216019c015801b08460c74219842b0a3e148428d869d101e206c3ca82650c26012c21784bd27ae267c39d82c90776079225ec07500e212f2217c361036e056c03a8071005247747298ecd085e172c35e85231c130aac145461380ea01c4755826b03de3abc16086129bfb1d2411d4df991fe1efa6e2c6f907b64f5a25ec26b1d7d10be0db810b00ea01c4033842f258a079419583b7077212f476149d781ee06dc257806725e126e63e284c6933f03dc0db84af085e4b140f28331077522c613588b0933b15b40c3499b836e03d49644997811a022c04780e100e2009c01489971c9e3954145838f0309265e046809101b601c400d82d527b21254752499386564d42217c73f0e764b2c3d9842f02ad263e33b898291c706dc08588e325961cfc0f081971f5609ac7c348fd81de22fc8d988e3930a3f6c8ea48bf82b6238a453c1b701de042c38482c10dda4c3496092b5100a10cc2178f1a846f053c08a810b046e14344538985100a50bca3848a781de00fc8d94237829e116422b8453046a0454070802723a61ab411b858d0afe16240c3854d217e14547e68191117e229c462c6a3100f13647504237846a053c229845708b2474c3568075224a06dc0778115007e042c033802b100e16042c5847b0a9a473c28a809109660f6c40292c90e361c8c36c87ab046e1112403c235029e114c22b845923a61ab403a9125036e045406d8067003602ec7d4808b032e22d445f86a310321fbc2e184b70a3e3ba23a7c1b701de00fc11e434d825a01c445281a710790c762a2886c846b2314038874f1dea51140a784af022a01cc746810b00ea3b040708067105e06dc07b8293063a4b2c2cb880702ae3bb4195842b046a1c2c3a0834d03c908d6417807100e63a3408580751d82019c16082351dbe1b7402582611d610c7603880731d1a06dc03a8ec100ce009c39f92e303c20b240c78191063a3bb23a7c8c50e9e04540388073118a3a3403a8ec11ba2053c03388e31cb223f423e84911de612cc1ed80450116042c0db884301d21bf437c92cb0dba1ecc11a815491fb036c015801b09a6107c2a2807100e62314746814f10da147c2e48ef691c7036c00d849d09a64f6436783610d79231607788e2894300ac00d84a11189238e08a803f00f601dc47188fd28f1238e47e88e2922f147c43648fd922e) (ReplayFast.packedGroup 6 0x4cb49379330937b0fc41f186009373494436049b7838e04840c349a38d42267e40887690f9221224cbd3290d4526563148890930f432447e49658b2a16646c44939826227e248bd481102123f626c88de91ef13d433948e989ea05848a648e782622792471d1f10dc52386943850691bb0b7415e48cf8cea4b7a464cfe1249e4c92462c39719c922fe16b82bc916b0e1c84a48ab8f9e1dc492648a78cfe3e9a452c13113e12286532843314d922661cb9306912f006c47b489184461822445c2230c0522161d1930690ff04c4439487980362282439ceb90a0d21b6313860290d30b6415e4867a63a21469a086c0909b189c3044849a4c61402421c67f0d0a2f6a41ec0f3263520e634592848ea7018c3a946db81d21b6a0bdc1bf02f504d60df813483e303d40f844bd81d212f2419c0f3284120be081882487bb12e41ee43bd81260ef240ac10d1065202e023884c8873116421c417d838205f2403c57f12c91ff633c89948ff703b43fd45db81da176a3f9c0f710291f5607a93c2846b12b411a415b8396056a3dcc1cb13391d6602288428e8b1634a2a47098da24bd2375c69328311ba609094168dc70e6c92c46ab81fe4f6232ec0e70ff918461c588988b2f016c118459387c6144a292c9390a4302340478fe08a3b14b49b145179c8a08fa26ec0f1085d1306338835e894303fc05f442f9c8a1b8a215c1d10b7110260f6923687bb115c46c43bd80e203ec07143ad83d20b2411d436181f61d6218cc05324290a4e275857282a3072c0a8423d8cfe212211bd36322b908d61ec847f08d907be094856f23ed013e027845b0bea10220adc56d0b71053e0909318822b161c1c790f0821f07cc12340c580ba02e2033c057242d00ae2eb861d2939006e08780c500e607bc11a814f022a01d411e803f08a6115c22c815b003611f40158067065e414c8468f5104d6210c428906080cf11f4039807500ce15fc47382370936124c826907f1e9640f483c826b011612cc405905a846f162423e807500e608dc829908d1ea2410c24b92bf0116210c08690871b8a411a015c01b0056128424f82368057114c0ad845900e600ac45f914b20fd00ae23e80ef08b2115c03980e100ea019c11b9053211a1264135908720c2024425983db05821c2437687970f6611b40dd85590b72422a00dc0ef08b2115c01f807301b601d4015801b09a608dc829908d084217a42ff826b208e41840f4936b0dde4bdc3a181f104224d547a8423d821e03140f7814f022a04b406d807300e200ac00d823d1c9a065c14984d3046e3a5420f87d50a1a06c2149c11503de01cc038823d1c9a065c022810f018a053c096847d10861be43cb82930faa3a5418c849b09263a3c74983d7096611ba18cc07100e6371c19742938b1a06c211ec07103de01cc03a8e87021e031411a814f047a08dc74a84af08aa50dc14986ad04d626f474582c106c211f418c4361a8d250da18cc83901ee019c97889c1037606e4411423d80e201cc6e380db09a622fc24f8e8f2296114474c410f83de053c0398071021e0fd4229845109ba18fc74c410f846a0314039807103de053c08a80db021e3a3c11e8e9509a622fc23e84911c9a3a4c02284b307b6210c17bc6f905ab1e5c237423d80e207bc03980751d0e08d40a78115095e50dc14980f704ca3a1402581e904d63a2c160823d1c9a0b542928e83071e064445a423d852604540cb829b11921f52087c073007e115c22c810f211a099482380ef26d61bb437792f706324ad4039807520a607a416093ab085a07c47a882d52086023408693d683e3065c470410f88b2043c03988bf01b6134c23e8459007e03bc31f83dd1ea9043e03984c0818b07bc11a814f022a043c0f88453018a1f940adc07302b637da062c4590b92038403a8073047a034406281b90376423c839905504ca0ef41d69049065610da11ec45908a6172403a807300ce03bc11e82f706c241f4826907f1e9612dc13582d520b640f41608709011a4a521b0c07300ea019c45f84911eaa3d0c7a98f4f04d612dc04888671e8d0bde06d80730056006c9ec85211e9508f6077803f0b7e065c11e41f1821e1724039807103de053c08a8dc71d2e06ec3f282f7132e07c472642f7896e01cc03880db003622fc9ec82d51d1e11f424a8e8307ae3a4c08681910ab611b43dc817883e301cc03881ef021e053c11a85c91d2e06ec25b85bf022a0114074819706c23a6403881ef00e601d4743814f0c1e12dc0f88e8523ba191c74541f180e207bc03980751d0e053c30784b7046a019c12e8e8b112e0b04a0d851d0a2e1c2c12082f703e219743a086e903c60ee419d436180e201cc03a8e8700ce09ac74582c126a64bdc47082651d09043e03981ef00e2043c74a8235029e08dc0ad8361286e1ab408a826b1d1603e403a8e87058212bc07080270d9e1af4217842b13060e3c1c58185136e0ddc7418545065606440da8241086622aa215c1ef021e053c11b815b06c201cc0388e9508aa08d4a1b86ad022a09ac74580751d0e099474281e90d9e1af4217804b01f20b0425780670056006c2928e4d053623a421588dd269e151423e8423109a17a437e87450421149621780db00e601c4033801b05aa02f47418499021a3a4c1ed81b5255d10be03980710052023c0458e891c123932215c2c10866)) (q (ReplayFast.packedGroup 6 0x471a9bac25106c54d56337866706b94a6e12282049cab0b9c172932f0b16189c2ef86010c06106c9ed820704324a548ba84eb269e225e44b89450036395494d892ea69f48e42888181034d4cbe3138e8ea6430ec41ae531fa5661bba98dc39714613a3e2ef891b1d1d424e0e883b098e3424c2bb81cb01c5244e44b896b003639dc4894b7196e218ec6385319836206b408d939ea5e301840a651dda3ba34ba975c0db09a54b7e27983f2a2a749cc2dc50018d2e4002117c22f22a544e61c681b1035a04e489c49b9872e26e499251438b5a4ada875d0eb1f320a548a152bf8c262e22957c41309da144a955c6550d854a8e1478704a5370e5c44c932502de1d9c2b991f10b1e1b1294ad22722e944e604a80389d1f45d474750d78d6a06c2457d139115e435a91cc09924712dae1cd839716d54a261cb837ea50f40844c4507d830241f24c4c4f113114a169dc8574a4f304b4732527381ba134a937c3930ef549b60e38166a4c7456c7c7829b21c549560318600a49f2f1c31d8d868ff701243fd5249838e04840b2523d839247da91cc3e300713a3e2ef91b3004200dc74752378216055a913c3f108f50fbe1f7847aa42b03742de51f58996496a8a9c38d22a5477e0b1835ea23f1a2c88f51dd99da0e5464c51758bbe18d40fa91b2a2db0be44c447898f120d62773cee722da114c8ba417f82fe15ca8ebc4d30c9d454e902917123ad431e8639152a3af04e419151d5872e30ea8e8c03f00f9473e1af81250ce5473606e83b0a39711542308ef0a393149c29781f691ef1a5c47b51c7830206aa8d9c28b0c694676301866f0bc2178c1939195827200e28b8c2fb05fa00e2810c2ff204144d602e9134a2df0d0c339516b89e2424a8aec5b11e15408618080389a5719fc8104ce98d7e1b143438ce9072e34aa291c67f0a4539fe0368e7ea2a732ac1d18c5ea2a30e5c3619341070145260a18328a25f1a5c27a83010ce544ae26f85a124d14436360910d0d7d44a62c390f0a24f163c11e510d9c120e5c62285951885440e6669325183943ee05b93e4a1eb19c41ad50e5872e21441c04c41872e0e6c62050df872e0df286cc39514b940a68148aaf0b422a92869cab7219b164455650cb8d3219ca864cc9f0746314a863c39b072e312a861cc81199a47a468b50bf82c6453285dc39706fa4d0436250b18eee20a2855c5871c89428608e811f0ce542662c684a8a12716042b84dc7a64a0e5c6e3508f85de0bb462250838bbe420c445508ba8024cc2844c7172562160423d5087a4a21afa841c38f0446190415a413583da04d27fac5951fe941fe05581aca0fb13e42b9507b8b62058c2a150798b0e260a1d9c0dd076541de25692f0907b11fc41e507384f20154139506d9f4e1a72830c3712135417e2c789769dd717b47754d3b880a34ea82ec8291c1134ee2018d3aa0b718e45db4b9f8c6e2e7a82bc6371815415631b8ba485d31b4417483d2a0a7103c289504f81ee49aa826c6d12641412610b822500711fe6176868b0ff1411e74b8c5ea0871e5c37c4eeb8d0a3baa81fc68b0d2236a269ac405080634d23f1c70b0fc616a281ec68909be168499786c2a07705bc0d550378c5625c2818c5d710052eb62ca8baca05f1b8c9288e96a05316542cc8aa2a04b100c309420f841e487a810d1f50d41406e0928168a027209c76f4e4f9c9e157a800c4f30ce53ff609f822f064d3fee35786930a9d3fd61ff84bf24aa184a7f8c7cb0c253b7e3448ede9fdf01740d74fe98b024ac27efc3f50c25352e3438d4a9fb718a44b847178b1a4ac2273c8170fee185a272c4e509ce1c5a7e1c3ff250e184a7dfd2390d413ec60108037083d3eae02b82749f53189c114860890c3006c4304fa78cfe1a143408c96984b4d1c2c88e4e983f307c61685911849307e2cc8595183d3e961e6825d079d3e2604a8093035d3e1e09b92a303c13dd633f94089eab50cc3604f538b4251827a8ce09073650ca7a6c59904793d2e10392fe9e93082c8b54e659cca0c3a7a3c05901713a1620a8e849cbb165472e4f4387364c9a059c5890166105c2554f41897e170a791c5a11b4d3c762f182190c053c6e02c84aa9e1b15f4275806300be144a372c6e50d3d3bde2c6927889ff100c27f4ef380c6108a775c2ed100649b2774d3f70a0d3b7e2cc86be9dbb10cc31086a1102e1fdc30a4ed185da1a3c3704ecd85ce193a75fc6090c0610648664ebb9a2218e45c34eb98c4e193a759c20b1cef39dc8f64eab8d923aaa758c2e701c53abe0ed8a269d571a543158ea586de1aba750c05b01813a761058e9785da0c22749c3ef27bd3a3e20f86069d1b016c05d4e8b85960ad2744c61d13313a1e09889a38ca6268a48bc1310ca6245a1f8c3f107c63a1631386009d07498c2824e7b85b6193a73bc2ed265139c644e8199126539be0cc8ffd0a4139b609890ca9cd74cb418582ed188d39a60ed8ab8917f0e1c45f4917922e1a82733c13b0071399693786a28b27026401c81470b2539762cc8da49cb3162420b90889caf0e1c4674e55803625ba4b5c01b12d5251600d89449ca705c47f04e5183920ec2727c7d921b1393601a8023029937de05b838f1bee1a8a722c6752715385e16d82bc9c131a2c1cd86c09bef163440887c920bd371e92787049b8b0e5c99892470e09275e9248f6a9383) (q (ReplayFast.packedGroup 6 0x19e42a954f188ae390245ec10b038a055a32cc7f5117a19642fc54ef81e603c470c423f83d208fa968c68525a23a5aa76c637152153ae1728d0ea9d308dc5a754e785824eaaa72d2f70eb1538e1328dd0a9c3126421254df893a3b229c7c0f3271d2b56595863b15a9537633b86790e8d434e516820b15852a5651189ed02622a52814d02921a62afaa6dc39523d20eec745c27d1d15536605582bc85a719e41c782d2a9af14b406b51cf8cf20d6c1af81cd239e1ff40b354d59db205460a88570a76300849d854d381e24daaa68c059018123de47b80389d4b1a5475254cf89e20fbaa66c06929990bc6178830aa99b01ac0378e9083c717040f14e2d87720b0c71642cf859e4daaa65c4eb227d4fde33c93f6a9931654a304f87821606dc7c351c780a2471a920c05b24b548ce91984d72481531e1d182f506f903ae14d80eb24510b463b082d0823f046c08f8572a98b162c28954c386ce079a03fc4cb00fd530635c86b7035552ee0cb94ba9eb3065c0c88f58a1eb19a487a50a98c1e10fa696c08f011a42a2654cd2d19520e8c62e54bf81ce01f2a5ed1e9072a49727b0c191032e3d827eacfd51e6d3f267e48f2a9fa7064c7e94fd583263f527e4c1931f9152ee0c88f5ca9730e8c7af4909939623b41058908a96f010403e54b5a74e44d2a59c033028d52c60188420a95f044c0ab50ab871242aaa56c389035952ae2b6940ca2830dac8a054a9807a0c1aa53c5ff16114dc6101828a859f4dc4167459f8b3e0792a52c2c90f65525e00f9496a9470bd41bf54a183960612a4fc1cf02d55276047808d1eb552662fe8b08a92f00d421054958202193aa49c037006a0c0c8b2533d836e4cf40aa5491a22a0cc48c0479f8f3e1c0a936c12124d95226029814ca90f05ac0b480dd290b007c90b443f8f5210fca41c011002e479aa3fc59928fb29940ed89eca8f329c455f81db13f10cf6035806d067951ce1c382d7056951c62238270a8d34b2c36e84e1246d4f865c48b85227f11dc76c50eb823205a25a6c1cd02d52d2e25684c49613018c11843fd86e6089c58483210d6a0ff43014b098cde180a57dc14326ad2b3e9f086c2919b18048d984911d1d1db61d583c88a330e14a344237961214645a48b19046e20443b48465040e089ca3e45198a322c62363c4790ae1146611b88110ed2418457486c7040e1462363c237102218e4567906115d20e1c172877f056a09f4384836b15f61b1c1d18b088d8f1c145844519a64a2c2211bc2370c3618ac9988b4c846f08dc2328b4905ca51cc28c8b1f0c3e2d2a28ccacf26622d341ba947104f64b0c87544658c4e3fda11bd473169608dc5a693310c422c7a11bc2e50da22d2c1038acf06ea18ac75588cd0c9e2bec333869309722cec28c8b49044e180457483f5226a48341768b1f061210cc3b682371f261ebc1488465227e01e404182788a331a1c2eb9479070a2c2457482ef07464c943b391f10ee61b843638519067551f69928ae8a8e70e1c16b9473169251e45a68e89169551e61ba86cd07a551c61ba9470a8e70b5c1c38223056a51cc5a6933128ef186c7fb547386ea18a4a38c36d010609caa36c36524cd51a61b281e6a8cf0e1c16f86d1079d5196031923889bb0b0426e52458d16491492c538380d24e0aa31c03f021a06440778179263e01f2a2ec10300e245eaa2bc4b307b610f2a2ac10d036a05e2a27c1030b92134aa23c0ff092a02ec011847aa88b15f414954438712510633c82d2a87f03c403e543d8d1249149934f7585de3dd2a1dc395284d50de34d8554a8270e24a0954338d361542a17c131249950ae08b810b0a01509e177837ea61f03bc0ef930f00f9508e0b7931ca843114c8e9541d8a3e446aa0dc66706bd50661728278a82f0bbc37053f78afa1af29efc2f5072a0ce29ecc66f06c54f5e35a864505794f560e883b483e301140f84833895e20ca84cc0b7213141861c290609ffb0e347fe43bd83a20ef2405c0eb1015450e2bd9142a0fb160483e52cd80da4b32962c06b25894f261f193c8874f06e41d347a780d61e9a9e1c1b7246d4e3e22e804300f9382e41984572442201400a80051c154bce030923102914bae1c790aaa2bb0e2c979496f89be05c42b0496b82624cb24a2c38b0d7924be030841e9227165492c48dd8156237200dc6770c4e006c1c6920f044e180c337912927020c9a44bc095012606b2070c38f016e088c70b401b912e189c07086cf09964bac32782cb2342006c20a8912803725144b5801b12de24bc33f83971ea9244e313889701c2154c36784cb0c9e0b9c9ff858d22ba038a070c897265e16343138f1d25d6155c20a909b0c121804103866d0cde199c289813b271a00e403980e107620d74489538d81260264254538b812a02642bb435d86ba092c1b148f7a04223da9bfc6690cd604aa9a7c4150c014cbe20c8fa8a5d71634913c67728bd225e313889723eb088c7fb51c781f602f284dc5e10826180272ac389213531c62c08c70912f189c8d0932f0a124cbc9bc91c71caa189c367864f23ea19dc2c5945f1e3a177c8d98603244e4d3c1038896a38f4cbc9bc8e550c4e3c748e386b50c9e177c8d986ab25d618049a79206a38f19dc997858b28be0f7c8e3537988363ea28e3c58b0c4e177c30086030826106c1038219252a13ac44b80390a22) (ReplayFast.packedGroup 6 0x46248c0851b0c16200a1e2c511059619d41e28eab04ba0b6c7fb93db034e51e438e943518d21c8e31c8b6e8e3b33bc31b8cf688131b24327850d0afe153c20e86931fee097435742818d92193c38e82810202019a140c6c90c9e4d7c140871d11b2272c22c84551d2207440e58f011d4e1024391854b0a1a144428485b50aee39f42ac86311f9a3b6c219837914b11c8e9af828111b2272c22a84590e461a9c77a47238d924d7c1408e9103a223644e5845908aa3c04327871d03963a9c204898d1d96183c19886750d5e1c8c64b87ab18ba0f142e2854e8f570e5c62447238d923a92204c5150a8e2634765860f05920cc49fc87210e464a743d5840904863b6c00b8631088a12cc78c4e918d92193c38e881f1367218475848d991b24d7c14089b308b2115474a49b391b24d7c14089b308ae3a6246cc71d103e21840e7853111b2038a4e5c8610d92193c9af82810e3a207c4d9845713963c14173917a93971b249af82811366115c32789cb06623b3c1288ef893974d7c14089b308ae3be443086c90c9e4d7c140871d103e26cc22b81b701ee12bc173825101c63b3c0e58ea9059202344068433048126ce43086c90c9e1c7440f8f2101de46944d980e322f6073c0e591c3211a433c4e5825d220a010482049cb8c9e0cc4128913682ef044c37e86f90dfe4b2c39287410e5a4df40bb49b38d923b3246cd2151d3e16ea38ed35f05021c7421c872923a6114c790472988ae113c787471d8d92193c9af828104d21c748d2844f23251c762288455231d0a0614088610d92193c38e8f1711b2207c3948eb09363152c496c5470b75207e00e8031282224b421147298502476c38e8f1701e61b2432781b3039e074484291b9233609444d9471d85021b24327826923350a06364864f0502040490b826900ae462c22d919685032184364864f00760a04789845b01ee3c1c4d892b10e52207c2df85490a9648542de898d22f606cc0e781cb1d8e3bf4a668e911d460b2404689cb1de2097438e8ff71dae107472fc631094d272e158941500ba02f4788847d20ed207e07b85b90b6a10ac0e781cb0a2a151c77e8e911d4626340898ec713960cc425693f91e221c6c318941525663b5c72f8193237d1ca6364864f0ab23a7c40f8ec70492263475a84fb0a8e14442dd8e790366073c0e5804b1d223a8c08981910e5205e274fc6c90c9e3a6e43085af1d61398e23b862d13b5207e364864f1e2621844d8881f1cb7072c758481f9d46274c23b862d0c623b5c0f689db0a8e14442dd8e7903a204340c8881f1df9276e48d841c93a715dc9db85090a9d26c607b850d0b8a125c4c68f111d8e12b44d889cb8b7216d421581cf0396145477e8e91101a3a8a140c6c90c9e19d446c846101de0a0435e850d0b8a263489689cb0b7210ac0d981cf236a523484049cb892e26c62bf841d1fee4f1c1d44497892e159ca06428188c2236435d8281136213ec2a385110a1216ec2da9027039e07440e5803f210246d42bb90c5021618c40c8914f026e4b6c38849b18d761b2432789b1083a11f44e990f913b6108c1f383e3094e00dc31a82ab1395276e077806100ba409c7d78e630eb1272e4e5842293a7018c1568423006e272e1f383e3236526c6364864f1fee09748cb42818d92193c23088d90a960a04896898d84923fdc752824712f7008401b84228503152423086c91d4a03bca4f93d521020a048da49599e3e11648ec493b82860e342c58f88923f47b492391e891db024c04b93ed111d222649d839712b1220e34d8556807700eca0888830c3a2222471c589082a4e32463c093012e46f2432c01d005e2192447c91f1f9521c633d9128804b4fc40128093006200b400e802f029205342c0913890cb0b6c118485d8132024c253478b81be026404a928487bf1acc35a8896807700ec0188448807700ec447861b06e61e2a01dc03b07be223a423c8c711d90f7e30d8847012600b400e809510ca0f7c0d386b5025a053475293f10a8e217444a8855109621dc4278871265a1684471876692b7186c22c88d8908f0db44234865803a00b40a38093012a2104487845910c9250ea028fc6927f1f94327492d81be4fc42a585470b6d248ea378f92921f3d8c7ea403ba82200ea3a6c5270a9d00ee01d86eb803a036490b460d9e5217d479a437b81320254334837b0dd515762dd837b8af615da01dc03b06f63aac4e9437b80761d34306860b121e3aac1bd93ef0c7223b21bdc9db127e037c04c8031003a025c04a83b112ba0e5c7698eff1d3e4f2c1bd88272a02200c336855d13624fc489f898d084a25ec2028efa921f3aac4e5403b8e9a243c30789d5124600bc12380df0132024c0448097012a00ec25983b5108e256c1cd8e5b1d3e3b4c0da80e9058a26ea487c02f048e037c04b80951d7a3a6c1da8ec3108e0de4496890f0736250aa80c099012e18d2a7fc19303c153f628a8166a9f7144421154f985b60ada95cc3871fad1d363a688830c3e21922bcc4f10af11e2e3c592b88e9b274c06f802d005e3aac12389231d8e3bc41ba81651d220cc43a654f1806e00d418142138b12105410990fca94300d427b8ed9294215c2179c38b043e0ad2097c2f3025e0c2a9a5cddd29e2391a32ed34b0cb953de11982709bff115c6ff54f5942e28e409889e0908f4fbc42354f38cea)))) (q (q (ReplayFast.packedGroup 6 0x124c55048658a8219ca40fd02122891fb650389dd026227ea0bfc58102fd1eb61f686348e9b1634251472b877252ec7fc471da77e407a32ac655205a121479d4655891611fc79c45ef81f238322afc0f51c19146e02e86770cf20f8ca70449b88fe2d2a15dc865057511a699c84c4880b0174a6e43c587c6108a18dd2c90f4e0c4600a843c86074c6c51942818cea1b24140831b0b8e0f1420286bd0a9e11a48e482071472274c3a685ef0a4e1abc25c858f09360ae4317867306221cac75283af0606049ca3c8b730ca9126e33a86c905020c6c2e383c50d5e0dcc14086750636171c234874d040e157c2f784b90b1e126ca3c865513d2076c4ee863913e5126e14086750636171c23484050a9e47242ef88cc892724e45174469850219d418d85c7078a274c38e8469020609d2234c2810cea0c6c2e386c90d7a134c2bf85b903960f144e9871d080a153c2938531085628e415e84930a36126c7fb874d0abe17bc29686af0972163c5c58079105e0dcc2349479103e1eb43f68a790772221253cc5f314d51fb67af8b510d0e187ca1c8b488f5b51e47fb8655110a0ee4876845121dd11a6a3c881f08d229e444283b91ebe27c2234c5c30fda1fa43d691f108d21afc20186870d16324a40fd479103e29ec2e187e923e21afc36286870d160ee462e4b8b850219d418d85c7078a274c38e8274947303fc24f84d293a7191c140474d850219d418d85c7080a153c1b686750b8e1b24323874d0b660ed41e7474d88560f3a2afc6c91d4a0a04202831b0cea171c25c858f1542157c54c45ef8cea171c7f4871722a5157e2e187e923e2157c62990c924b1157e3718a3886371014140858f0d92274c35785c91d5625c41b985ef06362a8454c8a9b14c6076c51c8a2113d640bc1c7820b140d0c6e2f786c913a60a042e486af06e63aac25c858f0636157a2f7c281080a3fdc2ef8f1d044623322afcac50abe2afc2e187eb0ed228bc49c8a47071e3a7450a455f8abe1fac2e18abe8abf1da43e485010a0e196c201830b18090c6e36489d30502172420286af0a9e149c1b989711d560c6c35d84b90b1e1d34904944f04d2111c13191a108fa201c254846b02b618c40d382b70bde2e2c4e28ab109b242f42af4b8b971613642af8e4f0fb61f743e5882b0c2638242018c66971718e450545ef8caa29ac2f793e104162fba2f7c4d90abe1f6c3e58613080617bc62787f917d11d3636489d30502172420286af0a9e25c475586bb0972163c430874d0596041412e82db130e3fdc2d9881f110a29e42e187eb0f9229ac31c8403257d29e65c586391a412216a1a89fd0c7229023a6c6c913a60a042e484050d5e153c1b989711d561d3418d858f0cea09d49ea91c9110927a651388a5061e194c843465594d2170c3f587e90ed247c435f86550d0e0c245fa4885840e1aec25c888502de29e41c793a716e627a462c8ca5297253a25b9cb7310561fbc5c98f5f0b8627c25c9c5c314ed29e635d8391034e52d48d08596910b221453c85c30fd247c45b9c6c51c121afc1cb8687189129e653b86c5104e1dfc52a931d284e2f5253bc39707363112442c9e918b22fc44428ca493d3170c3f491f10d8a1afc3438ca8930f16e43c580e28e9b274c38ec2810b9210143a6867525163aac123431b8d923a9414086c913a61abc417831b080a19d438e806125e2524c85085df08451c768d086c913a61abc202871d0636052c0d1819d071e0a042e4854f0a4e04b435d867513d2008400f805f0606261c33949e9a3421b244e986af080a1c7418d814b034606741c782810b92153c293812d0d7619d40a68033214208c44c3c9870c5a4ee24c3c4b90b1e49cc2d9824708fa12a413a846b0596207c4c389e9075e34846878bf11a4631645c58ca50806082c1d190ec93d327a46dd8c9119c22eec61983951e9127a6a1a8c8d0c722dca4c3c98713d22a84a1a8a3893d3170c3f587690f92140432d84d9061628924c3c5c30fd61da44c38e6b17e5261e31c93e1170e261c5c849d3850217241e249cb93e618dc4f449b1946e18ec4fe498d873647524b0cc81199a0e5468b48fd99a6321c1ca8d1a8e3b1aec38e44058502152c2a389b10b6a49cc0e594ca878b1a4c334921d0b7649cc0e5913e85030a04364864f078a468420285490a9617149588a8311fa2584752858f0d7e209c53f8a7514fa28d426b85d710060bd452549619a9218e431b8b951a660ac49094405878a468414084050b6a48ec46c48fd8d12352a46cca7d0c6e29ca305c6390c6e2e4a202c3c523420a042c7854711b210145418a7514f629fc53c868709b21afc41387c90fb214042b088df032211ac4f38f090e2d101653a860b12c223f469e84051abd23f647e8969880a29ca47ecd511a6e356c34386bf104e20ac3ec87ef262a23f24b0cd351aa923661e291a1050248ec46c89690c6e258246cc5b30d9226cc327481f9506297ca1a8a348a374f6433a867305fe46ca1e2c6c90c9e218440f8e5b103e0fd4140858f078a15242a58e9f14fe29d45418a7714f21a3428d471da2020e240a543c587ea0a042c783c50b6a151c305ca7f14ea2a0c53c86870a371afc204d2fd0c250f16364864f05024d7c2c7840913a611dc7318547136203740e883c50d5e19f434a8a7f150629dc53d8a4b146a0e8c17a943d2026) (q (ReplayFast.packedGroup 6 0x18c409ac1351e591d8e6ef87631e7a12dc25a8f371e72487c31688648ec700a46ef853d1e6e12bc79d876309663ce23b1c4d10c5a19cc29f85ba8a7b14f490f41fd91de048479381bf0f363cac036808d05ba00d43858ed31e7a07f425784ad1e6e3ce429e80d683fb0b74477802d004e00a43b18f3b25ce07f2769c4b71bf3112479b48ef804e00b401480e501c51e6e1a58033048d0b7601982dd0f36091a3d3ce9f020d1e6e16e8e9f1e5e0b0c78847618a2a4d8c79b42dd9e560b047978029005a0b24799802701c60b14796803305160b741d8460d80520d1c1da45cd83761732027c2c101ea06dc0368449255a4d7c1ea83e11e723cf479a93d1277e09bc3cd804f1e7d10fe3d3843c805300a4769424380461122014c029087e3cec3068f3708ba3eba014c43f1e7600a42568f3909623cf430694d71e6d00a67a48e4b087e3cec7b18f3303a23cf42e080f711de090c0148f2b0366037402a92171e52015c0f48f3523ce1d846fc4f63887e3cec07b88ef1e92392c3068f3701ba3d8c79285351d2b3a5490f4f6380523cac21f8f3b01ee090c0d982c92749090e21f8f3b01ee183479b80291e56024404680cd1e723c9c1f481c703923c9479982430a2a487a7a4c43f1e7603dc7a48f3d0fe74db437b87c50fe53b6e3e284c291df23bc769ced31c951d860148f2b058a1d826fcc43f1e763ce432a83d91bf2130a769c60d1e6e03747e54e958046485a477c60d1e6e06cc74a8449255a0f8479c8f35012223ba74ac0291e560b2411c8f331f8e3b4a731c08f01223b6c79648ef80864e0a306c43f1e76183479280f7038e3c9c04681b300523cac03681cd1e660b240e78f3d11de392c22b85cc91df00a4795806d087e3cec3068f2501ee12bc0e38f27011a06cc0e68f3305924b8c98892e101ba23bc90b832b00ae521c79a85151a6b113c89d460d887e3cec25780291e5606cc07b860d0a3e3cf40e881cb1e663c9c9bb82c90662023496248ef80523cac06e80551f11183621f8f3b01ee12bc69a8f3303923c9c47780291e560b04797843f1e7612bc07b8e0b0c1934d621f8f3b095e03dc7058e4b00523cac16482430c1e3a52306ce631c9510fe21f8e4b1ec63cfc69a8fcf241218343048a7c9f9f10fc72592091ec610fc7258f3f01ba3cd42288f371f97485c011920a9f130eb47944f63887e24666528e4a887f352c0778f6300523cac0d98f891e6e183c22c843f05923ccc48c8fc7a54e4db27c4d2ad1e723d2479e8f8926ca3ebe9068f349f1300a4795806d03661bb49e882c10c8e3cba7b1c0c91e923cf425b84b51e6e4ab479c4f4980523cac0d981cf03a23c94a468f329db718c479c4d21892249ca3b0c6311e5900a679882570ec23b6c9608d21036607340e48f2526ee055c0148246923306cc0e681c903a23c949bb89191e793b6e3768edb1dae3484078936b1e33043c7944d219a423ca476b871f1c96010419580f100f61bb496087611da707340e48ed31e493c466aa8f329e1f160c2894eff88963cda699cd331e793b6e38f8e4a9daf3a7c7974ed38e5a3c9a167cd211e520b3c14780831e591d8672580ef1e663a7c79787d50ec23484986936b1e513a7e1288f3083fb4d84797402983f63cb40f98f290a2a00dc0178029243e3cdc28f8f3d22f607440fe8ea7020d05b60e6816c8a2f11643078516904312b41ec846e8e3f095c7984243838601ac198871f25c64c24988801304851c7e006800f0e3d14e60dd8e9f1e7910de952807c83fb04047258041020a3cec07281b7086e3cac0fe84ad095e14e479c8f37048e035c1958515283e01ea0fec0e50202392c21b8f2b036e01040478ddf1da63cdc0fe8247065601ec41086ed058e4b047998159069e0d5428a820e9da7040472581051e76039406e84571c16147ca5b85151e7a1bdc3e293910b7507f607281011c9610dc79581fd03fe00dc6ef8b6b243d14e66ef84ad095e12c479c8f371e7a14e406b4437836e0b1421b948d06563b3e7988ecd853e3cca2e6c4b10b9915760e886310aba16f2761c60f1d7b190479f4eb580e204040714eb1831e0612754c1b905861eca753c5c90b753a8e8b293729d3f06cc0db81b51e4a3c9c298812102cd3a660e781669d2b329479f4d49896e352479e4e9181e601f2735cf2f1cc709a47984e5b81f21322727c60f27550d2e1a58f309ab7083c79b4d55868a3cc24ddc08f137535469a88f269a9718fc79f4d49896612bc79c8f3b0132517269ac2631e6134cea6b8f389a43092c7984d1b84b23cc2675c5311e7932a60da92491e4d32961378f30992743dca134c5d871e02ac0d84c5985ce193c081827a8f5b4ab43d6844898930c84933805f0291311e31b8c12988b2eec507863b15192fd631c905497e330e46d089a31b812eee31c8ba38c6e28123f6cba30fd90bce16d82f2974718e44e24b95a9763f3a462c8c51a4d2e2e29d8b8b0c722e425c9cca919d60e5464b4b91992a34a41ca8ce6971718e45bbcb6d18b60e8c6534b6d87360e5c62347ab99520e6c3d54b6b8a6614a4339453b8a762db45bb83a3172114ee5b58b75072a2e0a29cc5390a764a2a5b9c0f925ad2d4618190d914e12d2e087827a86070c0c5234b49a18e477253cd1ed192928e662c83a3194927a607781de93a7345458d813117ed221631b8ba28927) (ReplayFast.packedGroup 6 0xb24798860d1e65005e06480751e5e01dc79582c10192145406986ed0f424ad403881fd06624eac00b844083fb013c083800880e3034c3768f2f00ee3cac16080c90a2a013c72584571e760cc429880711e79034e79780771e56032428a8ceb058212dc0dd8073801203940278e4b00d20e9c1988f3b08ae01ca03bc12100520d2c0b240738f4a000c1674071896e1e8400480e5009e392c0348445002206ec3d9400980123cdc03880731e4a070c79981bd1e4e025403b81c522f63cf2064c1210052059a03ac5351e6d01c60048f3700ee00a4038939b1e5901c60388f3b0192002479b823f00ea3cac160804f1c9603d4034808f25c64c349c78fae80e3002479b807700e103260048f3700ee00a40648f3d096a4b3c79c40c980e63c940048f37009e14b406980c91e75034e0048f37095a035c79c407380123cdc09080292731002609080290012034c039400980123cec0278e4b047e03d403a8f2b05820cc41438d4a80e707f4a7e81fd00e60de4259823b1e710de60048f3b047e01d479582c101ea0e9c198c60f1a9508ee01492ce83fb3c940048f3b047e01d4795804f1c96352c3078459110e137436f81a581923cf2004c23f00ea3cac160804f1c9603d40148457095e0024796809701c601cc79281b7106a0692004c12100123ccc11d81b71e4a45cc04a8f27038207f211dc0751e56023c257804f1c96115c11f82c101ea069603487b30dda4db2004c0751e5607b404784af009e392c22b823f058203d403481210052002497187a52622145411d833102ce3c92004c4af009e392c22b823f00ea3cac16081210052070c792837904761d4495a86ed287e00240b3851503490de60e18f25065632a2038c0711a9501d603a80291a363cfc01d80e2847f08fc79742cf88ae3a4211fcebd026a08fc01d80290c1e4e2479b423f80e201cc03a8f251e5608fc49083311d9d08fe038804f1c9601dc79b845900ea3cac077832b047e3ca412e8f30847f08fc0208436850f1164217407180760a1a027ce6b009e3cec0818ca51e7e00ec03882878052038a027c287194a3cfc0908029009e3c94167837927323cda1bcc2c1095e11543078e5b0f824b849888ee4809f0b0407a8ca51e7e06dc0278f37095e1154854404f9e62098c0278f2885bb12b42588d32859f04842e081fda6b63cf20bec16702ca14ac29b916e8193392c06480d301aa07f403a817d1e563cbc79882cf1e660a7c19592a8859f032406980750483523479541fd848200a497381fc848300c404c8f39096637e20bec02900ea05f479541fd9c963cbc01481fd1e56090479982cf1efe0cac1dc80d30052377c2dd85b905ba145479381590e420f443af8f2d0c5e26241a08f30859f3ccc1dc8e4b0192035416742dd80520b742dd42419c9607f41208f2a85bb056c79c84b30a5a3cda120c0291aaa0ed20fec02902fb1ffc7e2832b076a3cca090c17d1e6e0de47938121096e12cc2578f3d1e723cec2e4815a8243398c47781fd02423c9416e8109036e4b220fec8ef02423c940db8e6302423c942388f2b04820cac0fe8f3302fa3cdc03582dd25c64c341d684711e560de479381211e4a01ac16e80331376479c79681e905164d4479493c7051a0edc94b8f2e875b183c219936d12323cfa120c1211e4a0b740848e63258907f60be8f3702423c942388f2b00d60b741988e6325c64c3498882410c1e10cc79f83ad03fa1504794424185ba11c41208f2a8a83099c725447191de048479282dd021200cc0db8e63258a0cac12343a78f52520c222437986f20e9c79581211e4a06f4046817d1e6e0b740848027005a00a447780e3020a3cec2578f31258a0cac1988ecc86f3048479283a71e560de41988f33065600a41da43799e5e0e9c795817d1e6e048479283791e6611c46a487ff1c9511c679783791e6603d40908f25037a02340be8f3705ba0424013802d00524c2428a851f1e7a45ec75385bb020e172c652864e86f303d41d38f2b02423c940de808d02fa3cdc03582dd004e00b4014854126a620341bc87b50a2a147c7968f3d01c618c479c83db08e2156490a454182fa3cdc0908f25004e00b401484af01c63cec0818fc51c950e9e0168029074e03949cb453d8b9216da1d3c08d02423c940de82dd00d605bc1d3870b244204240198247065605521d3c17d1e6e0484013802d006600a425b8f3d048e038c180812b09f213d490a437982423c94046806b06f20e9a143c71f1e5507f603e8007047505f601a8448826b3a7c7954125866208ea090c02d004e00a407180e5026a3ccc3cd8f2b00da0484793808d024a048c16e80351bbe14f479c817d0ec619cc31783b51e5a0cac0b081ed0eaa1d2498892ed0f6a4b8c143817303f905f6014813502fa3cca29ec62d02fa19ca0fec471243e0f6c79b417d86ae0ed209ac02d004e00a407188ef02423c9c3cd8f2b024a048c01a8763026a219479c4135806a05f429e8f3711de0484793808d05ba06fc3cd8f2b00da048c092802d004e00a407187630e1e1eec1ed806d0052377c238855903fa19cc317813483fb14fc2de417d91de0484793808d05ba06fc3cd8f2b00da00d40918125005a009c01480e30ec61c3c3dd81fd257604246ef8f3d1da63ce42ad817d06f23cb4317867308e20f6c79b8541243d3b4e793886580da))) (q (ReplayFast.packedGroup 6 0x48c0b64f33a8122f9a798c72d0aed3cbe093818a9e5b0e8c9934f2b8746496275fc1b51d7d3ca60da9462824b0b24092472988aa1ca2239c473294123761c488dc920b12cc482482188fe2082753c6611d4d11c636884709a6b12bc69a4f278b12414a0fcc1f929313c9601e94be9e330644a2a4f118afa416277fc08b293906360e3818c87fb18a41fe4ee581fe537a76ec38d233933a6a308ce898e313c46384ed78d063b72015c68100553b4e33d916c9d9f1a5c83d4ecd87c20fac2894d459a8a354c2cc8d4e906320c491b4b4b969609e20d2c56d03493b0e02f925e9d7f03a4a7f41bd837a52ba727c2c11c9d0f0e02e83e3093210821dfc3bf07861af275ed22b07d2487c8a184d2898319a42604eb1a8a6465a753c6670cde083a74fc5992871399e2c68577033e22e272cc4152136180433685e3298a39647334e918eee0ce273fc8110efe528a735c3890fcd398e1c792b09cbf12e4a454e4b8d120e5c9a194310d8537e6096903a9bbf035c2514d5b839206226aac3950322528a6a8c29f0d5a1c221bcc21906f10d2633c83489a971b3c2c290149a930e1c3688fd69a671074211805d2435346e68b8131163910ee21d857499f7038c0bfc5b302fd33ae31391f499531aec35983730d5e19ac1914ca58c4e222a390c5110e413266047931698ab0184a7d4bb584660b2c1394b51846648d24f4c0610a2248c40a649bb85de0c324c9c62906d925162c79444924f05c4a51492185ea200a48cc4f121cd1e7e02484070f3e0282477ca5329962932432c0d10cda44fa41ad245104e1da43bf932d1f9a4a22406d40124c11ffe1cb93268f53103431a479b8a6249b23b1c76303a21e6c84983890f52025498182e88fcf0b8c1e947a98ec6424c1c481b10ec6249ca4d47a7895e382a3d2c1b703c11e6ea5683b08ec716042c3842a8ec314c4a4f475f89d611dca6a85128197177c068884d100e016c15480ca8ea3187434092fe8e93209c3bf87d924f91cb60c2818b039615c2390c0611c9a108a38fc09b052222ba378c0210066052236fc033006e3ec475f84228c1b525490b454193ea2a740988a2a8a730e541d18cfa8a6f12d49d14517859e12bca2544dd835a01640d54471870e4fda0a8c151276d111608d81868887016405d436986d2499a220c6b305ca3ae221bc67b22e219ca217cc4118a90f468638c98878318ec31b8bb4876b35e431d8bb6875b16bc0bf43a7806e0a2a1c2c04901d2064c9c3817886f341c4302434b8d9e47e21a4c6cf25b90cc6312922f00c64682181c2211c2d0b7674b92511c110a7e36882df0c9d0a6620b83f6850f0e1428c805f28d909061c781aa847f1f9c2fc423b8cfe2ada0fec38b043e530a0fdc2b7057a1aec72f41c3806a008c0a3407180e23e347b6828f1f0506960e585b682b3072c8fb4135826249d428341218afe036e33d894481ab0e3480440d383a216ea068c4770c69032e05c80ff2475032607f80b880ef19bc333835a80eb0c0c5a8839b07462922039c389079d01c6038913d052a4382038c29b0522436a027c6b321ad00a607b8298802f0e14a36400d80ba48e2003c0071e563a7c0068f2e80134f3414591f70b023172003cf31000e0b2479982c11e5e0a7c00382c11e5e09ac79f80171e4a013c725800901ca00a4794936b0dda4ad496082c91e6603540688ddf06560d2419f81590a2e14546ad4029800e0b0412e8f2e801b001c1618f33057e3cb41608f2b1aaa020a003c007009e00a4004810700e23ce400692ad1e6d01c600b8f25009e12d40d24029800e00240828f3b001a0b7479b400d802e3c9402784af096e069479d4007802e3c940db800d000e3cac01480171e4a0024072804f1c9601a495e800500824b14794832b021d00a600481210052023c048808d1e5a3ce479381fb279a0a2c8fb856918b9001e00480e500e23cbc03983b70de20024072804f1c9601ec29c8003000d01ce00680171e4a01cc0db800780e23cbc00b8f25001203940278e4b00d21ecc97192bd1cfe1bb498880070a2a4db49d584331dfd01ce00b8f25001203940278e4b011a032c7938993255101c600680171e4a0024072804f1c9606dc9548f3106560f04038808d1aa101c600b8f25001206dc0828f3b01ca013c72580690f664af4376800500864db49648f3508ae1d82006c0171e4a0024072804f1c963ccc0e182411dae0024072804f1c96005c7928f3303860904006804f1c9601c40208f1880e3005c7928f330386013c72580690012039495e8f33009e392c0468f27000604840148eb10bb1003600b8f251e66070c00480e501b6013c7258121065601c47958073011e02440068f2d1e7207ec03a8f3528ca3ca40aa92a726d501d6039800d00060cac00b8f2503860024072804f1c9601d479781051e7611749ee807c80eb01cc0468f27001a0cac00b8f25009e392c090802907723ac499f40738656005c79281c3001203940278e4b00d21ecc971873b259601cc00b8f25038600240278e4b024200a479d81051e5e1cb41dc8f271d6227a2039c04f001212e43d34071802e3c9479981c300120394027948d1c95005e00b8135019201d403887a10012005c0828f3b019214540278e4b08ae12bc761844280e3005c09a86ed0012005c0828f3b0192145429a85311e6e3cf425781bb00e6) (q (ReplayFast.packedGroup 6 0x2d144e38b350b4a2c321bfcae715de2b8c56d8adf0cfe3004350858f10221f2430983ff1a962b82151c2d90b4615241c58545004e0e3c1518a19145a0e5c69542a386fe271c09882a3066a05c454b437f86fe2a7c7ba8a4e86ff268c55a8a5b27f60bbc0b887c7260a4a2216cc5450a920e2c16c8a2f154204c44d18aca85b30e3c1c589df071615241c78545004e27ac4f7837f05b22c321bfc5a506fe271a2d2d27527f50dfe49c89a282e70dfc1be817303d645da2d1c5450a92009c1c7838b070e168c4f28545143616947438a628b4b152469745a3870e0e2c1c7828d143629bc4f2867f14ce215c5318a4902e2136409885010f8e1f3c8f887d7260a1ce43b885650ac2168ca138199137616941d28487008e03a45804b2b93f2277c19a89e2938f2a7c4fb8131145923865ee931d1795229e1cb92ab2511028e07480a2906b0e54a514633872e0e5457f43d1a3e24f2a013c835004d04d62018134866b229c79c4027804e1aec1c792b70e961a5c4ba42c9985e2bac0ed8bf282a3132c3274027804e0e3c1c5838705920cd43198151072a0e5c57f89610262268c1e88c6d026a0fd4201899516ed05461c3838b071e238401382c90c660cd41d786bb1e761ad40a885bf228612ec2d685490ba605bc1bb814b284e418c8018781092606dc25e88131f1e49844e3849518ed05461c3838f28f218cc19a838707160e3c01382c909e2156428a86bb1656076c606942702de15cc2c7815113c130361c78335138e2782595c5590a2a28fc0a8858f256e05bca1d89c78f0a20b470446338716285c1c3838b071e009c16489c70c6628ba4e3c38b138e274e2a48a2c938f0e2c513838b071e0cd4477c1db13bd0cd61c3838b066a286a319c68b07461aec94186a10b1e204495b877f28450cd61c3838b071e009c16484f10d760cd41c38a33070e0e2c1c78027059220d447785491a5e431c31948ef8d7620d495b816f07160e3c0138387059251e4433c3a30d16219a41ac0270b5a155c3a9c62b050118ce1c38027071e0e2c4e98c5f05de1aec95b816f251a528a19ac33515ea3a1c62943358d0a1a847f28811101e346c3bf91f107464c7479b925885931aec79d8a4905922954185c1db13c50b261d7854906ee0b245e48c3f18960b6615189a2859328640a582ed05463ef4801833507363ccc67642a393c604c45274151872a0bd441a86e2804f151c35d838f02a20b2434b84f1070e009c23b85710aee3cc479d82a2804f0b240a884f10d760e3c79d82db0d2e4e2c1c38477227e439c79885b3004e049c16c825906c647348bd42d98d6a193c26780e285930e2c1c38377070e0ebc0a884fb11c213c428a838f0d760c2ca6a85710aee12ec79883f70b6614b43a5802705b218cc03a82c92306418c8ad91811dda127425980f51c164612319c447241222e2185c47702a10b261d780752006418c7c7810b066d0a8e2d98127264105462a388e109e20e3c1c583870d7615140a88513025a0b24a3c926110221da4151932d143d0a8e5818c9d03b632f20a8ccf70d760e3c0a8830b0a8e13c41e183e308423c3402b94f907160e1c35c82a304f60ddc13a8697068218cc339415189e2054479894970a250c2e67b84f1071e1aec185812d0a263cf435d84f1061604b42898387071633dc2a383c307c61d4c210805711de1a5c1bb82db04e2020c15b48ef8d760c2c1c3838f11c2151c2ac89c70b1e23ba4e3c4f1025a144c79d920d0a850c2e35d838f070e0e2c4708f3b0a8e151430d82c91afa2cac34b830b0a5a25d2185c61b0d760e1c1c5838f11c215142a382c90d4620643f788110ed235f45958f3b09e245342d98f350a2605440e189c71e7e3c34029805906160b6415b430b8b66163c470838b0d761ae41518633130e262408382eb09720c2c6064f3f89e20e3c35d815127161ae431692869e6b1aec1c78cf709e23cd479ed4971e613cd635d838707160e3c4708f3b0c3615142a382c91afa2cac278914d0b1e1564477c56d11dd30362e18c0c9afb34245f589c119392cae5958ae103b63032595cb2b197a076c5814b2b85de2704938868518f10b265958d0703b635f2163c2c9058e441a67bc38711c2224420a838f0a8e13c42ac86b919ee163c2d9852f0bbe19cc32688ef94c22a4c4778c01152133de35d838f1e763294333897499cb0b040f480eb02490b6616c898691c323848fa862711c122463138890986f0fd409a430da7ea0c32600c39725052fc60e4864c91c318dc1c7838b19ee3cd42a489c517e2306c61c8c3718020ffc33f88e097e318dc67b838b071e3cd44e2854919ca268c6658f7517e133965a98d9f19ca3cf46ae4f3599ee0e3c1c58f3f0c6e3cd44e28bf115863dd45144f3f8c6e33dc79f838b071e052c4e2847d083a1a4c278862b08fa0e3c35c86b505b6193c8eb927301fe19340038673090e123c316901c9e7f0e1c1c7838b0296271435d84f10ae60a043568eab075e2ddc8014f3d87fe04d279dc5310e964ada5c8cda11d0e2d525bbcb77172133de1c7838b070e1aec67b4f3782de43ca67bc54528f2151c2a2863715862ae467b858f256e05bc514863724c220443bf8f3714ae3ce61cb94269e6f18dc5354cf78c6e4a0c93088190fde3cdc7a0839719ed3cde31b8cb31e82337279acbe519962c2c7438ce482db) (ReplayFast.packedGroup 6 0x3f405f486190c22cc27d7c86127352656430899491ef218447b49e590c22792761c8611d8504d6430813499f7218467d4e5990c239623d4c8610f511b7e43086de886f218421b4f9b90c24b3a006c86100193a8e4308ea29f1b2184a32481f90c2207a7c4c86120e1261e430898698e321846384edd90c23b727bfc86124713df64309286845f21841174f7590c245c27b6c86120410ba643082e89ed32184824459390c2164a170c86105c13d964308f7e9ec721848bd4f5790c24eba7a4c8612409038e43080e28073218401c4f3f90c247aa79ec13114392e5e26b868d0bae20025a6c63b172d0d1e1a38b4c9e6f0eec13e82cb11b53cd60908bcc995b18dc65649218c72280a467c12d266d22ee1c4858d119d0da645d83688bd724842f586129e67106c7cd85129e47030446a80590a253506699923a9a77350469d8d5c8d8f21844ca86c700713c86339840d90c2103256fc861042e41242f28ade9e2f49244ba4e7f8afe11dc873857523fe13e40c2437990c20de2226c51f0899382e430813f232936f608c81669b1b114c8924d7d87ae101a6b4c6d31a9f0e241e94d4d8286531269cc57b21e1346e2be915699eb044c67a4cf7895e10f267ac55902f133ce338851299db0d242aa4cbf8b5a25d265ec1ab0d56069a651c38f253d31de0dd81e098b71b3c06d4c4b82860e34a628671064530dea48906e89cf175c2734c2f80c23fba383c4eb0e0d19463e9865098430f74790942123b5307e9b886348e5318dc65d43dd87ba1ca478b4b7f997e18ec5bf4b7996f218ec6564c0d85ea0bbc5ea49438b1a12aa21fc43f12852d060c98191000d2cee5a08b3b0b422d3a3f0d0c10322408a21fc19703223d5a18dcc1f0fc2309a147c28f1ed1004618d8011087d15ae04580911ec90fbe2b583ee9803037c1d84b31a3d6144a47bd00111ed102e3d1879d08152b7e339899589f213dc01c48a582264cf2442cf19263e0f1a386c1b5036e40e2226cd350e1a113216ccd391ad2100c6bf42a385b20a8c58747e19866168461047cf9e4636ea3e6c5950b2235323b7d4010d391ce633c92e88b5747b48f98e088b4b45647dc829122f9158604782bf25c51416047808b1ef90dc6482939d28ad0a2636785850996193c25380fd018908ee1b3935682e70dc472a41358ce213b4277904901a9031625380c5094504ce0998d810c762efa099c6391109028e14485e7253500ae2f38204804f0e3c015802713ee05cc0158027026a2af2043c6371af1009e11d80a303b6009c1c7854704762b7c146850513d6278c4fa89e709b21a3c2d281330ac21f1c3e78773260a3b443b893df23d2175c74b8239010d158626c861309fe0fd44ca89f28a0b3aac4f041d591de1ce2013c027071e27bc051813583b608ea051c02702e60e3c2a3823b15be0a340518b411b1a33546a78135180236ba051c54714aa028c59888a50b49028e54c81710a2a1364098896b03aa1d9c3b787d7260a1cdc3e68f6b0ac23ce40cc8505096a121402480a30b561f8437c423b804e0e1c1c78adf005608ec68f8b171946151c6868c0d1a3a04d46794c0d8476009c1c3838f0056347c2a38d0d19462c5c56f8c01986e265211dc23b00560e1c537423b98020e1c11d4c01870e0e3c56f8c010f9e1dc4473932d1491300647393fa97bb05c441a4b1f84fa0e0256ecbef15ba05c45ee4129831626dc09480350892150a43cc1cb03110c2e0ed8abc8477151c531402b90f22b7c18582ef005605cc58f81db0476270493886811b7908ee11d862100562b7c1858b1f03b64cb43b8881b02e649846de4b1f95be00ac185932d0ee2206c11d838f24ee27d211dc38f04762c7c5e5c1db13cd2cd662d863718a12c7e1c38a5e847705cc1c38cf515be0c2c177802b004e2cd458f817104752c7e0b9838f163d08ee11d9408966b2b7c015830b265a1d9c9828f3902e63562595c80b25a64b9257acc9d0c6e329a579ca4d0c6e295a571c98d19692b7e56f817307160e1c51381db14352b7e1c5838f13bd24e63c084031fe123be0c58129006a24e2015c38b071e05cc0158a27070e23bc50d49e5a04200e42f387fc937718dc5fd4997803a52c249cc1890396112485f43a988d609f41d4402b805621e60b98027070e29a45338a710dcf165429144e58c461b9c27f43358b2a3002015c38f066a21e418582ef127204b4013838b0d761ae44f789e113ce00ac4f984e513d615043109277132e204410387c91fbe2132272c697108213a44dd851280570e3c4f3883b107e188c35189971022012c2fb82090f92184c4fa84e500550cd60ed830b02e6009c1c78aaf13e205c419a8abe9377106c95790210bbe19ca185c17314aa0e3c1c3830b149124e61c7893913c60e1c49c8a4902e6076c52a4939870e0e3c0b9893913760e8ca3c49bb8d0a279435081911cfd24e617a86850a2a0a341ca91ed27d2204440793c30efe1dcc38d91e906724bb4141c2c503da0a0a15bc093056d215e9f588c28e7319bc336863382c204aa2d1c30f07f32f9c587813119990dfe03192c685b32bcc151c633163a0e8c57a4175952e04c451241738b7e009c1c7838b0a9215142d182d905460dfc39c867f0d42204440d89ef13d6278c41f883b13ce2cac3bf87c90f2a1694309813305de0e5c406934302ea0fe407a81728e73)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45ee02a9217028a0ca23f3c6d30fcd16ce2d991829d633ac48bd94751de931260f48c4929cd460e77c91a508ae466a8bec793064545eea26844f1ddd45de0308c55006a052289bd13706513e267c48f6d0ff945c679c8191265917ae3e485ea8577025c04982bb0571231e46382e129b2038a8b7c63719f9316e2bd8c5a94c709f4a6348e791ce298a8b2c3d70a2d3b7616d91648c23184476e50eb844e213281dc169293e43ac091903b064535365358639140104d609a8d4ca2db3abc4ef5165856a0af40419470a1fb105442643d3a1fa238c1e98212a1530e2c1a44e6993e639a4535507f870e41fa36fc02f0dbd078e07b81e28f4f03bc3d34f278996484a239c57f08e535fe2f08d7e8ad702342b5416d86a205b2276c4ed1e4d045e08b946898930b040754009839200220dfc2f9189105de0df817699f713c467d451788ae145a2ecc0410bb11c7e165871e8dbf008436f475f8afe1d7a754c0f51d5100a60dd802883c706ec0f14e5991c63962117c22f215145668c9919b089e469289bc06122bd21a60578868862719c41899136884b01842124a858806100454251578ef651e28a7c67109de13b47b48324a2932e2c8c45143871a452289ed247070544e61128061065144de79382fb0f260a647ba42af855e4cea72ec36127811bee16086fa889b46148c0906322fe3e3c22691868f9f39743e751258c6e31e27e4c55b11092e4e1c780b106051eae3d58b929eb33d647e44add85c6325430e8c9691c32b74470510585ca2d2a705d0a9044a085c70550a9871a054c194813f1ee9382e1c68e0b1eea0c8a7fec6390a753b7676e86030cde3ff280ad0a905693ba60988ee885b30ffc16c41738d3605ca789c17107053c1e90a85d292b7104c17d87928873256c21c8f0708b63c4a2d9d1cb1dea11648cb457789d215f42b88577202a16cc326510198f218ec5ba50f98cfe1b02879d07d0c091dce3b38773246943be60e8e77190143b64ca81831db105463678150a1c31a6c3118172a1b70b8c0b950d982323a6285ec6770bfa42f2867d0a10291431605784a6868b09ec1a28274a103161c369923ea0e3089ca6146058452086401c45e3a73e4bc430243d38bc2178c3c942e3a10233ac838869b2102006c17190cf218a160c1e98677072243c286bc39106912fee5af863b17f541c6840861b23ea186c84082e30d36006c8678e8e87a71b3c1b582e522820eac83883d2a19f186c367867702a216141728ff721e2089c1c850c78cee177c89750c199fa18ec5c34d678c364682171d0810d36006c6b382e3218251e2862c61b1e3a00ec1b382f9044e483c30183250bc21e4c49750c18d36420430d8f1d0076155c84d937900721a6c2ab909b0aaa1124474858f0a452ca64fa81db15750b8e01d861b0da20dac172870908ca193c8eb927302060b8c17482790bbe46844b38e8f069e0d5480a940c95a72b4c31d8b28a17b142433950a99d1a0ae2846c3931a55421e01c8f891aff10443004d678d36420430d8557082a468269bc4cf01c53416930881b0f2a20443bf8397101a4a8c9a14b4d969a34da5decd7f17792f065e0863b1b052b46593863b15a12eae5d5863b1acd2e365c6863b1a09421631b8b28a1034204310907b14f9420683d8ac09aff18ec6bf507b8c3a188c53f50778af61af2838c2e50076186c837cf65275941662748542a0ab18846df47cf8f9e36ba26ec4dd017a52b20bfc4f102fd414e275857d1e62046c2bb50499e7e19ca820c4f10b6642fa81dc6bb1e1515e68b5874b0af140e606e85b8a04303742dd50158cf213ac3395013a33e209a804c05905791e4e0a287929f5716ec0e585769e97382c0d84f358cfe16547df4d5389a2193a6a1c0631f5534f634d8552995b0bbc103932898d318e45044c658236062a631c5a113a11e4e09e803885c70dac17183c88a034c943c9934289af0eac071430d89ae04c418685008e8b166429143c58996328c87d874500c60f125cdc11b02912c961768f4a8e930e8c489859502e21d224c1c17315011c8e1c9946682e705cc3918a4b074634aa0b9c723201205cc65a8d5f130619e436886370c7234f45cd85892449260e5928d5f0d0a1b446a186a1102218dc3b487c91a7a50bc60294511aa617ae26c85ea8e4740240b98c6d18d2318c4c1872318d9260e0b9900918da31a463185830cf231a431c898316dd318e57b8c3b0da2318c656926118ca204431b86390ed231845b7896b1e6932b657b8c6318761b4493088110c6e18e43b48c6116de25ac2c280db179905ce804940b02e51c8e6348c6508e21c8a632cc6724c2203c8f894c918c905ce2ab9009146a2a0c6568a7d1072163c6a5817324c220443bf83a3137620347598705040e280c659c27d28e532b66598cad0726351e1728072927735142ca85a11a8d04d649d8134a01328d454185ab14bd32b6941858f1a9632b2800c0b70b1a06b27f8c58f1a953fbe1d191f1260a49642c794a302de51127f2c583130501ce36980729937161406d498d88460f8c90d4539931a14e46274ae380820c1a29cc98d0a72326a4c6cae3072a26346364fdf82560a6401c4f919fbe120423f8f909fbf46342458f949faf48f40394fd584ee09cc7e7c101242d3f3692481aa9f8f050c11d420fa9e2083a7dcc1c903553cf679e89e69663) (ReplayFast.packedGroup 6 0xe340418d45063e213483083af0716260c0ff882f08922e2c8c2917f089e46020ffd061004a0c7c426838d01061bc46a283af07162e2c18f884d13062774224863f1fa5020e012831f0d6a19ec0a280830a96151434c81ff18b23f5490b89dd0a164a2a0ffc0830a8a00942a58145027a0c5433d81ff242e0364285832283ff020c012854b20c20c7c4268983062a0ebc1c5867b171607fa041c025071a051435a831f0642316409e90611faa485c04180b904f61ea432392ad08722f2a0ffc6411d4209c40ff8246864300943159061063e0e340a2813d062a0ebc1c5867b086a2d2430b92c3105e09b490b80d901ba10348bc85550a162dac339852f0641185e830862b004a10d45a4831f109a260c0a2813d062a0ebc1c6867b017210347504435a0c2009418f884d0c360e2c1c686bb0c2e10d45c588771cd1185e83080250c560c7c4268983028a04f418a83af071a19ec05c840d0c2e3a8631f8fd316d6112a30bd061004a186c18f884d20da205c3fb8fa70f562ddc2eb861b0c8253dc30b4e91844e089420e842307c60a22306c05724121832679ccf30a26085c11283fc9c8b1ee43964e0ba4921d84a224d9f9e0e485a679ccf3064936767af88ec9b0336041d1839b1939360661e839718a135ae23b90e721da16ea438c3fd0a2510d6961882f09550cb692484352791009601288710659358e31b8ac29abf117c23091ac9a472b8c77648ed9dda418ca548f8e894728dc31b8a4087db18e450a432d804a0cb469183ed0b1a225c70583e12852190c25143ed804a0fb44768e0a87db00941968d23006e0fb476e91b29a4702641f48e0a9943382c625c5e518830e9c8ca432d804a357c19692650cd6199c8ae8153042e46ca354cce11a460e54648432d804a0cb47058c41043e450c2ab432d81b2037c19693e3112e15442c085b90d5206a2620c023006a00dc0128557189623f61f3917a885f10bc47e46c18d161b047488828885f10bc1d18c411941357e01280991c160f8c625895a987f35846b1861d1abd25664ac846128923c5242ac8551b812eae31086231b392d365d586370c722e72305ceb10c162d325e3cf052386115c8dc48959e0646dc22b91c090fb21f444a8d9e970717948d94a738cf641da4b0c96121920e5c1cd8c3e93bb091c13b48d9961e330c04e8b82912b0ffc2018d8090fb10042018d6a90ef1dec5fa48558c722f1a18bc317061729bc18589f6909f18e44ee4841972a0a8a299cac30a5318e4509444d904651e21fec66d2a023cfa1f9d14722ce0a447d14329875e4522191c40d21950c5e94194788353540407140b9a7e22102012c02501724634080808502060c5c539826703510c86931844c817302e400e802d20c20ebc8908317029102e676e8321064619ac93280b885fb161472240b986420c8c17e8329042e089401c8227062e0094830867b0aa6260c1f980b9069610721f9c3230cd619c419483af00ea0ff479783f31d423d7c4e543fd8b5a12ec1f485428173492429a816501ba02e43f28f6086430c5c29483fd22ee14a401286cb0cf647e429480250d9615241fe83170cf649943358321044a052401a921f11b23ac42e786bc8a530c5c294822722be44dc7d44529862e45dc18b89830aa6009433d90f10b9e3ac429484490a664ab41f68c1e862f00942c1867b21e100968308317180244840128841909e21f444a885510821d2443b51218126025403a8f5f10812f2e52f8bcb14f50c5e18b8edd843e3b72654c10105790c5e18b895b8a9e155c349926487e73dd41d391bc862f256c1128227042e418489083f3062e46341338103076600d42f291b322f6260c1f48ca92312460422a918499531eac5bb861f22b10c5e1f983170aa90fce958862b0a1e32a218bc54712b6085c11291210bca00d479f822720c244e44c1818b236644b423a83e901820c5c1918f610cd649cc8e94317842e089c2a38983044a3cfc33d831707e60b9c083863f169545ee7bf91b287e717945b5851107e63ac423a84d2a27300d42be84791e613d861d78f6105463f4a594cb2914d9256e190866b12b649942ab495b86420ca489c895b109944e6190832905f61e4c82981450cde19ac338867b183e11d48bd824722723f528bdc67b064219c4337866b183e48ac194811d0a8e260c8e980dd22f5474e0b285b920b145ee19082fb0cf619c4337866b183e44b48bd84d31d61472e31c8ac2a37f53b4561505388f2414a8dec66f232a3dd28cfd3451b6d4676a8088f693ab266499889d4a32b11d431a49dd93fa27744ff8a0d14161d2450a518d80aa485c0298328a2fb36541ff8d7aa2d310042018d64864f4e042ab8313064d407628892f29fa73f4c8be845308ba46d27e9d1ad1df6115c8d44f61921e51642298f611fa6001a38ec45d08ae45a232ac6550e3a40728c1c035084545f677e844f1e0144e63158554a25b44e404c83e3224136ae6da85a11b553b167628ec097632ec45e351219eea45f2771d029234d3b2e2c484a89d8f035c7584ec5a22a115c88c4d8d80c2433a6acc061084524ee6c6893a9a8b00d4011814894e7457c1944a03940618ec539493b9d8a3b2a3e6c93b1a8a1f346ac4ec59d8a113c7634d8d9b1a117422b91209b1b36348964ee1807e00f40034c219dc2113c77141e581de079221cc4391841)) (q (ReplayFast.packedGroup 6 0x35433d8d3d233a19b40df93ad00fe256c76784d1111e038a0dfc67b0192089405c82f9042e34f48ce824f0492035434d807f04a606fc206912901b20f7c8eb42538cf623a42ab85cb127d054e210949711f9032605c82f901aa19ec87f94c302a61aec12982710d2e0c640a2813d01922794049809901b2129c90b853286330be40a994c321fe19ec1f386f10d2e1aec18c80990c5a23dc6c68f1a84e3094c05c94c30d760be406a815321fe418469e8145027a0e2c2d6840d040b09141028fd50c62190431f82712586129a18cc6bb094e3c2402c8f8a84a702e406a90ff05f2094c18c8145027a1ff4447840c863302e412982f901aa054c87f90610de21aa41f3866d1a8a1bc41458789228a0c642248d45084a182a3c4c3b121261eb485f46a99da6533c8d942538172035487f825307cf20bc29942538172035487f8d3d027a0514830838b081a0be40a994c30d761ad41718253048a473c33483e709461e241ac81cf0e965112129c0b901aa43fc69e813d028a41841c5840d29861ad435d82f902a60b8c01c91b320a60f8c1f4825307cf1aa46cf884f047a1f3c31c83e684a7182c12d8252909f2fd45e046a984e2190413b425384a6193a2d6c40d188200e2299c63f0c8e09ea251ce51212615ca226c03908f21ea21c5c0df180254040b3935486e7075489740c9881e3a4c76580c91e110c4e2068673239e091479f4083810646ca17dc38d0b1a225c65042f3906a0c4c8f440d586ce02e6285906100ea02e401283730cf60354179838b069646fa179c02506e614cc06ac0d501721b3c17d82f3193609f4251891f15e50bee17d8968864f18e456242fb817231147f89282843f18e452b40d5817200941b9906101aa349c62f8cab05ea087c1798c5b215209f468f8d15130624e41be421f81aa4184012837305f503568308a7120c202e436780d505e6326c13e844c81ab41846a640b9a0c201d4012837301720c9c55e40b9804a0dcc19380d505e609f416d821f017241842d691bf016e076c4fb45ad98be34bc655868b10a2531a193c0d505e609f416d821f0172418419385ad1a561aa48928c948d53247c52e45ad889a34a431b8d08889b4984408877f166a531c57a4327816e34aca3c43178d5229dc51c40d581aa311209ac58d08ee235c67d40d5804a418418b8373026a2d24a1483df130601fc06a8ac30c3e2f0a09ad061171604d2189c27d02de219209ac135004a0c5ca1483df06e6260c03f862301a904d6012831728520f7c1b9898300fe03543108ac081ab0354830802506e6260c2c6838d075e16b40a1813509da0c9c10b8263178e44d47a540d5804a09942d6831301a90c5e8308317177639a218bd061004a0dcc2268b49109e11dc2ab8f110b1e0c5a427d061004a0dcc226884f11d911364ac847720c200941b989831cd2188c2d68f110b1e2e2c2264959a0c2213c73448ed9b72349c0ed8b5287830f046bb4877890612f22d6c02506e6155a17dc2fb1a4d0f9e3e78bad0c6e2e8217dc639171d07fe78291b108ba470a05cc38b0579020e0198f3080ff4ab422480371705009603f8083004a0e2c1c686b5017207fc3158ffb0c1a3a4417d41ff8172020c43b81ff00fe00941c5838d11da132c1f392c300ae26321f3c08310ee07fc4769061004a0e2c05c807f071a16fc5c583af1a96154c29885b10b5a06246ce805d08460f9c62048ed92b602e6041887703fe01fc8308025071a1ad427688ed0c5649942a5860d08922d2c05c82fb26664f1c10b8f6900ea2f2c1d7847d09f6152c08489f30172199c33586930a1213b44cb8fdf12b248740ad8f571171256605c841712b2124431a495992b235ac81449f3a0320cdc7d14997a4921d847058f5f205227d44f9861f238923b603f808310ee07fc20b84ed20c200941d7838b071a19ec4c188ed0a8a4ffc26593630d3240ec8a78f750ce60c94316810f0512186c5c58997148a2b1c5558433186d265e3bd896987da2b12476d061004a0e2c0418877071a07fc05c914f171639a418b858f21ce213a43bc22710da19bc192432d9f1a2e0a17dc32505f62772191cf11205107fe03f80250d6a0c8c30681ff083a3ec411389dc83ff009435a832300fe18341c581ff132e4ec4a4b832d13b907fe113937903fd142e1138464864701fc0419061004a0ebc1c5838d0d761ad43138997292e10745c5914f0646151428580572412019c21085d32272485230bc67b1d460c92285c54502d223542df88ed1ebe391431f8f0a864718ac012808300fe189c20e8997229e1554830838b1716525c9d8838d0cf60c5c2c78323064a0cb6112840d22f50c8e335866f183e45ec956832d20b101fe8758083004a0e2c1c686bb0d6a418403f862b24ca1a4c334866b0a260c947fd844b171610d419184cb24264ccc0a84323875e0c8a21ac05504be354a191d18906460c848bf432386463bec22c91a88647117c2288efc864329d44b48a7c85b321f45d5862105b101fe830802507160c845c5838d12b60ebc03f92c31e4e0c8a03fc98317160ebc21a84cb00fe4ab47e9443597160ebc191d17f13062a145a683ff15190c8604180250d7633ca041c08300c2009418f838d0d6a07fc288917683ff189c78e8c59242e2772041c025071a020c378831f0d6a07fc3158c59062b20944ee41ff804a) (q (ReplayFast.packedGroup 6 0x1e243d68ac505c60a142328419266220443b4877f22e20c7a3d6c2e3050a119456880270f591e263c481db050a119455c4789850a119457e91ed10361e54408877f15fa2b44013878885930a1420c84650592211e2a284129063009c1a447ad96162d541cb867f1b8a3a2c3724789a9b62c2a209c465050a10644e2814b0d36104c17183770f121d52209c465050a28a42098ac48f132b145b683af20051d562328419050a29aa38ec02707210a1601282848c1b491c74442858e3a18dc142860d05c64cc4408877f0ed210642328a61143e45c457942858c721834171841905091cae098830f0bee3a0a378c3970ef50a16998881b0f2a20443b48b1116062b849a18dc5264a03d4142460d88ca438430646c7804a300a306c419004a183431b8c1318f234245968cc30d0a0bb41ca91ab032249c2306c4190c6e11366c0877a884b18e4506441988320b8c30d860d0849106623286f10d8e10645aa8465004a30e4427838705ae0ad42388ce71b7e09f46db82ef133205c489e44198d8e1bc42268465083235ec212846508e235dc2ca823c88331cac998880f23e251cc13e86c708e2119422686f1004a2ae4a64841918511cae23286f10c76283a378c6f10c3a18dc54746f18de21c7631b8a928de34cc440791f10d8e18dc2128471089a2a2ca648a888d8f113444146a9880651aa32eca8d15360ffc53e4321950a0c82226c465089a3114329c36b0e11183616b8387117e397415a444d88ca1834232842528e63e9c1c3869d0e4620443bf876904fa00943bd8ac5089a1c141a48493249a313230bcc1b249a31fa306c6111a561c8c30646118d3630fc31190548c1b1a6c4c186230c422ef2305c4eb2271130600f84c086f300841bc45cd845618422bac5e5232914ce31f88cc8a1713b47ef411780d6045a283c0252669137607b85cc8983037c876437386e61b1a1bcc02f06f112863448e9e870b06d41c2444d804a311a212c4651889106699888110efe104c238841916161c8c3824419a66220443bf8a57269a3f82209c305138a27045858e871995104633c8fe48513235425094d1017e346c14443d396ce18ec607409d95e2027460943c1a2d245f21c5d4f11d250dce04a80990ae90d9e1e08639173d0d8e1c4942486b7177ca06863486af342c408877f0ed2362c60a8b2f22e23312192c4df282d0c666668c1d1b26394c59b42498d2e15ec79d824882eb141c309817513dd0c4e1b58d4885f3106c2098f88859f162c0a081b0855f161c1c484dc85131b4c2c185d30a8a4852138c5270ba5094e62c91d6849315ec65f423b8b02489a113ccd50c263322112c1310ca6267c34e42178cba3faa102c42f0a7210cc3d541fd965a18ec56b41d58da641da0dfc57b0ae505160e28830827f3a641b1413d818202fc00f81d4827303742db40d58eaa4bbc141405b80b60aba05cc4df206100960128eab017101de773871d18410096012838d017241c41b3813900ee04f406a413981aa00941c69061017207f41b3823b298604fc09c821704e101de0128fc70171009605c80770d2e00941b380d5064a04f6144831880ef154c012c025028a04f406a81bf01721a5c11381fd05f20d9c03b867b108e0c4a012c1bf01aa02e434b82f906ce01dc830867b21fe009441b821704a60dcc47786170492024c60088c312ba1cac42b41bf817207f406a858905f20d9c83081bf027a05141c58271081a085c10241bf81aa02e417c836703fa43fc10b822507fa06fc23b8555227e46cc1e9874b283506fe05c836721fe085c11280d524ce1ad40fe807f044e418417c807704e2155426582cf07a606fc0ae83b106ae0d6a1e9c249049e05421abc85506ae05742de83d30c722e045c78bb117320e5c44a43d3865a35746d58894844f089c1e94325844e0f4c33d90eb0bbe50442088419219e0c943378f750832181a1f3c60d04e904ce72881ac819309341ac4025804a499c35d93e721fe089410b869705f2418433d8adf02c203248a240d581aa009475580d5004a07f4285813287bf21f469d432d918a370218fcca719ba076c58542fb8cda17942108512859f099c21a413380ee04ca0eac0dd030901de03b81fd0171054e02082ce80ef142c03b40c998022654251407782a603241128217040e02e417c80d520c219ec03b919d04a61794124824f05f60a242c481d5063e1e4c39c80930132190c25341d580fe054433d82f9233a17541719267106e4eb41fa832d03aa16b44ea915710221fd42fc8889139d0cb69f890411a6d0a26129824f049205444ad407782a60324112821701720be406a869b20c234f457d8271005a04f403b85550512054423b8249136605740df4271871616b203bc0c9049e418405c80c9042e089469e83fd02a6035457d85890d361554145807705f24ffc2d681bf02ba16f46a5407781a2128c03b41bf898204ac6ad835882a7032410b822504e202e406a81bf04a61a6c0a9832d063e33b2138c0d5017203240df8d3d04a7089410b82f920c219ec34b919d06be0d6c2f2816118023da20dfc0c9042e08940df80b901aa0b8c17c867b04a646742f2842104e20cb693386bb10e109c6447879284a71c641278225042e094c35d831f10e21084a4b832c84a7499c1a49061027a0e2c22685b51dc506fe064824f049202e4112821705f2) (ReplayFast.packedGroup 6 0x11d62d0896e880313d431943578806100467e4031803a00c4211938c865316242ba840f08ea0aa425442b7812e0ada113c0b9044e02dc1468073031e1a6c2f4802505b62e4c1d78329099e05cc311863f06ee485c77c91631f32462416187868653089c05c82db11b618c487d42278bd243841138073004a1a6c1bb863f1085089e05c85e90df61b3c11386230c3a25dc2c7852315ba2f1475986c6844f1bec012807301721a6c2f48377044e0d240b98545065211dc2758e6686531a641d780b30cf216fc0c78d4b293e485490b874d0a122e2c28390e31a46418a113c69b00e600941bb83290bd201cc37d869b004a0ddc62585ef089205cc1d782270d3a20443d4877f0f9218e41ab853b0ede1c148c2918104122dcc22b915b04da3bb237dc5e921c201cc012869b0df60ddc42146fb80e61a6c0128377110602e40c785e900fe0ebc0b98847230a4604227845722fe3bb4288844704da099c12d90031f1e498c8ad9111008a1bea423c0731ff9210e03983288f1703a4856474d9d8e1d32194c5e906511b9690d8635015a3eba2f7c4771a8117ae23a803880e70094039454d8b0241f41b9423789e21e22039c23700e5077605b88bf0b1a0e2498c407381720e240ee80730cf2163484a407380e6220a1abcb7b204a2df2039c0b903ba352c9fe82e500e63d8c0568762863f4cb46fc942686334ec4a4b800c83bb077433c9413017107762f480b90712077415d869b11060b7c1c4858700e60454331865f0632237405593188633161c07191731f72074472684490a86154a0eec0b90d360b945fa855724de01ca0bac6d1070e1d5205cc025046e05d405c8319063e15341ab8a7103b605d41518aff161e1a1496881dd0dca383448f435799220c5c5a78ce106ae36c22a6c1750a9a17ac0ed82a3104616544f745eba662203c8f881752992299a2a6c175062e1dea1abc17123550c7e421869f101e47c4408877f0bd60d5c18f8c2d17ce2bc45ee8bda863f076c18f4357984e0c5c5ea8ae9124e2f8a18fc2a315b2244c573431981720c6418f847706ae13ac788913f039615342dd45ed98662fe40ed8af08a9b009c271873886af0c7c18c80b906ae50cc271c4770afe13c49db90e70396190c25380af130d0d5e34d80b9063e0c642bf878b0eaa009c2a640b9863e0d5c18c81750d9e1ce40138fa7084a1a7c05c831f02ea3e9c34f880f23e220443bf86cf0e72009c21285e902e6138c2f685ef25a2211c26f8eea908f10bc6698927167d17be6438c970bae3b5a2f6cf53085e1dea271cfa70d3e203c8f888110efe1da40ba85ed09c6299c7048b471aaa336a2f6c85518ad02e640791f110221dfc7d385ed0bd602e42f78e0917ba2f9a2f7cbdb1792318c5e843579f4e0d5a2f5c8e117f10d5e2f78175063e1b3c2658319084a1a7c3d4880f0fa247c440887c90b0a17a40b985eb204a0d5c26f85d30b1e3d4c9348da28bd71a7c40791f110221dfc3b48175108e215470485eb1b2517be0ba831f0632109434f87a90bd205cc18f817509960c64013834b05b61a7c40887c90efe1da421283af10ae40944b0877b1c5e384486185ef2205215e34f880f23e220443bf8769108e21542718e09092521566458c4322e22be2423cd0d18ae50bc58b47a9901e47c440887c90bda1ea48128c05179a38245f447a9901e47c460e8bed1c122f3a2f6c80f23e230b45e98e0917dd10969ff84cb0d9e161423b87552476129c02e80af055621943d4818301c50c6621283ec844f19fc342822682eb05d411bc6230bd205ca0bac02502ea19e411b831f0b1222d20bac2370bda0c7c1c386d127de1d540ba88470d0a0c62423caff044a320218cc1750d3e204418c85eb844a17aa18cc77f0ed2440c18c8207196517ae5878b3715fe17ac5a347558afe11dc92586630ae23b640e580e30bef34dc86245ed846e0e1c18f81750da2210c5ed8c1d0d3e20445f3877f05ea17ac616924b0cc6198489f80d102de09f41c144ffa8ce4f546a540b995b62b645738aed15ca0bd405c423782ea0fb2113c63916e905d601284250eaa05d418f86d1070e13fc39c87552662203c8f888110f921dfc3b483b7046e4b4410385f728e609f4a6382272992331ca178b06846f4cc440791f10bda532411b822518f917b663d8e8715f105d618f86d1070e13fc39c9331101e47c40ba8c192992305a0bac6d1063e0e1c39c84ff2662203c8f888110f9205d4a64902517fd05d65fe840302e913fe92586630f11109631c8755063e4cc4408867f09fe27f496882ed0bda200c26a88472662203c8f884252992282a423d33110221dfc89f816f263a27fa27fd331101e47c440887c916b22d945af94c916c6211c26a84eb09fe2d82423d33110221dfc89f816f263a2d6a3d6c4eb0f13449c8734755863e10667f8823c8827166459c431f804a0b2431b841305920c7c3428b2505090c7e1648637050a081c63a8681063e4bfa209c2850c3a081c73b8c74863f0bbc61e42c98c6e287a02fc05f272a051a142c0250f1219fc18f82e30d3e0b243aa828508ca104c3d68847083228a2423c46515e51eb640791f110221dfc5758b3d16163ce463189d102de25145a1431f8eaa0c7c3c4c465050a2b1218fc465050a0c7a20cc8110ed21dfc8b8431f96da34aa164c0250eaa0b242328285108e)))) (q (q (ReplayFast.packedGroup 6 0x142421144418d02139c744443f8c7227ea21bc02129650fce1de876284e33d8c0498762849315642da418999d6264c01684f30aa902a61f091a0805b0b94012802d00ca0dac38484f3004a0dac6b4802d00ca15140a59141075609240c484010d2e152436985bf076e038c3f384d10d721aec2e993ad04e24d6c01580a904ce165c08340a9804a10dc0548285083a0f7c1f94437829610342d6917b050a0f7c4e39004805b0094017801d005a4ff4a08814705ca501c1188eab27fe0a1421f88c287e70cac8c790af20ca03dc45243d1840e2ed219cc68b067242c492c42b98f921da439542ad8c4a19dc1c486d1284a48bc45d91a1278a0d6a151c3750e1108b63b8878522e108766029325196907f63b487d906124c9432d8cb1195e237c65a40ff8d3e4cc407f41f795de2d5c5868dc7163507ce2e3915281ff1a046b0409d8c4e016e4de847b01fe016c3168603013a07cc4de82470c02018c33b80991efa0f4204ec0ff00b618b4301860100c626f432786c9013207dc15c83ef09d6511404e821d086e3d243c986990a7e4dfa04ec0ff00b6193c35986c90c5a0fbc00d89bd0c6211240fb82b90c0649fc0c18ca5288a163c27582071e460a8c04e86c5104e34ac3b481fd208e2fda0fec769045a4c941568c30813b0fcc04e8f731f423e7422a860f1ac1027604e88d9260e064c0fe43f39f460fcc8e1848d17490a8e29c87ab062e14ec1518b490c4208f42d281db097e34221f7c9bd0c5a18048918602857303fc0c1805b0c9e18b44de86c90c02180c031867701320fba0fbc0ff00b619dc31686030c0215bc0fb866b057226241e8c1830c9e1b242aa43338d92154215cc0ff00b618b4300864f0d92006c15c8ca511a90ae607f805b0c9e1b249d6927f0c5a180c318816f040e0ae401280750666125a0adcd811825016e1728ff700b6060c0ad89bd013243cc1e8422d970218ec660421b845a086c01c43d185b6016c2b48677004a0e4489942ad83b62b520afc6670cde4dd49aa405b8bbe180c2ef89bd0132016c35a86bb055a159a02dc0ff0cee44cc220805a813b02745b4405b8c8a26f49fb8677284a060c156860107ea016c1658099194a18144d9825d03a6057408c815f10823d7c1e88b1516262c743638b1887a30eec3c78ad307a207f22b3c57309f21812156c2e50ada159c7fb90450c5a0ab404c860107c6009402d83910c0a069c09d891a865f27c44f689f90d8e27aa0c1c0ff01321b3c327862d0c02180ca068063030615ec2b68f0a83073a6c0df8219132903fe04c85df23423fdc197940d07c603fc26889db288a3e6c0c1860481ff19dc2ef91a11fee50344ed84eb065e51140fb806307c6026407f869507df3df42aa40ffa34219dc2ef8ff7281a276c275832f288a07dc2698105020603fc34c86a7169503fe33b85df23423fdca0689db09d60cbca2281f70d2619f40b784d3020a03fc1038025194a4f141f7449797f64c1c5bc43ef94060ccc1f78a47146229144068a1687df0fbc24b86210d3a204440787691d2e28647f78a2e892f29641d18ac887df2b2c1d18a5a866722d41f98333145a4c1c52d43338c4234ac56441f78ce607dc0938f8c865f46847fb80630cee503404c83e30bbe16bc7b285bb1efa0a0400d8ee513b615b424b83ef0b1e14bc8e485110ce610dc17582471116081c25c832f07220edc4768f5f1eb20ccc29188e1186639dc6484333a49e0ccc2e18cdf0746323a199c7eb0fd21da48f883090d7e0ccc5ec48eda9d22b54470cfa71f7d16be8d0940d0b5e49ca46ec06f012212cc97148d7858239d2466c1b1035a046ca4447cf839a36f21a7c34f0f9e36b20bec62522121b2433a8ffb0a9e0974353864f0a8649cc0be47ff83ea0094118476d905a1ffa2dec59502e21afc413877f0fb249ec1c1420f841e487a21ac80f23e2532220dc6970b790d56256847f10390c4696087a10a3e12dc18889848103010c040434f8f9e467a144d47d154907fe0ff8d5f1e02116c77d424d803e460a114ce9308f5084e5418ac908662ab2032c327119a1b4c0328627086a1192032c36b00ca5064313832680cb0c9c032824d08c9019603283271326084c00d814a84270b941938627119a0dac3b6906f0691019619389930aa60dac72a836b064e23342c1898f048a0b9446b834f06aa019413d8229217a2182032c5830cee093c109828900ca17ec20d904880cb019443048d786d60f22466c9930aa923168698a128df71acc7e84327a2822224755836b0da64bd41c988b50df634ac19346fb8df62b0a45aca131a56285244bc033003e08c244ad115096e446a444ceab0aa921c616091ee858b0b8c3bd41ed83da0b1464c486596823d9c7ec48578d760acc25444138b2a104a03bcddf00ed100618084008c0f099c30345ef89e217ba42ac6271e3a4cbc84344f38c4e3c7423290c722ea3e348d043f18d2e19dc232885507e213cc2f08c1e90ab431c30245ef8cee177c2f748478bbe14ca421cea726c618023d4c6010c06018c47b4787871e3fa23b7c0af020d1d362958798887f024c00e802f012a2424118843e8df73aac29445179dc2145a051c2ff0145080e2c58141185e5312054c0850152041a015c2ff048a07dc101802a8d8f404c76f46338d0e10cc2cc92328bdf11dc60f40a3842a028a283c191268d) (q (ReplayFast.packedGroup 6 0x446424585151a6a1e8c3da92f70009111628a80112226041488c8ec10a5a445402191648023041488c8011095e147488a4385a6e2441a1b8cec1053f116c9b740118a2a041488c83850a5a14c4825801106e23b02008d1150006116c08280e501ba040488581b700220afc88385ff04020a2c14f83b0870b444428a845b01ca06e41c28ec10202442c161852d0a624454008904a8857009408e8538870b041488c83718a5a16a488a435f820a123488c400b8fd63f9a002c0fb1ee21d647f380e501ba0284387818f0326156422290968007000c005911509923dc4262835f222601bc0829119095e122c1b8911108b60394002842b242a16fc28a84c3242234d21b8c1012216022c22d81052232039416181b924d50016082911909160f5c257806f08b615641c290970ada445c1b8851500090e1602481052232122c080910b08b603940c9948f070a1e7c1618109021a13ec8888fe707e6014c0a4435f898a040488584c91ee2022c082911900164454257806f0006039402b835f08fa120488b83e3281a154420f8559212e14440da8fe71e324aec445870a86bf1314080910b09923dc4082911900164454257845b01ca0d7c868846910150d7e26284c91ee2002c88a800308b6381c1af8005820a4464257845b01ca037481092150b7e156426187bf25661ed497b870f120a1d6400291171fce15b43f590d9212e1c340bc435f80ae14bc298852706be19cc2fe8f8b0a8e260a262c0030992002c88a81539ee23b0401e8105223212bc22d80e502a616a437e873f0f6e1f0426291130f1a130c75f847d09021e4e84b94ab222d1e3608291190b7e04e42ac848d0e1f039406e8759014224143c944c5895e122c26244c988b603ec760936f020a4464001800b222a03ec76085a901fa442c257845b01ca1bd437b87650f8a13242df87d501a644422d4c5150a621e9c82544dd87260ee475483c9128d071607d8ec1222a116c072804300fa1bb437b930d0f8a041488c87a11a6a145407e910b095e01bc22d80e50936132488b85bf034a425c0da85611041002e9af8003820a446488d85c12236002c88a80031ee2022c03781052232116c26e8105223212c422d87e91d82040488582bf220e16a43e087bf25c21ed4318911707b61204a2b853708da147c84b8559031a412a0a9c45b0f19000e00591152236000c88b80fb1d82041488c911b08b607140a99112838b12c4021883c82a7445c04880fd221601bc082911908b6054c88382bf09b9054e02e80fd01f6041488c81c502a60aa497d87fe82a73b040a990d0838b1bdc3e281c48007041488c84b108b6039400184c8838b116c082911909620712001c0fb1d82041488c845b01ca2294001400ba236002c3879117116a3dc4452c0fd114922d688d800b0e1e445c3f48ec102022296885888b857e208631891068fd3041488c84b108b616a43e0878da61a3c92387c105223212c422d870f0f821efc98687b525ee1e3488580fd02021fa47b8478d820a446416191110f1a3dc43b882350ff615642ad818f1ab6425a3c6c0fb0f1a3b023f3c2a927891e360829119241a4e3c889470f88b6041488c80e5098612047b880fd1cb6442a005c1052232446c258800b1ee203ec2d48ec1020a446422d80e5000701a43e087bd261a00a4001807c8b53116c0829119038b0394264400b820a446488d84b108b60394045800b209601ac0e287b30e1e1ef43c684c308fa122c2409113222e48ac2ac85a90fc714549b1400b8116041488c911b09621f8c28a87e70f2e00a400580d7222e120423747e788b6041488c80e50f7a130c245936322251f8e88d81bb0116041488c84b108b603943f387b30fc61ef42ac84c308fa120441047e788b614d44b147939fce1fac88b445b820a44643f38793223a116c3b84821a456445a3c9c7e7020a446490691130f264ab408080fb222e3e448858f7111161be43cb88209083065c8fd93c28fcf041488c8ec5222a113c22a9113223a17fe080910b00de041488c84af01f63dc404587e70df23aa488887030f8a1e5c989805701ca17fc45a911b1082445c4828559085616fc90c48418202442c3189107114a210245ac101221603ec7b88057020a44643f386f9262617fc38187c5095e03942e084c6914b4c4c9b445ff820a446423e8481222e0f8c3188421220e17fc9b490d08fcf015c445847d0902445c1f187e7083e14447f3488b9016210613390d08fcf1f9c0f885ff21a11fae0c78193212e046c4ce41058206041431f82788fd33c94760479ba12e1e6c82547e78842315423e87591fcd1e4e76091191d8a11743b8d20d22251d6e6fa86bc85e70e5492e82f28e57081c23247098cee47f2363c38f26620e5c408881b0efe1e5480083bb059605bc58f88da8d8b0b8c4114181830213e489f469d840e51da34ccf3d14e90ea64b587670fae4c147b583a91fc119b631391a08c8b1acc62e45c7a66e04b499687670ed24c143c88f370e09020e2ef857f08ee13c404145af8cee4202204c409122516961b592f487e30b94313815107e215522cbc0ef274115ee5a4822716ed15be2ff841c8ad3361c6608c111b8e341a2b3c5990eb63b7a2a8c56d08f514fe1ec84850a6e410c050412b8cda19bc09545398a224bc2279c57f1e2e4f4a273c2c91451092e1258ff6892f) (ReplayFast.packedGroup 6 0x2608d9117001211b42ac818a823b4c347f540db832614fa005c08100c2002406b8545001501060308001104a3b0408e84b1095a446ca6b9116800700040408009104a3b047038f470886000c868804101b644642e484950fca446c88b82b1055603bc0dd84b50122442c88382bf26cd036e04080010012110c2c280610972036c2a285111bbd036e04080010012110c2c28f47104a3b0408f9113023a12c488d85cb01b6052a08fd20d00c1000e040800100123d1c03088251d82381c99982a90566052488591070fca446c07a911909620474001911308c214441bf911c80c3000404088251d8216fc88a806122323b1425780f3023a444c288811f08fa130c09387c0829317142e593a6823f047488980f3001202042df80011d9224bc7b883e31e4a445c37b84811db501860b2911300123b947b8851100c202042e4911b0b9e40745cd81490922425c08f91170326156c4f741658102172488d81bb0002209476080ef112a445403785bf08a6010c03e86ed0de64c343d083110e8244ec82581e50a2a1f3c431911125c60e74541411d801202042df811d271e4dec40e40099c0e02040048f71000201640b280091ee202040d18e070695059608a80bc801302040c785bf0012444c0b28ec102ce425c04a811b02da44640a68ec507c231541178538829b039c792814d0de6446c3a08c7682db059c84b819d0102381c3f2416782ca3b0401e80e70012444c04d80810b0e063c2df816f1d7e06b439e838d25ee028423e89e882cb002488980478002019a004c00901da039c0b2911880130204000800920962094024818f0b7e3b042ed9119036e1e9436d873f261a4d9488e864b008e442a004c0810b0e063c2df80011c0e04649ad911b104a3b042ed91190376078439f930d1e4a4d94004911d071a452a0b2c82f1d81054e79280e709b5053607b803d1e4a1bbc37992f70e8202849da8ebf08fa1e4a002c11900a6001209ccf632221049e8988ec0823b000423e848b08863dc2040c08112b504161768773249903f623e84d28103020488c80fd010244642889113020a13ec0008a7b104a3b04021938f0dda1bbc960879d1afa101c88a801507b2445c06b94d71506145429a911b0b3a055c8254105800211744128ec081fb144424491128103020406cc00109a502b614d8216810311f427d8511222620bc760808108be029631f911c810303bc021807d0dda1bbc960879d1afa101c88a83d5002a487c28a8535100a412a023c28d05220a6c88393c521a100a6076846901410046000948526b6446c7f3800100ce444c02690970322381c02a8447004a43447b881a701d214fc88b8011223a09b48858e2d222207340b281670c5a1d32008d0d126b6444c2fa801101ae4454228884d1641004602685150a6a445444a83d708a244ec79e840a801700940a54009823214e4889803d00f2234c29a80d7243e49b488b81c3212e063c29f4005804a0532000c00109923dc2001c069037612c42b0930d26dd0006001911b020a44642e084b108b60394045835f09861efc3de87c325ee1d0414f81e301420004023803d00524344760825f22160b3405240038006116c082911901ca00140dc8009222605b4760808100861bb437786f30e4a4bdc3a08011212e002c3fd930f03c23dc42df80fd0272442c2ac83b902f2444408981528017001490a800b1ee2004484b81911fce0164001811d0012444c0b681c508b6041476080810dda1e5c056911901b2156411a911707d23dd40a340118012444c22d810502da3b0404086ed0f2e02b4001911901ba049c0c387b90021002e004911308b604140b68ec101021bb43cb80ad0006446406e81930016425c88b8127030e156411a416d815a000c06e80fb1ee208040049113020a446407d8f71015a000c00281b90ff61be4392837102da2fc490a904b19ea425a1b8c105223203ec7b8800922261fec37f87410202442c00180050372039488883b903bd02b6004911308b6041488c80ad020203ec8858f7109163bdc1f9911107920ee467740ad815a425c0c780092226000c00281b908b6041488c80e51d82020402185db0dda1bcc9878f710e4a1d0407e81e1221616fc1dc8139222215640b681790226412a056c18f0012444c0018005037219ac338845b020a44640728e0706e23b0403480810bb64c347b880fd038a02ac056910b26e24d748839117095a15821b8c18f0012444c082911901ca040407d910b1ee21fec1c287010eca0fcc88883b926550026001845b020a446407280091d82040407d910b1ee2147488a806f095e0a7c1b8842b1fce01141c2809f0df213743b1911086e3002476080fb1ee20a7c22d89e6853f000c06e818f0403064c3269096837306e40db911102a705b4825400b832e002a004c445209606dc03c80690006041488c80e50a3a4454257815301fa442c14f930d0ac2441c10080090122023488b9097024e0032004c00300f2147488a815301fa442c0348445209606dc0829119095e039414f930d0ac2441c10080050ce203741b891110aba049c85b800886e301e428e911502a603f48858105223212bc0348ea90dda0dc2222c003000a048c74c40118ab200421c2c0030cd619c4703828d05220e12008c235222d001622280050a5a4452002c011222603ec7b88049020a))) (q (ReplayFast.packedGroup 6 0x204760803f01de01f437687252582002c88b935f222a12cc0378091008e3dc4076904b021606dc0aa87b301b2072c0e8909722220e7c36b40eda236011c7b881cf01b3024c04dc00101c5011e00180471fcd02060008067005303cc01480f500c3191c88540298016445c9af911509660f6c01491130102018439e871b00063f9c0378091000203b49a9811d2096042c0aa809b0126038c7b181cb2222425c1cc930a8137000401480f300063f9c889804d0016445c9af911509660f6c04080610dde01f4760811d2096134c23e8f710952065c06c858d1146026a08ec1cf134d03ce005911726be445425983db0052444c04080610f7e446407b849a81db06d40db879a8103444c005911726be445425980031fce16fc2e4911901ee11fc00484c31d821efc97b8759014101863da800b222e0004030911909a611f4124846c80c31ed4124823480534d7c88a800b222e000c7f385150a62515c0a6904a802b0b5437640139f5616d2005c00b0026535c88d400b80163dc40018fe7032e00a40408060802706ec0058f7100063f9c0cb802901d2000406b85150a6a059c825871b10824bdc2df811d09a5002e0058495223203cc88d85c1096203dc23e801301da4ef2009c013002903ce00994d72229004e0a99097036a023409c800b092a446423e801322260264000816501c60744079911082cb113c257806f209d054e09c80990002072c07141398016125488c80132226113c25780f708fa000c7f3911b02a606ec2e081e1098606443e0909725c2010469a400b82724464009911300063f9c0b2800b0a2a14b42989115209612bc227913b029b488c9e1400b802a0594703800b1d820d848e3838f029a172c2e286bc829b002c76091c706c2063c09c9119095e01bc0b280f700063f9c0d29097048204342c085b703a244440bd8820801704e488c84af0026444c1eb806f029a05942c780f700063f9c026846b271e398437687a10e4a34d4346800b0b7e069484b808d021a06d40c8880902f21b5c36a91e309be0bbc2ee9242801704e488c801322264e3c379874102ca03dc04c80010016038a0b2c139223203dc0099113223606ec2e0815303c2063c1b08ec108ba1fca0a9c73b01da005439d80ed029a004c889873f261a4e3c76092e12236000c69a804106220046008904a829b004c889844f002904e6956806081e718c416340ed8a2a004c88987a1258234d488a852d02ce446a050c4471ee1005606b91148027000c7f380131ee20054023c197005100560098f71002a035c0a6401380ba000424c80bb27b60f8c20f82d3002644642e884d28027000424c93db00ba02ec1f1841f078617a427d80031fce011c760803f031e059406b9115051a026422b80f300fa1bbc9508743026e0424009821b0422434204dc0031fce011400080a102ee04e2014d11900063f9c022800102a6026c07691150052019c8894029895e00a2076c0ed00063f9c022852d0a6a446c825816702161c6c97b92a10ff6028409b911308fa13ec02b93ba8137446407680031fce011404d816d222a035c88b8481095a028437c87030f2e1f14263818b0a3a170488d418b81ae445c88c9113094a08d49af911b0b222a1a0b6d11900063f9c02284af02da444c014c48b089e00a20b6c04702a744640018fe7008a3b040b6848d02a505b688c8ec10bb6444c0768ec5255a147488b911b276a1bf4965936302cf000c7f385150a6a22f482541658002126476492570632151c00d4015a55a005488c814d8922018200ac015008e3b0200ac0ed02ca445425780031fce01141f1851500fa1bb437b87a10f8a10f400a8167209614c488d80031fce065c2e0814c82cf20cc91084af037a261484b911b272615420b2c4b90002019c76240d980063f9c25c904b036e049c28a80d908fa1d6425e86f90f2e309448281498896445206cd04b024e06dc0018fe70292444c24284bd0b7e03620a4c51520964d8c88a944f2839049e0018fe727861c6c97b84870eb102060018fe7092a04747b886fd0dfe1c549658741024e425c04086e901ae412c28a93c2824f03a40018fe7032e047c40a84fb12b502060018fe70102072c2b6853d0a2a14c49e1904a810344540018fe70002446c0dd8041246e412c0e38f9a80c344540008e0700c2049c760944f09a6446c0408f7100a202f408a8360824f018488a80031fce01e407780db0dda1bcc3a08127031e065c7b894471dca15b4469911b06221d2c82541278002134c08fc5bf0b9207840dd911a81b7000c1e38fe680c344540018fe7212e04340c881b500c23b0401f80ef023e1cfc39e930d256601f40bc80db11a5047e88a80611d8203bc0018fe7212e06d40c8800103c216fc2694061a12e000c000944f09a6446c2e780611ee2014465e80ba823b000c7f3847d092a039e3ac8f7081b7156490340818b7e000c7f38001037603a40cb81e10e7e3e6c96581c72096147c91b406180063f9c022808b096e01bc2df810d038206540748ebf0db64e8439e828d256605e436b855904fe11ec1d391068083145428f926d209500f623e8481083e01747b8400b80063f9c0e781cb2096425c0c887a480134e3c9bd8354800701843b880010102209476080031ee200f407380412232172488d800b222e12d41ec848501b6425c004811d0f6d) (q (ReplayFast.packedGroup 6 0x1ae02c811b0336051a030c679069501460288eab142d0146517854914461a440a882cb00160b9450d404d872e2862023ca2f09e244fc0b790e70b1e011c3c1882b114e2862023d22d09e2439c2c78a2710961fbc8b69069026900f601b8023046100a61658f54802336640088d0f1992366c00cc397058900466648d9905c6366c998881100521dfc3b4801117520bbc992820728e609f41be83930625004600c8c7d007a343c6cb80471b3201cc6ca85df0021011e01e8d0f00830dd44ad403d803231f414686390c7636546b2803d1b32189491786c9234245d46cd84910d16193c1658040807b1a6c01e404198fa33241ca83bb05e61e3c8f8910d1b3500f600c8d9918fa18e46ca85df0022365a00cccc91d56366400c8029804a306200cc2e305de18e46ca8d970d021a7c40887690e560c22008c025183221b410392d10c4234fa005c39b1ea900262c285870509000e06f81cb025600e2000c001005206ec00c9119008e03dc2e08f710012444c020847d1d92063c0f0873f002200a40dd80192232170407b80471ee200248898001008211f4764818f03c21cfc965805d017a163c005911700063f9c1f0803d0b163c44120818d20961f8c9e140418012444c020904b009a0e84008c019008e3dc488a8011088e3b12008c00b222e0f6c98692e10032446407b80031fce33dc00891d11d81013600c80292232170407b800b222e1f0490c404180063f9c08580092226006401491190b8203dc0059117096a131c3e092cb2786261408e40098032011c7b880292232170400591170012028200cc09b222600a40dd800b222e000c7f3808101b200647b884850eb221dc37e92f70b224b2c06393c3222a412c0b381c7221d006604d8019222a01f422388d28033020403084fb0082002c88b809b22260f640018fe7009a00a425a81bb0122000470380bb0a2a14d40b3904b0e364884035810b0f6a1c2c00c899b01de442c0288ec080fb01040018fe70136444c02680290376002c88b80cf11ba4b84986807c81b3020403084fb0082002c88b809b22260f640018fe7009a00a425a81bb01b23dc406d9115019e237406392e1261a1ed423683ff00fb01f4a2b80111d81036e0059117096a000c7f380011c0e02ec28a853502ce412c38d81450f6a16fc07e846c81b30f642428759208611b205dd21f07d6008c01a80bb093e03640cf872c8177134c05d86ab225103663f283330d79031e020800b222e00a425a81bb012201bc06793528103018400591170136444c1ec802900063f9c84b855b1e321cbc3dd8537090a0ffc7b88f29014101860018fe70136444c02680290016445c0409097021a06442ad8061026d020604d9113005206ec005911700063f9c70380810b7e21dc7b880d901de03d4760910b018e1f9206cc0031fce002c88b80290376026c88980810b7e21dc7b880d92096111c2e785bf0082000c7f3809b222601340059117005212d40dd858f01223b04034859725c6063c98689b700fa12ec2b888d309ee487a06cc0810b9e16fc02080031fce026c889804d0016445c01484b5037602440858f872592063c28a851f222a487c01a83eb0e59033e07480ef1ee202862238ec08103026c889800b222e000c7f38e070102071c939904b021603647b8849f014203bc07a8ec122164144063c2db033e4b0a050c0031fce042c020800b222e00a425a81bb01224b2428a851f0291020602080031fce026c889804d0016445c01484b50376024406380cf01b6039c0408ec100d24b8c98692cb00fa234c0b3844a8103020405040e781ea075c0ec94eb2215036e063809b019e27aa040c0410136444c0059117005212d40dd809100063f9c0748197090a20ec04040cfa226002c88b80031fce000468d8707030e0fdc00f81090176039a063c0c70082000c7f3809b222601340059117005212d40dd80911d8203bc9b340c78136002c00084d30b1a111c25440618a063c62020c0611d82033c000851500223a5488a40118052000c020851f0021018603c80cf0a2a026c030844b11a5018604d80cf0a2a031c0018fe722260134014800100fa1bcc3a08061222a487c1f580db023e3c3c0c780250d31036e26984ed0a9d01860018fe7009a031c03e86ed06220182067c0cf00c3412c030800105860afc8889107012e45ca067c0cf0016445c04d911307b2000c7f3804d005212d40dd809102164f0c96a871b0f6a036c76081271ee2014488582bf220e18fc3f3827280a30144005911704be43440f59107279e11f423740dba4421bcc06d409b8136412c0018fe7005204e49e192cb0e7e03b407980c70f4a16fc00591170002049c7b8849d09a503ce014809b209604e40018fe70216002c88b84b503760244964899b01d203ca09cc5150a3e04e204dd209029a425c0e380950135053676080031fce002c88b8fc9005104e69b19114823b1f8c88a40f39ee2442c16d913481db000c7f3818f032e3b947b840e79ee203662428336810353949a94029a2364d7c0148081008e028476240a58faa3aa43ae40818052446c9af91150102444c22880a48103446c2e4800109a611f4005911726be44541ed84b300063f9c24e8f7105ee1d62014d11b00063f9c000802901023b0401f80ef00fa1bbc97b80d90b92134c23e849d01cd03660018fe72236) (ReplayFast.packedGroup 6 0x2964343856714a2002c054858f0d7e4c047a040a981fa151c23e80a90c6e295c31283ee815303f42a38a4f034a295452e800b1fea294c27885790a8618dc52b8625015211220d2c1a5004a011c31c802901f907660ec8a571496187c52c41d981fa3aac01280471462186c0ebcff7040e03f40bb8a5d05ba29220e7c02506ed03f60e08a5114ba296c0e780fd01763d3452a40fd8382294452d8a5d01fa1d1452a41d18c7227fa07eca57039e075c40791f10382294452e8a5b0c7227fc07e84251ea6294a0e7c1d114b5070652d81c114ae119410381cf05c628c40128e77008d073e00581d710321fbc0e78a4d0382295c52e8a5b0176006c52a89e31e8218ec0ed859513fe2924529802508e2011c1128a4e83af29749988a5a839f296c0e781d18016188452c41cf94ba296c99881cf14aa10d411b8a52839f06940e0c02514ba296c83d93311022011c31c89ff004e07044f182b9149e19e407e85890a8a42540e6ca5503b629220e0ca5b20f62974023863913fe4cc440887c90ed203f40e08a4f038a071e201800a838b233c74141c194b641ec07e8a5d0c7227fc0139331101e47c41a487ad14aa532452941b985c61a8a0cac6850329069605d8a56832b1dac4098e970d3a1a7a089c547111100a6315800b02261b2c2a48a091422112c30f843323363aac1ba8a15140227f4504868d073600a42658ba28227152c33a8115060a0a8c07f8eab0c5617a420e800b150a052c03a83af2362404430f854081ff18ac16d81508017044c012804701fe00940898a7d08ca081c023800b1cee2a02005c11314fa002c0bbc9930c4a46841728375031648245a5400b822629f43128a830d92297c0128eab008e002c51a41139242044c52f9061008e2a0c0ca8a81034a01cc9988a4b1022422c3bf820702ed065608982a314bd044e01281131506292c0238397264a1d9c8f893cb14fd044e0ca8a81076e2a0c42f8025008e082c1048eab149601d451a82ef0d16044c7aa80f525ae42ea0cac1a5032a0274541933110361e5452581b5a686157c6e241a58d3617a486d419595060094023908b1495002e34582ed05ba3824005820710520b2c426877716a20f9a076c0ed0b99064e35388430b6505d61f2849682474fbc0ba40df8246037a0c5c6272501061e01984c0830700cc1bc417d8bbe0bea070c0e1078904a643c812882f70e3c46340ff82f629f405d86271d56006c7fb8189040e088c8ba846b02fa0b8c07f88110ed207f4992847716f105f66ab8b2303b633e20bdca7d0c4e05ec57b80bb18ce3fdc8d0822322ea2dbc31d8c610922076c9408c4e82f7189c636801b1fee109c1568207189e31ac34389b9187505e6171933082ef1b44a39827d0e0a0e4c0bb40298052193a0bbc36b2571055e0b88a5482273824413877f106a07048f488290eee0e6c00593df067603d4141811303da1d5c2d392cb02ad03de08180f682db1a6c00d41658da205920b3c4eb1a36201c3af819b227d05961b582e51a9d055662e907f025a05bc6494153a4f2346a0a6c6ad201504e672084531c7104ae4e380b9138901969f78064824f0e5c2e394ec823f11f4142411d9072295a07ec637149902760128047945e047407e8047145202ec5138a1d023e28b4095867f0d4210d404e8a24823f011c51480bb0d921894028cffb0bbe32944588f1d0a66193a023c051023e011a028c04d145a153c315804d00a228b207ec11d01fa139c05d86251fee468414085df066248c420f83e102f903f650f8a2d009a28a4232863b01f90476093811d143d049e09381391459049e0938a29082a052631291a0824f16242a381271cae10fa0a2c6251cb104ae516801b009a28a2093ca1b143a288c5178a2b0c3e10cc2258a19072e3aac31583af2371047623e811d144e02ec273411d88fa287451784bf059228a408e801b0a8e288c50c84a1072e0e8c0938a1a823b287425f811d145a151c2b38a22823b287433f90d513be04ac08e4139809a28a409ac5df1d0904ae0ed8f41143616542388a24813b277c516812b09d601345148a2b0c421dec11e83930b1e439c04e8f10825728b40268a290176289c2a784f1145618843bd823d0726163c8738a1f0c76076c4fd94671435049e4c98a16808f013451681270b12011a093c04d145a1b2433a86bd004e10fa023ca21144e28742018a2b0c66288c3498a211d5640dc50b8a1b073610240238a24823f274c026c43f145e013430e8a2a809b0134093811f1449049e03982e3145e4cc440887c906260e4c4118595143a289c81284111441047e1c386d110961d54164404d943601343bd411d8c7627ea07ec22313f503de90480550c1103ce30486010bc21812076c6250035039e752810e81bf0d0c0b440db8d3215042198a9481b3495430140cf87fe21fa05ec6871ea902ee05e86770b0a1b3c35e8d4b0176009416d862705ca0a0400d8390817702f426580ba817b189c05e86cf0c9e173c3678ff70cee1af44b380bd0d9e504432784d101c6177c300818313b650347b181c9052502f631380cf017a177c33b86010306276c2c183be819f189c05e85df1fee18040c189db0b060d24393835b09d6128a063c171075102f62ef86411fee4f1c31a40bb8d9e3ae2050cb2d15c22c0c6e28b108137147c5044081888e233203ec4cd1ded))))) (q (q (q (ReplayFast.packedGroup 6 0x19e420694f10ce6091c31e907301ba47dc2978372809f013c0538035015311c436882df1fad029e27494c50a8e4cdc054801b0841013e2c58547001a073c27494c5004e19e435e801b266e029c01183e10c8618f44c185b3035e015407d804e814f13a4a6280a90841028618580b91cd102669ac82bc80d718dc6da40598da20b4a006c05902520bfc180806b004a003404c803907d2051c2c584e908f2056433780270cf206b405580a70142163c85f81a8814f1a5c3cc82710a850286094866f09d201ac02c82ff0602026401c83e908f20564012800d028e009c2c581ad015602840b181a8814304a433780b109d201ac02c82ff0602026401c83e908f20564012800d028e009c2c581ad01423dfc2a280ab09a6111c103854702660d0475880a7150104ce223835904ca10e400540b180b204a41808025001a01ac0a3858b0cf202c2064ceb1001502c6013863122660ad2035c00d0a2201aa053c2e302bd01ae01281290cde0bfc180800d00b2028431a80970072051c169864325be14b429a85470b1609f409680270cf2006c84a913328b601ac10382a9026602c405382630191029e0ff80a702f60cb2053c0a702f70b8c35188112902011a058ca7d014e0b8c73289ba814f18dc2b4406b8602051c0d7817b27ae01ac1a281d28143028431a80970072070c2079098814302642f54059801a0164058400d801a090c050400d81420884094866f0142008c2748299001a07b42a380a90a8a009c14281b1014e0d8402e85130d662a0415284d31d620cfc1e7830a83db11ec31a41b1814202c60138302801b04a405080a9003a0c0417f866f0d2e009c2bb90411a363c3400682e1057902a601380b1059d0286094830105fe009c27480a11f7600e40548f7f07c206c42c582d30c8a31c412081598602056485f91f6836304a417f8301004e02847dd80390a8e13b42a282850ca60c2a0d7c4471952485a054c12905fe0c0401380a11f7600e4276854509d2144ca6286b30a8e0a142d2830a814304a43379501025219bc17f8301042e06bc2a2802509d200e419480a90c1607b428986b30a8e224429682ff060200e41ea820705d6009c28a85a50b72037493992171d1a06c4050827d05b640520f6c50d025219bc17f83011efe18d4154827d0152151401c8217035e182c01282f907c20ca41ea820705d6009c28a86790a8e07cc81c92170362425405041b1a8b2219428b890e835f009c274858b298a07b40d740a982520c0417f866f004e13a4054858b298a06c40f6cf7f055218d2054c12905fe0c0401c8329042e0bac01280270cf202a41a983430a8e00040fb82f90a1a1af436881ec83ef04a40548353068600042a3835105fe0c0401c8329042e0bac012802709d2144c35983cd112207b6103832b051a03540508b9505523fcc0c8909c814307dc17186a30142204431b876906122baa054c21d042e511409482ff060200e419485450cde009434b802709d2150c2a383e107d23b3431a86b304fa0a84154821f0152186c17191a1158e2a0430f83cf1cd102a6359820703da18fc8d08047015223244e587e102e24d242418a8883db193c12781ec843f0cfc17483b0843b085ca22812905fe0c0401c8329040e151433782eb004a1a5c2748163217e151c1f48ecd0c6a1acc150863504fa49cc327861b043a2b2c563868701522af44fb85bd156908763518811043a1dfc3b4830915e22f9c7898c2c843b0b141c981d2842f04a418082ff0d2e13a404a8039042e072c85f83e1043d085e09482ff060219bc013818523ee162c2a6856d0c6a0aa40d8415f8d4608f44088769043904a610b815f0ffa009434b8027045e162c2be8129080208842f285df0bce0892117c21702be15143fe85e50bbe179c0128697004e13a433c85130d7a018c0be84e3266e04a42008225857600e210bc15f0a8a1ff42f285df0d2e009c27486791f76085c7908401044a143421086bd09c64cdc094422589d2087e68d94c50251085e2a3865302be15142748299042e5314142830a843703c4160922911ad085e013805d1c2d057e34b802502be0b6c01384e90cf24fcc7908141042d057e33c850f044a057c849821e82bf00943fe813b02c2057c10d4225804e425210fc7fd0bca1124474421b8d2e19e42748027042e0584337835d0c5e0ad210bd3f303863b0c8048146842304ac100cded0d79078e28a8b3b0b32078a06fd01b01be19ca0fec06d294907b6132835883d74cb452a41e5804a289a0f1c591168d0786364862b1cf50766364920283af4c9452a41d181fa02a435286951462009402381cd03ae295a0e6ca590bae03f405481d9034a1a4c52c8a5514ba294433e8edf10521fc430a81458866002a054c0fd14b202a4526814513c6074452b8fdb13c606940e641d194ba1a1c0d28a5503a2294c31c89ff03b6048c52441d1834a295452e80fd0b2a1afc0ed882b0c7229243f789ff0b8612e46a841458152293407e86c90cea16340a28a57240207420a2c1a514aa29740f08a530b2a29640548a4d0d0e1afc41587ef0b8612e441387c901fa1b240ec8625028a193c3578d7f0892002c52782690c260fd41ee41e1815229342c681a501fa398c4ff81e10c72295c2f7854e83c3163407e8e6313fe051410f40a9834a295405484bf001502a60d28a5514ba) (q (ReplayFast.packedGroup 6 0x76c06240b7804a242a054c021010603b444f80a9016e223433a808d01161b249fb924b129e2524495863712ae48bc1158e6f11e903b605481db0197020c41f40b78106009c06281db113a02dc45687850ed90316010885a815303140f28c5b084a03b405440c5911a109c440887b051a00a444640a98106008447a80a9120602ec51340b781060084046808f113a455444f4083816e24f405b8025120e03144758083025a4cdc4bc863700362722062c0b7011a023c0128907127a2324103820b08ca272205bc021018a032c05b836f011a02440458f95026642ca065c0b7011a024404583af0196048c4a0890d073603ea091c0b701960ebc33a808d0122022c0918929072a42e47cf819f03424a3a091c0b701960ebc046809101160e5c07dd0b902663e7a065c08d012224ac4af895512220e8c98e87830f0a1f74416856324b23cb44a9858f22d6254205bc08d016e163c4498eab019624ac488931d26823caa065c0b70b1e224c429808d011e03ec8a840b7811e18c406580b7011604cc7c040cb910e02dc09980b70c62048c09e808b011e032c7bd83af039207bc7bc814f255a4532065c1470196050a0a3c39b074624aa0a1c911072e2432065c08b011e032a09ec1331282257c045808f1ca23dec1ca80cb1251048e31880b70116023c06b812302862694099813d0a09050e046808f0b321a1c49a90e512a104ce0d08132827b147c9368f448267067c95840b78c62023404790a71dfe02dc046808f02461704852849524b6490489a863f0662424484f8d2d0bea2202091c08d011e25544e18a5521ca03ee343888681970dbc7bc40b7827a1e1c05b80cb0ad60634099809101163ed407d86930a8e050c2a184f523ee49cc7d985c10246270a0a1c091011615ac7da8449006a47dc9398fb30b8221ea07dc0b701160244065856b1ca23e7c3c3818d1e9e04cc7da80fb0a3e112c7d640cb82661e1c05b8631071e3bfc045808f1ca23dec38b808f01163bfc0c68f451f0248ac06585050a3e03ea09ec38f0e2d04ce05b808d0116023c09981cb0ad618c47ad41338f0e16e207dc951134a0e5c49a40ed8c6e23e205bc38f1fd21b2416980b7011a024407d8941136a25fc4c88f6b0fbe18dc3c289cd0a4203b448540fb871e3fa436482d3016e048c07d87c7026625cc31b89ad21060aa49174133811a02442b185950fbe1f743c2882b026624ac4a785211e56136447a8369122104ce04680910ac61f7c3c2808f22aa214a091c08d0122023c4aa89a914aa2a644eb915481f70234047930501f6254c4da9155126d03ee98287d7011a024404785630aca428c4a040cb831a48ac33a86931d5a08a2062d2eb108a022631c80bb1101008601080890a9621ac83080c5215620fa062c0bf0e6a1dac3e580470262212205fc08d011606640234089811223ac010863901762722044c021070e10444c580bf0f0624f41c3808900421b4c046808b011e14841c08383120e0e4c17a867b124a07541b281e7002e31941e5933305423d6a05fc08911820084369808d0122022c39b87dd03323dac4838a73135d02260628021004a241c05f83930b0e0e24044893d010605540968fb901c5031647580210b5e031205fcd47004321ec01080bf1119031631c89c8817f00940468875017e21ac2a3886f0016137c2c893470fb61f4c9348886817f011c048808d1ed61f7c3c280ab8a42214a041d0f70a4101fe29089368043020c366867506c60a8c010836d050202fc1ba80ab110e01fc06580c1818a0302065c10f05ca094a062c8870116023c06580c50c623dba065c8870182022c04786311f05031630786310a090306048808b1f6e3dda05fc47721ce3c44278854e80430a8c0bb86cd0cea0d8c35686a5004215fc23b8c4b017e18fc91d80c500ba0374211892d1cfd02fe31f88b880430d8c046808b004202ac7ae93230c820f22055cb31015602fa010c363011a022c04780211ef204f484e402186c61c6401083ab21ea4dc2010c08d01164dc414584f9004206140608f5c8107020c4e4863911d6048c31b89788107020c11d88c08107020c0128906810726fc07d88eb031e276431d863912f2272404180cb134225b41fa8415110e18cc4c540fb81f611c44c540fb811a022c0cc8731260a148449e40b18c6e18e41138a050d3602c403985e901321552058c6370bd205cc07d840309ca195c31186a310221fd42fc82070162206c3ca877f044e02e40398639140a0e3c09994db1986188c1cd877a8267113463c40fb8162089c05c86390c6e34c4637862323da204440d87950266081c96880fa82671dfc5ce838f18de536c65b40b1844e01cc31c916f044e02e40398637170a252c6288cef071e1a1431184e506ae02c4350865709b233fc4088d010fea1dfc0bf8d090bf20b8464e820714c60ad2094c02517d903ee0128c068163188c35440aba5220f22054c1db1135029e99681d0814307ac5134099809e00342a280a0809f02642c58027009e06aa04cc00d013201641d7409980b21444013858b009e13a41018095028604b42a3800d0cf2073c35e801b130602645a48b770af6188c31b815b1b02503c6614099a2fe3bb422e845f230a19248c44095a42e03ec0d6404f85b6013c0a1819b004e050409d8095013200e4054800d28821b242c581cf09d2) (ReplayFast.packedGroup 6 0xf4a046c8af011a0a3c7c241478c0e468209ec393079103de33b83912495039e07386250501039e07386c90c4a02ec07b8547028e3fea07bc0e705ca009421386c90c4a19dc07b922f04ba1abc1bd813d2496215483e8390827b039c9178eab05ca04f207bc6250d92039c917825d0d5e191c12f844b01ee02ec8cc81930f9903de07b8eab2766039a07bc0e701ee051e12e922e81ef03dc07386250d921abc3339299040e3aac1728025084e02ec9a7805b1e22011c00590290426228481789b081ef02ec2a740e78d92189432780f71d5618940738375028e053c0a386250d92193c2488148829f1b2431280bb23ae0ecc02d4147884e45d423240e78d9209e4073827a8287078c59d8413167d04f6213862502670ebc02d9174825f06e4836412983ae289a070c1b910221da42f693250b45014602880e10aad01466898d170d0e038454c812900a2397c0f04051804a01441038bed170e082c9178d1082533aac02882071a2e038454c858f0b2a16646868d0b0d2613cc86081218c561b2416d81e1004e4e148eb40518242344431280e10d920142090c12918a603840588d151a2e1b2433a8a990c7218dc5c38cfd24062c4c0978bed0242327c3a48d0c825f344c2eb80e10252314c0588d151a2e18dc67e868f15323a5c3b391f11da21354315828121ce1afc2ca8d0c825304a47558d14825306e44088769193e4c9409440e19a2602ec688813d1a2a00945f680e10ea20bbc64f40e1827a345405d8d1101c2089c8b740e1817634440128bed041208340998cf105b6344c09e8d150c3a1a042eb894d065606e440888170ed21fdc31b8cfd01c22c4c64f8d170ef6110430a812f074a10b407d413d8cea04cc05d8d111a26009407f862b022a2fb4678841d06ae052c473861f204504ce05d8eba81f703ec6fe400f801e07f2052c00f0149049e0078ea8822f003c08b4123801e266a087c00f259903ee00786d881db003c36a40df801e1b72066c00f25b1032e2aa800d0aad031e7b18d4a818b0a9437d40c394ce076c55740c18c6e340205fc02520ad02de7438acc813f027c6c740ab974e18e46c740a98d3e20443b49325160e3a1c663409f9d0e2d0a048c6391851023e295901a811b22bc38f829521b9022e97c80de8043003c0db810b27864b2438d92cb25ee1cfc04f82cd03bd005e00b8a911ac6177c0458017802e008409a8ac28043008453786d1002e19e42c492250a51005e2ab802114de005c05d8ac3005a13fc294402180422a446b185df0042022e548863b194a284a010c1d100422ad401280470116006c4fb8135018e2a7a045cacb03a2008455a8025008e0edc1cb808b13ee05c444c8c93207a231418589c710622aaa045c1d1072e2b0c01280470b8e14a2010cacb01fa0084509808b0036472a045c02114260edc31c8ac301760c2a010c025008e008400d8127158500861db830b084a005e05d91be801f00840458811037202a44a080b7011e005c04691e90f021dac01094bd01162044342877527be030c00780cd01223a2474e93a88123023c0108017011a47a43c0819513990236045881100421a8c01288f1011e0234464820728ee024448e8637122902a6010808b2375024601082271239022e04580250efe005c046808f11e64554485408b8efe02aa041c69b01f9005e0108017010605e444940838106022c048801720da0082048c18b19d6189ca3b8d67021e483489a80c1110d022e010808300e6005c53e891d0d0a022c310888681171a7c01040178106204407d8091004a1dfc045847101961dfc010801700e5022e3bf80cb011624cc29088fa81170084039877f05c61b4404583630cc618dc054852112821e2449840a98042242c3c488f881171ccc04580bf1135022e3bf8733011a022c29080c48123204401280a910221dfc3ec80250246081c3b4808d012204f40658133069203b449b89410ac6295209ec02100e6247474b890282471dfc01080a9019601cc368813c8197149448140a98fb21dfc04680910152048c29080ca827b0084a2181330e720a12099c77f070e005e31c801682471f643bf89330a4202a207dc67710221f64399808d0122022c07d86d10176295401288f302460e1c4a08563126e0d8c9fb8e7082470094479846511a21f643b4808d0122081c184863b0cb624c42b2917508ee24da07dc02501db20443bf8521008d032e7b589368153023404880a8818b066444e40a991f63dac4804089801a0c9a00bc5e9011a022c04788d10a42232c14383650a32005c3ff8f79213a42dc0cd92928107020c012872b12ae0084443860d01d9020e0448811004a23d40108e77010502263bf802501d9020e35182e312210086062808300422112041c0890266032a03fc77d268500864468083012202a4012807f0246151c01088b3116e226c45680fb23c90086010885b00fe04ce0ed887a824701fc01280830042048c47a8eaf1135048e054812310d639b443a41238152020c0468091116622a47b580fb8fbe1e14290889c80ff22342a5888d011a024407d87310fae4c1403f8f6b0aca137c2a4898080ff0094054807f120103ee0128083107e02fc43540ed91ea148449540a981522504041883f0152223407680fb0a96270a07dc0a9011a022c4c880fb0f061cdc0cc80b681f702a429080b681db))) (q (ReplayFast.packedGroup 6 0x203c8f88ab706260e4c87c4041800a01341c380430b7e00dc01d8017037220443b48ab7004a017418d8599008233ac6d2909512ca18dc2c48d6e80bb013401b803b002e2adc39186c4809b01a4021803b002e2adc01b8025009a01745d686c50726450202ec0370076005c0dc88110efe2adc171863919ae2d0c17789c12116064414b8382809b02445b1404380f600ec00b8043050a4a541b34043808601ec01b8c4b009a282c31c8ab0809b504402e4043806e062403d804d0076005c02180ab0c7202da03dc04d006e00ec00b8ab70cfe0b8c1c3800d27de02a4103828510d20dac26b904c809b01a4012803b002e01346144069831200da02ed0c70bbe13a42c48f3313c9010e01d809f002d01060a1859912d6333a01dceab006f010401d8037008601745a28c891b6a3644176800b08063ba202ec043008200ec05c809e8087010402180b91561010e02080371b6a010c01b83870da21ce40434043806e416a020c041007a00dc67583b4808300ec01e8285040e33ac73b8b70807b177c6758627269e055201dc025006e30ac05c8c2919d600ec3138154807700946758b63026a18ec6054037804a011c01b85490a96002c01d8c831672362417680e71dd2100c6d2403b806e00ec4f78a3d05da039c1868ab1041600a201dc0370a962a5a01bc0370a8e010201bcaa3156e2abc2da859900160dd4559843308964662018c621001500560dd80cc800b00dc0188015000a1adc35c86b10cea19e433d8263088e02044e3803b04de095c1f380050d720af435b86770d6219d43ad8de71bd637bc00385f505362efa01bc0370b1e19dc01e85230c2100f601e80370b1e08f400a86b70d7219e433d8081092500f60188015000a1adc35c86790cf6111c1318081023e00ec6f580071bce095c6f482c1165500ee33c867b029500de18e8031002a1adc35c86b10ba6040c131815b1a960a12018c31d0cee19d433c80310c7e132c0058e27083a0b6471040318d6e1ac40188e2326be174a018c005002a002c7078e2501f216fc35b86770cf201bc257844f1c42107402b842308fa3c2c1f184c7094e1ef41de81271c3d005600a803b0cf219d401b8dd7001600c46ea844f0086376a018c6770cf2107400a80371bae01bc0028dcf006200f424e805d0a36376c211817329c6057c6ec84ad000a373c3308069074e18d2034c0050d720a3443482b5019a06cc7d7403d806200546e186770cf2107423e80051b9e1adc31f84a707c63bcc6e48b2b057e18c46e64031802a19e433b86b7083a00c401b8dd700de00146e7803b0d62193c24884cf1bb23d8c25980a51ba5005600a8037a6be00ea00ac00b0076163c33b86750cf2005420e803d006e1174229887d1c7a1724a3d83c0806f002c33b8679083a00da00ac00b002a04ac034845d08a618fc71e4069801619e401bc03b0cea010c0bb4015807619d433c8015006e010e2e48556806f19e433a8557000a19e433b86b70062002c01d80371c760f8c28d8d591de6041c6f08df102c63d8c0cb8138806f16fc71e80051c2a03c433b867908fa11ac25692191a661efc1ea88fe802b19dc33c86b7006201a40058457063a132c0218d331c860f542598037002a380201bc037000a386401d86770cf62c243b780a51ec638ba00ac0051c3211f400a94d28087001470c803b0cee19e41f1851b1ab23bcc6f181071be638047b181970bb238ba01dc6790cee00ec33a8179030a107201dc179015a05fc01d831d0cf219dc33a800b099621f422f804301de063403d86f50eca1f54695832115890636002863f1c3900ee33a8679007606162658556807719d433c8557030a00ec25a92ad1c6500ee0c284d1000a384c00580690d6e19dc33a86630c7e38e401d80a51c52038c0e485731bf63af4719855b002e188c5584185801618fc09540ad82fe05e4056863f1c9102b60028e1b001619dc33c845908be38fc71b840507c210746f28ef308fa02b4701417f8cea19e42a9817f02f212e433b86750cf20d34214800b063a132c20e8dd51ba20f7c0c292f9031a0b646ee418d869a001435b865f0d6219e433d826508920a144ba80351c9a3f5ca60418585c606e43d8846682ff05e433a86790aa614d42ab86770cf2132c005841d007a18fc6ee417b889e002a0bcc6b70d6219d433c85d30aad05de7188e3508ae37520afc2c102be372a0b9c00529de03e46e741639bfe38020afc2591ba104e60028e151c5638b46f0412b80f204e401ec03d10b2375a01ec45108b23752002d4f30cc254040028eb50079001601e810102c61adc33b86b90d6219d433c867b04d204ac0af800502e608420afc31d0b623f2c1a6412b8cbe19948ef403d8cea005c0b182e5025605dc01e412b84c209ac0bc403d8cf20b9c33a82db0d6e19dc33086b90d6219ec0bd803b05c6073c0718277007a225c9cf820102564f1467d8fb902be07b20bdce0504ba389a0bbc2e502c6081c0bc92f905c609ac3238e471bba05dc00541798d6e19dc33c82771ba2192c712800b08ba115c7108e23083a4ab420284a682ef4d2c906845d1c71058e12882e502c60ebc03a8e1e82e71adc35c8fcc82c7094412a86751c4e0b8c00b415f8af6387a0adc447104a3ada0a7c9a3029e13f40e24159872e0c7a0aac5df0c060864423818a829f0b8c6fb4149804a) (q (ReplayFast.packedGroup 6 0xe41039481025a19641fa80a3044201dc99b800b08061da49928305101e47c434d8b0507f2029c055809f007a0042053c207070e215c15984771e4e031204fc69b0156027c00881db193d01de2c4938d10c100e603982db044e1a6c01c807702a2032a01cc07305b6328c06c809d060a089c2f4869b0072029c006888880730b6c15b8ca30146002c26580ab084a07ec38e82ab089602d405784470aea038c75880391eda154c390815d01ed01de06c809d060a01cc16d8ca3056e089c051800b037220443b4832b051a1a6c12c826f01e2161426580ab084a07ec38e82ab089602d4057857501c600e47b6855302120574a6680f7025a1444a4082f100ee24ec10680d50582086c76a83fb01f503de277850b10f2352a078c22700e6038634d80ca81b301cc3298226818b00c418281b9101e47c440887690252532407040a7813a0c14113869b014e239c24982c5072e03f2053c09d044e06e44088769014d01ce062807307da0b941b582e3027a1dea068c5710061033ea228030819b1a0c19240c58c72285434d80fd004a18e406682e3018a1bc45ae40c58c7203340dc80c50ed20bbc9928043140103362f48040818b17a440881b90081030e40791f11ea503061ff800a80ff01fc79c4085888e02144c684aa800b00141c540bf800a083a015c005005502de00287a8815b001469c40ab800a0d2a054c00521e10246002920281130014850405b800a19ca01ed4c9007715fc018401b8082177c65280410c4e010402d869b007a006c012808903163e9c7fb820723420fd405d803b0d4200c4408880f0f9247c4048403b807603da048c613153253248774089a3423fdc248917480b70104232803d00b615bc1118e8e80b719b4020403d808233ac0208627007a177c232934f026500f6020803d008202ec34d801b031649cc2328207004a022402d8091008d016e0c584b90c4e1b4484685231e6a3e9402d858f00621aec21d40919cee4402044c465040e02ec5138abf101a2952020c005008202c405c81150c6e089c31c8a0480bb001408a4041808201365628a410b5629aa020d06100ba01040268073012220443b480890712283c31d8a8d0b1a027e0029094811327144d18616809b01340398ac4809b027c044803100e6010402e926110221da43bf80a91d2e151402685a1023901365d7804d19a102a60398a40813f01cc520807300ba010404480310122203c8f88811013e0296a648ac4813f1da474b877f1b762ee40268a548123498453c408980e62b14044880f24c1022634d80fd14823fbc5624087800a4202034c50702ad010602e800b00d201040448285040e01cc0438285040e01cc93088110ed2024448b8e97191a31cc63f84bf08e23cd40184091850a081c73b8afc81130104039806900ba41845628ab90dce00c41c3847100e627145c8926110221da43e4861727f600c4002857f2129021e73b8c94808301cc562806900e619fc350880f23e2010455c4069800a41e40344081800a41e2034c0050da60e1c02e80730016104435e81d50b0a0024018820700d219fc0408b331f862c9a040c0050da60e1c35e8009040e104402e8073122e39dc63f406996aa36840678d8280bb41840398bd7001630e461a862128062f92020c00507121b44a649425006100ee35985df01b23fdca088d7f08ee03440fa8039030e3ebc2fb91b2806300ec53380310c6e010201bc6cd07121c22018c031006e22ec544403b80ba00ec018802501ce30a202ec005006200dc02e86c9240600ec05f405d807618e40128b6280772adc0408a0b007618ec544403b8102282c018803b05fa0744020820b0a020b2c265862b275901060208030807700c4034803b156228f42ef805d0c524d3a040c037006202042c58e62810300c401b92eb156e017401d8a3c80d3001401880370c7218dc50581d915110176176839b155e2a5c02e87750f22209c88f923507761b8c7a182c10b36048ca15810b115501761cd80370ed21dfc74b820700ba0eec14e8a0b071e536c0e8405d8f1e47c4704403b9d5600c655b803b006e017400d8081266200c46d9405d800a017401d82270bd200dc058811506cd017601d805d00d2021c5c4801916f9021e01d81b9006e006c31c808190221da402e8d1d004a335c614807ba64a0bbc0214069806e01a4035c0050b160e3c87880ca80d301a40358025007606e440887c90ed200dc5f0814f198d01ae0348ceb0e52335a034cceb00d60094034406b806e00ec0dc88110ed24cb4096933700ba00ec00c80c11a3901a6675803b05c6017401b8c2917de1b1c82b405d80ba2ac431c8a0b00d2009401d807300ba00dc82b802500d501a601d807305c601740128ab7006e01a4103908b0c6e32ec035c08903b901a600282d7006e00ec039836b071222fc15a80c52129017600d8036809b0a5ca63403b807635e40358ceb076a00ee01b803b003636d201dc005006e1634a2f8cd9156e347c1cb80370c722edc2e38025185500de01b8017007601060738ab0807718e40128047006e00ec0148016806f010405c80370372027440d803b14ce27bc0d2822d156d010e40d879510221dfc9a1855f21bd010601d80bb156100ee4f780c3006f010402680370076010c5d9863b1aea18e46d789ab07e101360168036808700dc01d80170372) (ReplayFast.packedGroup 6 0x40149b190070082016473992092015020e01e80818896401a03ec063010e009405d80190fd901ee0e38b9680ef3e5c8b0829b21d101c67818041236d00ae01580d080d3000c30d86c90a8e039c034832b00c60094904806b00e22a9c5628b77008e29ac55c82ed0b320ce48179435046650b2038c00915522b2455d8b2906560b4c3d59327104e1da45158e9d142101a6755806880d70dd4882406981ce29040048eab1485019652080091485018e2a5800280c301348d2400b885a002a02dc4310015016622a800a809f114c005404d88ae002a021c4610015010622c800a807b1144005403588be002a018c573006100be23b8030805b1604018402b8afa00c200ec081055d006e2ef814680330a8c00140178bd20c82006c62b0007000c00b40098c3e002a001c04d0006006c14290fd0006003400480191cd1006e00d8019804a0064001800d21ae013200dc01b0082006c00c8003004a017c00e80250036006458482ff03f2018c0ba94370d2e016a00ec01b009a007441b9436803b06e400c801c8037189c8d0804d0bfa006c313909b04324de4a088f6d016e50da00cc003005e0a14111802d00560134001802f050a088c006800900360b8c1108207004a182c210815317e600645f2402d801a0024001802f050a088c026801b037220443b4869b0132088410a8207004a00c41fe802d0b0600d40be812d061e2bac6118043187100b6026801b037200340048003005e0a14111803110321fbc408876900161a6c04c8207004a0d3c0948f41005a360a01ac003005e0a141108215009a00942c18349007a18d40f680350b2500be34d801b019633ac17184190057002456240038036000c34b9437009a162c05480030cd2006c34b80590056352c00d80590cce17243728477083500ae35a8059099625dc2c783ad006205b4004800b003606e440787d100ca00bc32b8dad24d236fa001c04d009e1424026801b0d3601ac026801b00b2013c20b840f004a05b40158b0900c23db402d85d500d206040188065009a016420b801b0056103c012816d161201840348f6d00b611240c0804d027601642078417003650dc4748161000616e2032c16d009a006c0dc880f0b1600242a280a9005e019467380cd1b59018602c816d009a006c171858b0012025c04988e510ba191c31f8070809f0164026801b0b160184027883709d21a5c0a0813b271a01a601585ac80c350dc02680590036162c03484cb1e4e018403e80b303462184a6280c71a9600cc12282ff0cd204fa039c4eb006101a69ff805880cb05b400d81b9101e47c4006802500122fcc6118c3918c62f9202cc04d003606e402c804f02da007202cc04d0b1650dc0549437071e05b4427802f8036002c1c786b50372203c3e888170f5e0b8c032806900e610cc895803100b20fd401784b908c5016635a804d09d6016401740738036003401280091a4a027c61a4069801a00940048c2300d22eba032c04d0036002c00486b50372203c3e888170f5e0b8c6688ce3225600c4275802f097247841fa80599a3617240ce81be805f006c0dc880f23e2003434d905f19d10076004800d003a01dc4278073171900b600d81b90012030c6b8401d80120522006c04d281600bc018804d09d60074016801b037220443bf836b004a1a6c006847302ce44fc873841702de1d2c0e585bb103e07041c99427008d003602c800d188900be01780598312006a017c01b005a06e440791f10012029455c401d80360dac006804d004a00240178097003a024c44788e304622394172808c805b00b400d400d80360134006802500c9013602c8ceb0099016602c800914d62b1452b8397058a010202cc883009a020400480591535013600d81b910221da40268207013a4c94041404d88ca002454d807b0012013402c8087110501ee02c816500f5027e0dc88110ed24c9440d879505c606d203dc009013a06e440d879510221da45078ac514ae3534992829d268501de0048b7e80e720443b4807a80d3002468c8d0519a101660048025138a268c04e4043837220443ec80090b42494c0b88be4807b0a9c1c782848073246401840098c6e0022008cd1b006100260088009007201cc01e838f009e01646848cff06921d14681403d817200e41428207037220443ec800900e600340088a6108e200c4012803d17be2c0c6618cb929021684208806924a500f601880b9037220443ec800900e6003401c80431826302423a8ae0802300f40088039198500f600883b720f600e400485e90d3601cc04c84fb007a0bbc021818f12fa35cc341812f1b0a49c440785d70ea2012c370820909c204440768711026d010e01c80b9050a32b40dc403d802200e40128c12802341ec01c81cd0022009450f4011a6620bbc021908a801301cc00480b100ba02e2004c025037220440048207007a1da401c863700222fac9928c9c802300e400482070372204431b87690022304c9928cc2802300240dc8811040e18dc3b480390d3601dc00c8bde801300f40dc88110f9200e434d800b013e00c481280510012004431b8d6d066a32da004c03d037220443e4800b013e00c48128051004a01cc01c8285071e1dfc3b480090c6e301c6b68159196d027e0398039050a0e3c05680e080ef4c9407e403d8ca601ca01cc073044e06e440882e3013a)))) (q (q (ReplayFast.packedGroup 6 0x11a00bc00d0106005c052801b003e02040c785bf00ea3bb43a79062803f009404684cb13d1005e052801b012a112c00680570cce180400f80c900c6132c00b401fa326462c0208eee8037007c00d80a50896111c031920900ce002c948918100b2462404c80210839007e052844b088e161c03180250036019c08088cd071e02c400c8923012e0a2a00dc6eb00c60294041801b04da3f3c00f8023243e03cc323800b01aa0064057918a8037020c22380790b0e018c052802501ae172408188cd242e01541c78023243e026c05d801b015e41948c8851f01a1026e052906324c6461c04d918081af0254001897681ab45fc0bd9180811b029404640d1a316019c7784097812e25ea066c5910b422afa04bc0990432025a057c0af038e02ca001c7530005006600c82048197048400140c780322ca2014c0290005031607f80028187006418b40bb803210ba05cd265000502de00c88e6816b398c00140b380322dda03ac01900e902c600c853a815f00644b040ad803251fa055c01928f102a68448002812b1b2c00140938d4e000a045c6930005022600c8a6480a30064028408380320eba03bc01914d501ce00c8a6880c30064536405b803228ca02bc6af0005013e00c8a00806b17cc049400f8016003c7ff8061206a00d412b82631fda3f8c16081e9088e001c0758e4f204e4ab49068655165500d6001800f1cfa016c0308057009e40d401b800b06de00d480f874712f6091c6a14061829a000a02dc0030016016c356903480b70184039902700b639f401a854f0152407a039c61b08520184027405b8006016c005826f0d96003c32740618016095c7f682631fc607a40078fff058209bc81a8447000e03ac727844b204d016e001800b1cfa1ab481a804f006a4d8c80f400f801609ac1288fed04ba3f8c0f48269004a01cc37692c1256a003c28a805b1f82049402381bd19260742007c0030032002c1288fed00e61bb4030836f00ee05aca4f8347036640cc80b800f096a1a9c045862d205901de7e080030032002c1288fed04ba3f8c0f480730dda4ad4092901706de0eba039c061001609a473e825d26d63f8a030c00b04d203bc73e405780ae016e29a804e80af002c02b824b1fd9015e7ff8003003239f47e0800b06de3f141d7901680a7027c4f5403180060dbc92487610061012636480028043250c02b824d12f63dfc9f2400b8006006402986cb0a92016c4bb935f232e00840058ea500c2019c8e682052309002e001800b00a6016c36589770042063c2df804920160094314824d12f610749ad847d266e41aca5381b721d212f45718f97088e3bd2010c0030016014c365805b12ee4d7c8cb918f019200f422391a51286008202dc00300a6152402d918f00160124805802501b64d8c8cb405b8006014c2a4800b0092402c01280e7002e036c6a5935f232d014e005895a804318a400b400b8006012401b854b0016016c008400b8006006402991970a9600dc005818f05120514594400b80163bd40778049201600fc27d8021216a04343894021806e012427d800b1dea03bc805803f24da020c835400b80060084029919700de152c01b80492016111c133826d1f2e096c8749161008a044c00081f1290e07a462486fd20d6002c08580de8043000c02991970a9600dc024900b00c2016c223805700ce3f3c7cb80e52042458402281972346033c25b808f24da0514010906a80b7021c0394053800600dc06b854b26be0c8c8d14049804a01242258449006e3932024c025232e01bc0298089231e032422380ab104a099c1368f9704b641ac07290e900ee45840248001036e0b04624805b091e2c02044c53901121c82029c003003200948d28061007a014c412918f0a2214e44f4814b0236163404a86b51d4a01d41d991848113000c35285fb011102ae08c9489006e36f406e8824815300dc9b140a7a562000a04fc09d0032027c54c409d8006039c04e8a9b0c7200a2052c5490005028e1b78002813f076c028401980060dd400c401d9d56000a00cc019003a256a04cc6290005025e36f818280d7112c8cd405f9ce601348034019803201ac90480031d56017a046c06126c60232035c0030c564a02019c033112e277202fc0030c5601aa00cc0030c56000ca05906106da0dd44b886690cce006417283c90df61804289929100be10dc18a408d9de20184046919a812717c4439408f95762b242cc8aa8810f021c8668abe810f1684043408d8086465a043c5951549021607380028107042c389407f8d121b0c2c785a1019d01f6725807f0b1e16840b780ce80e709248d1402f8b1200dc039802f002600bc015c073005500e62c7859500710186030804100b23bd2030c0611df1013e73e90350082409a01bc547000500c60478030803b00740014017802e197200ec5490a960dd4012807d0da6013c7ed86290cce02040a585e31cd600dc08d801c8103020c807404f86ea39542a4854b06ea009403e86d3076e052c041900f010a4014040814d0b92112c80692f5200e12dc0dd806f009e39cc961826d04ce096c0038ff91fba21c4000408182f60202042c54b004a052c1ba807d0a92020c807841d26c616148038087029a0134739808500cd021e2a5837500fa00940a583b70b7e17249048ee5201a39cc00380e903763b842cf40838106) (q (ReplayFast.packedGroup 5 0x744000801f20323c1451d8aad010e22144334005802a00b40068083006e01d40028019003d001600985bf006e021c0028006803f01c48e24019804a02fa002c025019e00ac008819d000a02a200ac037002616fc0018249204200bc2694003800600b401b8025017e00340098083002a01d400c85c1238a007c8db4019a36a470c0208f00802b003402480210c9d004e00980630185004e042803700262aa40318025011229546428da9144e30346d3903f017a4f2c4dc8019105a08b400a40138066018c52a8083006e009455f8a27001a00b40008013025a004412480cd235e471401e80bf236d004e649932d02de1d9c8f8807e800300dc286850926c601a48dc8013238a033428f800120e9004e2dd8d21002500ce03181e500c600cc8478083001a2afc344803f0d12137c0668acf238a470436180590ca220a201fcabf14aa033c0b78851284d00ce0398a55211e163c18284fb157e1a2403e86c3104e20b43b4822d0252028402580f51f0e491451f4031847e3a5a000c031000100b60498000804309a4000400f801e008402c80431cf10086740804d2055007e02c80411e3d006e0008639014627f400080a300b618dc00080a3146e000402480a3018a024451f80010146076c4f0401984721b0200ac5d7002e082410680f50032082c176868b002a01b4037833d0ef21fdc2f98618802b03d400a8016803306ec176868b0b36382441388290ed2200c3bb924d223e045c39f87a4802f175c1cd82ed0d1640bc3718339248a2b3c104820b041a209c11c81b701ea1da4926811705a1000600e80850002009400680b90116521c0b4803305b62d2a000c0850001002e01680b48003006c000854f004a011c01b8021000200340058aa7148201dc55c8599002d002e0068025008e00dc0108001001601940048061011e005a005c00d006e0084000800b15762a940a2801e801700dc00c8037234e002c2cc858b016a31a200cd35f01a6466c00c91888043008405c808b155900865648515028a2b14004801f801a01aa00dc08b0171005e176839b205e50d41e883388017469c003c0ad01550006052844b00c6009400b8007014a16fc000800b008e036c778803f060e04c404e400b800e005c03180a5004a036c833400180c6009400b80070002029406d801700c616fc833844700f246047c99291008a03440cb81b713d603043c54007804a018c00b814b014a00340404001814a112c0128063002e006c0a580a501023ef40008e73200e017c00585c9201a03bc28f84b7008e084c0448a3b021e0412000c447000e099c136825b1fba3fe467280008037124ca7a839b016e) (ReplayFast.packedGroup 3 0x21401480131412013c5068f51188a00e400b40138002011c1768ee910021364005832f004e272c01d80a68013001c0048047000a071c31c85d705da2ab40148a1505b600c4774820713f2328c0654011800201442eb82dd0022000c10584df0016281a008c7f920b9001e0008047000a0bb40068085003a2b1403b80b305ba3d4470486c1040e0b2c41382330ed209d49268447025a27140d3816f10ce0742002c01d010a006c520400380a6000600e80130b7e020c01b800d00060054000882f2412040c90b80110046487c03a8087238a46bc01e91b68003000c0028069006e4d8c2888015001a004c2df808300ea))) (q (ReplayFast.packedGroup 2 0xd4811400f8012001c00190848013000c5604007800e000c0634007801a00042658003014a054422580210a82052c007400580c2000e023800505da001c001807b0002004455040038002001c00280470012014431c8aa1000600a45038f5100162a642ca8016801300240038047000a071c31c85d70d1e) (q (ReplayFast.packedGroup 1 0x11c001820b14220014004839b038e001c001800b00ba102455d400980062b22000c0011539001e0008009000e1074023814b001e027c09881c7001a) (ReplayFast.packedGroup 0 0x128085000600040018ac100360024023800505ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38150 : (runProg 6 (evenMask 217) (s38150,get4 s38150 0) p38150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h84 h93 h100 h108 h117 h119 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2853 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2854 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2855 117) 119) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,Z7126,(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R (R Z4771 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,(R Z5357 u100 100),Z1724,Z1724⟩,⟨(R Z2607 u118 118),Z6382,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4027 u12 12) u76 76),Z7273,(R (R Z165 u12 12) u20 20)⟩,⟨Z1028,(R (R (R Z4847 u12 12) u76 76) u100 100),Z1028,Z1028⟩,⟨Z1928,(R Z5472 u127 127),Z1928,Z1928⟩,⟨(R u57 Z3020 57),Z6746,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4283,Z7555,(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R Z4966 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5600,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3378,Z6851,Z3378,Z3378⟩⟩,⟨⟨Z632,Z4555,(R Z7734 u28 28),Z632⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5233 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z5741,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3593,Z6979,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3875,Z7149,(R u65 Z22 65)⟩,⟨(R u84 Z902 84),(R (R Z4789 u12 12) u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1761 u100 100),Z5383,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2674,(R Z6538 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z269,(R Z4074 u100 100),Z7336,Z269⟩,⟨Z1103,(R (R (R Z4867 u12 12) u76 76) u127 127),Z1103,Z1103⟩,⟨Z1968,(R Z5512 u93 93),Z1968,Z1968⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6771,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4350 u115 115),Z7605,(R u65 Z424 65)⟩,⟨Z1336,(R Z4996 u100 100),Z1336,Z1336⟩,⟨Z2209,Z5632,Z2209,Z2209⟩,⟨Z3428,Z6876,Z3428,Z3428⟩⟩,⟨⟨Z687,Z4615,(R Z7757 u28 28),Z687⟩,⟨Z1565,Z5261,Z1565,Z1565⟩,⟨Z2413,(R Z5778 u127 127),Z2413,Z2413⟩,⟨Z3642,Z7004,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3976 u12 12) u76 76),Z7182,(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R (R Z4807 u12 12) u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1789,(R Z5422 u93 93),Z1789,Z1789⟩,⟨(R u120 (R u119 Z2911 119) 120),Z6646,(R u120 (R u119 Z2911 119) 120),(R u120 (R u119 Z2911 119) 120)⟩⟩,⟨⟨Z298,Z4115,Z7375,Z298⟩,⟨(R u7 Z1135 7),(R (R (R Z4889 u12 12) u76 76) u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,(R Z5540 u93 93),Z2048,Z2048⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z6808 u28 28),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z484,(R (R Z4419 u93 93) u127 127),(R Z7646 u28 28),Z484⟩,⟨Z1369,Z5029,Z1369,Z1369⟩,⟨Z2235,(R Z5670 u100 100),Z2235,Z2235⟩,⟨Z3472,Z6901,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),(R Z4670 u127 127),Z7788,(R u7 Z720 7)⟩,⟨Z1637,(R Z5302 u127 127),Z1637,Z1637⟩,⟨(R u16 Z2463 16),(R Z5862 u127 127),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3691,Z7048,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4002 u12 12) u76 76) u100 100),Z7243,(R u65 Z70 65)⟩,⟨(R u84 Z1009 84),(R (R Z4827 u12 12) u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1837,(R Z5443 u100 100),Z1837,Z1837⟩,⟨(R u121 Z2951 121),Z6725,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4226,Z7520,(R u71 Z327 71)⟩,⟨(R u120 Z1224 120),Z4941,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2097 57),(R (R Z5571 u93 93) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3323,Z6831,Z3323,Z3323⟩⟩,⟨⟨Z535,(R Z4472 u100 100),(R Z7692 u28 28),Z535⟩,⟨Z1392,Z5198,Z1392,Z1392⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z5701 u100 100) u115 115) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3547,Z6924,Z3547,Z3547⟩⟩,⟨⟨(R u16 (R Z780 u12 12) 16),(R (R Z4736 u12 12) u76 76),(R u16 (R Z780 u12 12) 16),(R u16 (R Z780 u12 12) 16)⟩,⟨(R u65 Z1689 65),(R Z5332 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z6074,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3750,Z7089,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3840,(R Z7131 u28 28),(R u1 Z7 1)⟩,⟨Z873,(R (R Z4775 u12 12) u76 76),Z873,Z873⟩,⟨Z1735,Z5364,Z1735,Z1735⟩,⟨(R Z2612 u118 118),Z6422,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z194,(R (R (R Z4032 u12 12) u76 76) u115 115),Z7281,Z194⟩,⟨(R u117 Z1056 117),(R (R Z4851 u12 12) u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u54 Z1936 54),Z5486,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z3030 57),Z6752,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z387,Z4308,Z7572,Z387⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4972 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2164 108),(R Z5607 u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3385,Z6857,Z3385,Z3385⟩⟩,⟨⟨(R Z649 u93 93),Z4564,(R Z7739 u28 28),(R Z649 u93 93)⟩,⟨(R u126 Z1542 126),Z5239,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2391 126),Z5753,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3610,Z6985,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3883,Z7155,(R u65 Z26 65)⟩,⟨(R u84 Z906 84),(R (R Z4793 u12 12) u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1765,Z5391,Z1765,Z1765⟩,⟨(R u84 Z2707 84),Z6570,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z286,Z4083,Z7341,Z286⟩,⟨Z1108,(R (R (R Z4871 u12 12) u76 76) u115 115),Z1108,Z1108⟩,⟨(R Z1975 u118 118),(R (R Z5516 u93 93) u115 115),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u108 Z3114 108),Z6777,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4367 u127 127),Z7610,(R u65 Z431 65)⟩,⟨Z1340,(R Z5007 u115 115),Z1340,Z1340⟩,⟨(R u108 Z2217 108),(R Z5642 u127 127),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3445,Z6887,Z3445,Z3445⟩⟩,⟨⟨(R Z700 u80 80),Z4623,Z7769,(R Z700 u80 80)⟩,⟨Z1578,Z5270,Z1578,Z1578⟩,⟨Z2423,(R Z5801 u127 127),Z2423,Z2423⟩,⟨Z3649,Z7011,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3986 u12 12) u76 76),Z7212,(R u1 Z42 1)⟩,⟨(R u84 Z997 84),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R Z5426 u93 93) u115 115),(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R (R Z1814 u100 100) u103 103) u115 115)⟩,⟨(R u120 Z2921 120),Z6702,(R u120 Z2921 120),(R u120 Z2921 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4190,Z7383,(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z4897 u12 12) u76 76) u115 115) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u56 56),(R Z5544 u93 93),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6812,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4427,Z7660,(R Z488 u76 76)⟩,⟨Z1374,Z5036,Z1374,Z1374⟩,⟨(R u108 Z2274 108),(R Z5674 u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3500,(R Z6907 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z745 71),Z4687,Z7798,(R u71 Z745 71)⟩,⟨(R Z1653 u80 80),(R Z5313 u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u108 Z2485 108),Z5974,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3708,Z7055,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4010 u12 12) u76 76),(R Z7251 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z4831 u12 12) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1844 u44 44),(R Z5448 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u121 Z2956 121),Z6732,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4246,(R Z7526 u28 28),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u120 Z1228 120),Z4945,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2112 121),(R (R Z5579 u93 93) u115 115),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3339,Z6836,Z3339,Z3339⟩⟩,⟨⟨(R Z543 u76 76),(R Z4492 u100 100),Z7705,(R Z543 u76 76)⟩,⟨Z1424,(R Z5207 u127 127),Z1424,Z1424⟩,⟨Z2330,(R Z5712 u115 115),Z2330,Z2330⟩,⟨Z3564,(R Z6949 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4740 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5340 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6118,Z2560,Z2560⟩,⟨Z3758,Z7100,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,Z7137,(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R (R (R Z4779 u12 12) u76 76) u115 115),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1744,Z5371,Z1744,Z1744⟩,⟨Z2629,Z6498,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4046 u12 12) u76 76) u127 127),Z7308,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R Z4857 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1951,(R Z5493 u127 127),Z1951,Z1951⟩,⟨(R u57 Z3034 57),Z6757,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4319,(R Z7588 u28 28),(R u1 Z396 1)⟩,⟨Z1316,Z4980,Z1316,Z1316⟩,⟨(R u108 Z2177 108),Z5611,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3412,Z6863,Z3412,Z3412⟩⟩,⟨⟨(R u16 Z653 16),(R Z4587 u127 127),(R Z7745 u28 28),(R u16 Z653 16)⟩,⟨(R Z1547 u93 93),(R Z5246 u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2402,Z5766,Z2402,Z2402⟩,⟨Z3615,(R Z6993 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3915,Z7161,(R u65 Z30 65)⟩,⟨Z915,(R (R (R Z4799 u12 12) u76 76) u93 93),Z915,Z915⟩,⟨Z1771,Z5401,Z1771,Z1771⟩,⟨(R u119 (R u117 Z2761 117) 119),Z6602,(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩⟩,⟨⟨Z290,Z4090,(R Z7355 u28 28),Z290⟩,⟨Z1116,(R (R Z4877 u12 12) u76 76),Z1116,Z1116⟩,⟨(R u7 Z1986 7),(R (R Z5525 u93 93) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3200 126),(R Z6796 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z459,(R Z4379 u93 93),Z7618,Z459⟩,⟨Z1358,Z5014,Z1358,Z1358⟩,⟨(R u108 Z2222 108),(R Z5653 u100 100),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3451,(R Z6891 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z704 u80 80),Z4644,Z7774,(R Z704 u80 80)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5283,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2434,(R Z5822 u127 127),Z2434,Z2434⟩,⟨Z3658,Z7020,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z3994 u12 12) u76 76) u93 93),Z7221,(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),(R (R (R Z4817 u12 12) u76 76) u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1821,Z5432,Z1821,Z1821⟩,⟨(R u57 Z2939 57),Z6717,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4199 u93 93),(R Z7491 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4931,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u120 Z2076 120),(R Z5553 u93 93),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6818,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z492 u76 76),Z4435,Z7671,(R Z492 u76 76)⟩,⟨Z1379,(R Z5042 u115 115),Z1379,Z1379⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5681 u100 100),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3506,Z6912,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z751 71),(R Z4702 u115 115),Z7809,(R u71 Z751 71)⟩,⟨(R Z1657 u80 80),Z5318,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u108 Z2497 108),(R Z5990 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3716,Z7059,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4016 u12 12) u76 76),Z7259,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1897 u53 53),Z5456,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2963 121),Z6737,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4255,Z7533,(R u7 Z340 7)⟩,⟨(R u57 Z1244 57),(R Z4951 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2121 121),(R Z5588 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3353,(R Z6841 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z609,Z4520,Z7710,Z609⟩,⟨(R u84 Z1431 84),Z5214,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2342 u125 125),Z5719,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3570,(R Z6961 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4744 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),Z5345,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2572 54),Z6142,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3763,Z7105,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,Z7143,(R u1 Z18 1)⟩,⟨(R u84 Z894 84),(R (R (R Z4785 u12 12) u76 76) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1757,Z5375,Z1757,Z1757⟩,⟨Z2637,Z6514,Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4056,Z7325,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u54 Z1086 54),(R (R Z4861 u12 12) u76 76),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1957,(R Z5508 u127 127),Z1957,Z1957⟩,⟨(R (R Z3069 u115 115) u127 127),Z6762,(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4338,(R Z7592 u28 28),(R u65 Z415 65)⟩,⟨Z1325,Z4984,Z1325,Z1325⟩,⟨Z2202,Z5619,Z2202,Z2202⟩,⟨Z3422,Z6869,Z3422,Z3422⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4596,(R Z7751 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨Z1558,(R Z5256 u100 100),Z1558,Z1558⟩,⟨Z2407,Z5772,Z2407,Z2407⟩,⟨Z3627,(R Z6999 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3947,Z7175,(R u65 Z34 65)⟩,⟨Z935,(R (R Z4803 u12 12) u76 76),Z935,Z935⟩,⟨Z1779,(R Z5407 u127 127),Z1779,Z1779⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6622,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z294,Z4098,Z7364,Z294⟩,⟨(R Z1126 u118 118),(R (R Z4883 u12 12) u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2030,(R Z5533 u93 93),Z2030,Z2030⟩,⟨(R u126 Z3206 126),Z6803,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z472,(R Z4399 u93 93),(R Z7633 u28 28),Z472⟩,⟨(R Z1363 u28 28),Z5021,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2226,(R (R Z5658 u100 100) u115 115),Z2226,Z2226⟩,⟨Z3458,Z6895,Z3458,Z3458⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4650,Z7780,(R u16 (R u7 Z713 7) 16)⟩,⟨(R u16 Z1614 16),Z5292,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R (R Z2451 u103 103) u127 127),Z5841,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3666,Z7029,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3998 u12 12) u76 76),Z7232,(R u65 Z66 65)⟩,⟨(R u84 Z1005 84),(R (R (R (R Z4821 u12 12) u76 76) u93 93) u115 115),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1828,Z5436,Z1828,Z1828⟩,⟨(R u57 Z2946 57),(R Z6721 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4214,Z7506,(R u71 Z318 71)⟩,⟨(R u84 Z1220 84),Z4937,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2089 57),(R Z5564 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,Z6823,Z3319,Z3319⟩⟩,⟨⟨(R Z518 u12 12),Z4448,Z7680,(R Z518 u12 12)⟩,⟨Z1388,Z5193,Z1388,Z1388⟩,⟨Z2295,(R (R Z5692 u100 100) u127 127),Z2295,Z2295⟩,⟨Z3522,Z6919,Z3522,Z3522⟩⟩,⟨⟨(R u16 Z773 16),(R Z4731 u127 127),Z7824,(R u16 Z773 16)⟩,⟨(R u1 Z1666 1),Z5325,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),Z6006,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3735,Z7063,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4022 u12 12) u76 76),Z7266,Z141⟩,⟨(R u84 Z1021 84),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u117 Z1914 117),(R Z5463 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6741,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4271,Z7547,(R u7 Z344 7)⟩,⟨(R u121 Z1265 121),Z4958,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),(R Z5596 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,(R Z6846 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z621,Z4547,Z7720,Z621⟩,⟨Z1461,(R (R Z5223 u93 93) u100 100),Z1461,Z1461⟩,⟨(R Z2347 u125 125),Z5730,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3577,(R Z6972 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1714,(R Z5351 u127 127),Z1714,Z1714⟩,⟨(R Z2584 u58 58),Z6206,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3787,(R Z7118 u28 28),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R Z7128 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,(R (R Z5358 u100 100) u115 115),Z1726,Z1726⟩,⟨(R Z2608 u118 118),Z6390,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4028 u12 12) u76 76),Z7275,(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1046 u53 53),(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u54 Z1930 54),Z5473,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z3021 57),Z6748,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4291,Z7558,(R u71 Z367 71)⟩,⟨(R Z1282 u93 93),(R Z4968 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5601,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3380,Z6853,Z3380,Z3380⟩⟩,⟨⟨Z638,Z4556,(R Z7735 u28 28),Z638⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5234 u93 93) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),(R Z5742 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3595,Z6980,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3880,Z7150,(R u65 Z23 65)⟩,⟨(R u84 Z903 84),(R (R Z4790 u12 12) u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1762 u100 100),Z5384,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2680,(R Z6542 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z270,(R Z4076 u100 100),Z7337,Z270⟩,⟨Z1104,(R (R Z4868 u12 12) u76 76),Z1104,Z1104⟩,⟨(R Z1971 u118 118),(R Z5513 u93 93),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6772,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4352 u115 115),Z7606,(R u65 Z427 65)⟩,⟨Z1337,(R Z5000 u100 100),Z1337,Z1337⟩,⟨(R Z2210 u44 44),(R Z5637 u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3430,Z6881,Z3430,Z3430⟩⟩,⟨⟨Z695,(R Z4618 u127 127),(R Z7760 u28 28),Z695⟩,⟨Z1566,Z5266,Z1566,Z1566⟩,⟨Z2415,(R (R Z5782 u115 115) u127 127),Z2415,Z2415⟩,⟨Z3644,Z7007,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3982 u12 12) u76 76),Z7183,(R u1 Z39 1)⟩,⟨Z943,(R (R (R Z4808 u12 12) u76 76) u115 115),Z943,Z943⟩,⟨Z1790,(R Z5423 u93 93),Z1790,Z1790⟩,⟨(R u120 (R u119 Z2912 119) 120),Z6654,(R u120 (R u119 Z2912 119) 120),(R u120 (R u119 Z2912 119) 120)⟩⟩,⟨⟨(R u7 Z302 7),Z4116,Z7377,(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R (R Z4892 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R (R Z5541 u93 93) u127 127),Z2052,Z2052⟩,⟨(R (R Z3234 u61 61) u64 64),Z6809,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z485,(R (R Z4420 u93 93) u127 127),(R Z7650 u28 28),Z485⟩,⟨Z1370,Z5030,Z1370,Z1370⟩,⟨Z2241,(R (R Z5671 u100 100) u127 127),Z2241,Z2241⟩,⟨Z3489,Z6904,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),(R Z4671 u127 127),Z7789,(R u7 Z722 7)⟩,⟨Z1641,(R Z5305 u115 115),Z1641,Z1641⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5954,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3692,Z7050,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4003 u12 12) u76 76) u100 100),(R Z7248 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),(R (R Z4828 u12 12) u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1839 u44 44),(R Z5444 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z2952 121),Z6726,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z4230,(R Z7522 u28 28),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R u84 Z1225 84),Z4942,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2099 57),(R (R Z5572 u93 93) u115 115),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,Z6832,Z3326,Z3326⟩⟩,⟨⟨Z538,(R Z4477 u100 100),(R Z7695 u28 28),Z538⟩,⟨Z1393,Z5200,Z1393,Z1393⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5707 u100 100) u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3548,Z6925,Z3548,Z3548⟩⟩,⟨⟨(R u16 Z782 16),(R (R (R Z4737 u12 12) u76 76) u93 93),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u65 Z1692 65),(R Z5333 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z6082,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3754,Z7090,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3841,(R Z7132 u28 28),(R u1 Z11 1)⟩,⟨Z882,(R (R Z4776 u12 12) u76 76),Z882,Z882⟩,⟨Z1736,Z5365,Z1736,Z1736⟩,⟨Z2616,Z6426,Z2616,Z2616⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4042 u12 12) u76 76),Z7284,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z4852 u12 12) u76 76),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z1937,(R Z5487 u127 127),Z1937,Z1937⟩,⟨(R u57 Z3031 57),Z6753,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4311 u127 127),(R Z7578 u28 28),(R u1 Z389 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4973 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2166 108),Z5608,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3386,Z6858,Z3386,Z3386⟩⟩,⟨⟨(R Z650 u93 93),Z4583,(R Z7741 u28 28),(R Z650 u93 93)⟩,⟨(R u126 Z1544 126),Z5240,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2393 126),(R Z5760 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3611,Z6986,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,Z7156,(R u65 Z27 65)⟩,⟨Z908,(R (R (R Z4794 u12 12) u76 76) u115 115),Z908,Z908⟩,⟨Z1767,Z5395,Z1767,Z1767⟩,⟨(R u120 (R u84 Z2710 84) 120),Z6574,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨Z287,Z4086,Z7346,Z287⟩,⟨Z1110,(R (R Z4874 u12 12) u76 76),Z1110,Z1110⟩,⟨(R Z1976 u118 118),(R Z5519 u93 93),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u108 Z3116 108),Z6793,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z436,(R Z4371 u93 93),Z7612,Z436⟩,⟨Z1341,Z5010,Z1341,Z1341⟩,⟨(R u108 Z2219 108),(R Z5645 u115 115),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3446,Z6888,Z3446,Z3446⟩⟩,⟨⟨(R Z701 u80 80),Z4624,Z7770,(R Z701 u80 80)⟩,⟨Z1585,Z5271,Z1585,Z1585⟩,⟨Z2426,Z5805,Z2426,Z2426⟩,⟨Z3651,Z7014,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3988 u12 12) u76 76),(R Z7217 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z998 84),(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u115 115),(R Z5429 u93 93),(R (R (R Z1816 u100 100) u103 103) u115 115),(R (R (R Z1816 u100 100) u103 103) u115 115)⟩,⟨(R u120 Z2923 120),Z6713,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u7 Z308 7),Z4191,Z7385,(R u7 Z308 7)⟩,⟨Z1182,(R (R (R Z4903 u12 12) u76 76) u127 127),Z1182,Z1182⟩,⟨(R u120 Z2070 120),(R Z5545 u93 93),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 Z3302 126),Z6813,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z489 u76 76),Z4428,Z7661,(R Z489 u76 76)⟩,⟨Z1375,(R Z5037 u115 115),Z1375,Z1375⟩,⟨(R u108 Z2280 108),(R (R Z5675 u100 100) u115 115),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3501,Z6909,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),Z4688,Z7800,(R u71 Z746 71)⟩,⟨Z1654,Z5314,Z1654,Z1654⟩,⟨(R u108 Z2486 108),Z5978,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3710,Z7056,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4011 u12 12) u76 76),(R Z7252 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1014 84),(R (R Z4832 u12 12) u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1871,(R (R Z5449 u100 100) u115 115),Z1871,Z1871⟩,⟨(R u121 Z2957 121),Z6734,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4247,(R Z7529 u28 28),(R u7 Z337 7)⟩,⟨Z1235,Z4946,Z1235,Z1235⟩,⟨(R u121 Z2115 121),(R (R (R Z5580 u93 93) u115 115) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3341,Z6837,Z3341,Z3341⟩⟩,⟨⟨(R Z544 u76 76),(R Z4506 u100 100),Z7706,(R Z544 u76 76)⟩,⟨(R u84 Z1425 84),(R Z5208 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2332,Z5715,Z2332,Z2332⟩,⟨Z3566,Z6953,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4741 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),Z5341,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u54 Z2566 54),Z6126,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3759,Z7101,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,Z7138,(R u1 Z15 1)⟩,⟨(R Z888 u20 20),(R (R Z4782 u12 12) u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1746,(R Z5372 u127 127),Z1746,Z1746⟩,⟨Z2633,Z6502,Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4047 u12 12) u76 76) u127 127),Z7313,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u54 Z1080 54),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1952,(R Z5494 u115 115),Z1952,Z1952⟩,⟨(R u121 Z3047 121),Z6758,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4322 u100 100),(R Z7589 u28 28),(R u1 Z398 1)⟩,⟨Z1317,Z4981,Z1317,Z1317⟩,⟨Z2187,(R Z5612 u115 115),Z2187,Z2187⟩,⟨Z3413,Z6864,Z3413,Z3413⟩⟩,⟨⟨(R u16 Z654 16),Z4590,(R Z7746 u28 28),(R u16 Z654 16)⟩,⟨Z1553,(R Z5247 u100 100),Z1553,Z1553⟩,⟨Z2403,(R Z5767 u127 127),Z2403,Z2403⟩,⟨Z3616,(R Z6994 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3923,Z7164,(R u65 Z31 65)⟩,⟨Z917,(R (R Z4800 u12 12) u76 76),Z917,Z917⟩,⟨Z1773,(R Z5402 u127 127),Z1773,Z1773⟩,⟨(R u117 Z2764 117),Z6606,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z291,Z4091,(R Z7356 u28 28),Z291⟩,⟨Z1119,(R (R (R Z4878 u12 12) u76 76) u115 115),Z1119,Z1119⟩,⟨(R u7 Z1990 7),(R (R Z5526 u93 93) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3202 126),Z6798,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z460,(R Z4383 u93 93),Z7620,Z460⟩,⟨Z1359,Z5015,Z1359,Z1359⟩,⟨(R u108 Z2223 108),(R Z5654 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3452,Z6892,Z3452,Z3452⟩⟩,⟨⟨Z705,(R Z4646 u127 127),Z7776,Z705⟩,⟨(R (R Z1604 u87 87) u127 127),Z5285,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2440,(R Z5823 u115 115),Z2440,Z2440⟩,⟨Z3661,Z7022,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z3995 u12 12) u76 76) u93 93),Z7222,(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z4818 u12 12) u76 76) u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1822,Z5433,Z1822,Z1822⟩,⟨(R u57 Z2940 57),Z6718,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4200 u93 93),Z7494,(R u7 Z315 7)⟩,⟨(R Z1206 u56 56),(R Z4932 u115 115),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z5558 u93 93) u127 127),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u126 Z3306 126),Z6820,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z493,Z4439,Z7673,Z493⟩,⟨Z1381,Z5045,Z1381,Z1381⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z5686 u100 100) u127 127),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3517,Z6914,Z3517,Z3517⟩⟩,⟨⟨(R Z754 u80 80),(R Z4704 u115 115),Z7810,(R Z754 u80 80)⟩,⟨(R Z1658 u80 80),Z5319,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2504 u80 80),Z5994,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3719,Z7060,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4018 u12 12) u76 76),Z7262,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1018 84),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1902,Z5458,Z1902,Z1902⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6738 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4259 u93 93),Z7540,(R u7 Z341 7)⟩,⟨(R u57 Z1245 57),(R Z4952 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2123 121),(R Z5590 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3355,(R Z6842 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z615,Z4523,Z7712,Z615⟩,⟨(R u84 Z1435 84),Z5215,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2344 u125 125),(R Z5724 u127 127),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3572,Z6962,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4745 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z5346,Z1706,Z1706⟩,⟨(R u54 Z2573 54),Z6150,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3775,(R Z7108 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,Z7145,(R u65 Z19 65)⟩,⟨Z897,(R (R Z4786 u12 12) u76 76),Z897,Z897⟩,⟨Z1758,Z5376,Z1758,Z1758⟩,⟨Z2666,Z6522,Z2666,Z2666⟩⟩,⟨⟨Z247,Z4059,Z7326,Z247⟩,⟨Z1088,(R (R Z4862 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1961,(R (R Z5509 u93 93) u100 100),Z1961,Z1961⟩,⟨Z3071,Z6766,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),Z4340,(R Z7594 u28 28),(R u65 Z418 65)⟩,⟨Z1326,Z4989,Z1326,Z1326⟩,⟨Z2204,(R Z5624 u127 127),Z2204,Z2204⟩,⟨Z3424,Z6871,Z3424,Z3424⟩⟩,⟨⟨Z683,Z4598,(R Z7752 u28 28),Z683⟩,⟨Z1560,(R (R Z5257 u100 100) u127 127),Z1560,Z1560⟩,⟨Z2409,(R Z5773 u127 127),Z2409,Z2409⟩,⟨Z3632,Z7001,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3973 u12 12) u76 76),(R Z7178 u28 28),Z35⟩,⟨(R Z938 u20 20),(R (R Z4804 u12 12) u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1782,(R (R Z5419 u93 93) u100 100),Z1782,Z1782⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6630,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z295,Z4100,Z7370,Z295⟩,⟨(R Z1127 u118 118),(R (R (R Z4884 u12 12) u76 76) u115 115),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2032,(R Z5534 u93 93),Z2032,Z2032⟩,⟨(R u126 Z3209 126),Z6804,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z473,(R Z4400 u93 93),Z7637,Z473⟩,⟨(R Z1364 u28 28),Z5022,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2232,(R Z5661 u100 100),Z2232,Z2232⟩,⟨Z3469,Z6896,Z3469,Z3469⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4654 u115 115),Z7782,(R u16 (R u7 Z714 7) 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5297 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z5842 u127 127),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3670,Z7037,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3999 u12 12) u76 76),Z7240,(R u65 Z67 65)⟩,⟨(R u84 Z1006 84),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1830,Z5437,Z1830,Z1830⟩,⟨(R u57 Z2947 57),Z6722,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4216,Z7510,(R u71 Z319 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z4938 u93 93),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u57 Z2091 57),(R (R Z5565 u93 93) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3320,Z6824,Z3320,Z3320⟩⟩,⟨⟨Z519,(R Z4452 u115 115),(R Z7688 u28 28),Z519⟩,⟨Z1389,(R Z5194 u93 93),Z1389,Z1389⟩,⟨Z2310,(R (R Z5693 u100 100) u115 115),Z2310,Z2310⟩,⟨Z3524,Z6920,Z3524,Z3524⟩⟩,⟨⟨(R u16 Z774 16),(R Z4732 u127 127),Z7825,(R u16 Z774 16)⟩,⟨(R u1 Z1672 1),(R Z5326 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z6010,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3737,Z7065,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4023 u12 12) u76 76),Z7267,(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1022 84),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1919 u103 103),Z5465,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6742,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4275,Z7549,(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),Z4959,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,(R (R Z5597 u100 100) u127 127),Z2136,Z2136⟩,⟨Z3373,Z6848,Z3373,Z3373⟩⟩,⟨⟨Z623,Z4548,Z7721,Z623⟩,⟨Z1464,(R Z5225 u93 93),Z1464,Z1464⟩,⟨(R u126 Z2377 126),Z5732,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3579,Z6973,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4768 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1715,(R Z5352 u100 100),Z1715,Z1715⟩,⟨Z2589,Z6262,Z2589,Z2589⟩,⟨Z3789,Z7121,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R Z7129 u28 28),(R u1 Z5 1)⟩,⟨Z859,(R (R Z4773 u12 12) u76 76),Z859,Z859⟩,⟨Z1729,(R (R Z5362 u100 100) u127 127),Z1729,Z1729⟩,⟨Z2610,Z6394,Z2610,Z2610⟩⟩,⟨⟨(R u84 Z179 84),(R (R (R Z4030 u12 12) u76 76) u115 115),Z7276,(R u84 Z179 84)⟩,⟨(R Z1047 u53 53),(R (R Z4849 u12 12) u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1931,Z5474,Z1931,Z1931⟩,⟨(R u57 Z3022 57),Z6750,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4306,Z7559,(R u71 Z370 71)⟩,⟨Z1288,(R Z4969 u93 93),Z1288,Z1288⟩,⟨(R (R Z2161 u46 46) u58 58),Z5602,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3382,Z6854,Z3382,Z3382⟩⟩,⟨⟨(R Z646 u93 93),Z4558,(R Z7736 u28 28),(R Z646 u93 93)⟩,⟨(R u126 Z1539 126),Z5236,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2388 126),(R (R Z5746 u115 115) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3596,(R Z6982 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3881,Z7152,(R u65 Z24 65)⟩,⟨(R u84 Z904 84),(R (R Z4791 u12 12) u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1763,(R Z5389 u127 127),Z1763,Z1763⟩,⟨(R u120 Z2703 120),(R Z6550 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z271,Z4078,Z7338,Z271⟩,⟨Z1105,(R (R Z4869 u12 12) u76 76),Z1105,Z1105⟩,⟨(R Z1973 u118 118),(R Z5514 u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u108 Z3105 108),Z6773,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z428 65),Z4363,Z7607,(R u65 Z428 65)⟩,⟨Z1338,(R (R Z5001 u100 100) u127 127),Z1338,Z1338⟩,⟨(R Z2212 u44 44),(R Z5638 u115 115),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3441,Z6884,Z3441,Z3441⟩⟩,⟨⟨Z696,(R Z4619 u127 127),(R Z7761 u28 28),Z696⟩,⟨Z1568,(R Z5267 u127 127),Z1568,Z1568⟩,⟨Z2417,Z5790,Z2417,Z2417⟩,⟨Z3645,Z7009,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3983 u12 12) u76 76),Z7209,(R u1 Z40 1)⟩,⟨(R u84 Z945 84),(R (R Z4811 u12 12) u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1791,(R Z5424 u93 93),Z1791,Z1791⟩,⟨(R u120 (R u119 Z2913 119) 120),Z6666,(R u120 (R u119 Z2913 119) 120),(R u120 (R u119 Z2913 119) 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4118 u127 127),Z7378,(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2053 u56 56),(R Z5542 u93 93),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),Z6810,(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z486,(R Z4422 u100 100),Z7654,Z486⟩,⟨Z1372,Z5034,Z1372,Z1372⟩,⟨(R u108 Z2269 108),(R Z5672 u100 100),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3491,Z6905,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z723 7),(R Z4672 u127 127),Z7794,(R u7 Z723 7)⟩,⟨Z1643,(R (R Z5306 u115 115) u127 127),Z1643,Z1643⟩,⟨(R u108 Z2481 108),Z5958,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3696,Z7051,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z7249 u28 28),Z87⟩,⟨(R u84 Z1011 84),(R (R Z4829 u12 12) u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1840 u44 44),(R Z5446 u100 100),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u121 Z2953 121),Z6729,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z334,Z4232,(R Z7524 u28 28),Z334⟩,⟨(R u120 (R u84 Z1226 84) 120),Z4943,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u57 Z2100 57),(R Z5575 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3333,Z6833,Z3333,Z3333⟩⟩,⟨⟨(R Z540 u76 76),(R Z4480 u100 100),Z7699,(R Z540 u76 76)⟩,⟨Z1421,Z5201,Z1421,Z1421⟩,⟨(R (R Z2320 u46 46) u61 61),Z5710,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3550,Z6926,Z3550,Z3550⟩⟩,⟨⟨(R u16 (R Z783 u12 12) 16),(R (R Z4738 u12 12) u76 76),(R u16 (R Z783 u12 12) 16),(R u16 (R Z783 u12 12) 16)⟩,⟨(R u65 Z1694 65),(R Z5334 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6090,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3756,Z7092,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R Z7134 u28 28),(R u1 Z12 1)⟩,⟨Z884,(R (R Z4777 u12 12) u76 76),Z884,Z884⟩,⟨Z1738,Z5366,Z1738,Z1738⟩,⟨Z2621,Z6470,Z2621,Z2621⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4043 u12 12) u76 76),Z7285,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R (R Z4853 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u54 Z1940 54),Z5488,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3032 57),(R Z6754 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4315 u93 93),Z7581,(R u1 Z392 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4977 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2173 108),Z5609,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3388,Z6860,Z3388,Z3388⟩⟩,⟨⟨(R Z651 u93 93),Z4584,(R Z7742 u28 28),(R Z651 u93 93)⟩,⟨(R u126 Z1545 126),Z5241,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2394 126),Z5761,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3613,Z6990,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,Z7158,(R u65 Z28 65)⟩,⟨Z909,(R (R Z4797 u12 12) u76 76),Z909,Z909⟩,⟨Z1768,(R Z5396 u127 127),Z1768,Z1768⟩,⟨(R u119 (R u117 Z2757 117) 119),Z6578,(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩⟩,⟨⟨Z288,Z4087,Z7347,Z288⟩,⟨Z1113,(R (R (R Z4875 u12 12) u76 76) u127 127),Z1113,Z1113⟩,⟨(R u7 Z1981 7),(R (R Z5521 u93 93) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u108 Z3117 108),Z6794,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z440,(R Z4372 u93 93),Z7613,Z440⟩,⟨Z1352,(R Z5011 u127 127),Z1352,Z1352⟩,⟨(R u108 Z2220 108),(R (R Z5646 u115 115) u127 127),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3447,Z6889,Z3447,Z3447⟩⟩,⟨⟨(R Z702 u80 80),Z4627,Z7771,(R Z702 u80 80)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5277,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2428,(R Z5806 u127 127),Z2428,Z2428⟩,⟨Z3654,Z7016,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3990 u12 12) u76 76),Z7219,(R u1 Z44 1)⟩,⟨(R u84 Z999 84),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1817 u103 103) u115 115),(R (R Z5430 u93 93) u127 127),(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,⟨(R u120 Z2924 120),Z6714,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4196,Z7386,(R u7 Z309 7)⟩,⟨Z1184,Z4929,Z1184,Z1184⟩,⟨Z2071,(R (R Z5550 u93 93) u127 127),Z2071,Z2071⟩,⟨(R u126 Z3303 126),Z6815,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4429,Z7667,(R Z490 u76 76)⟩,⟨Z1377,Z5040,Z1377,Z1377⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z5679 u100 100) u127 127),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3503,Z6910,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z748 71),(R Z4691 u127 127),Z7801,(R u71 Z748 71)⟩,⟨(R Z1655 u80 80),(R Z5315 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2488,Z5982,Z2488,Z2488⟩,⟨Z3713,Z7057,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4014 u12 12) u76 76),(R Z7254 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1015 84),(R (R (R Z4833 u12 12) u76 76) u115 115),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1893,(R (R Z5453 u100 100) u127 127),Z1893,Z1893⟩,⟨(R u121 Z2961 121),Z6735,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4248,Z7531,(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),(R Z4947 u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),(R (R Z5586 u93 93) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,(R Z6839 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z545,(R Z4507 u100 100),Z7707,Z545⟩,⟨Z1427,Z5209,Z1427,Z1427⟩,⟨Z2336,(R Z5716 u127 127),Z2336,Z2336⟩,⟨Z3568,Z6957,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4742 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),Z5342,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u54 Z2567 54),(R Z6130 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3760,Z7102,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,Z7139,(R u1 Z16 1)⟩,⟨(R u84 Z891 84),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1755,Z5373,Z1755,Z1755⟩,⟨(R Z2634 u55 55),Z6506,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4048 u12 12) u76 76) u127 127),Z7314,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R Z4859 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1954,(R Z5498 u127 127),Z1954,Z1954⟩,⟨(R u121 Z3048 121),Z6759,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4327,(R Z7590 u28 28),(R u1 Z401 1)⟩,⟨Z1320,Z4982,Z1320,Z1320⟩,⟨Z2189,Z5615,Z2189,Z2189⟩,⟨Z3415,Z6866,Z3415,Z3415⟩⟩,⟨⟨Z657,Z4592,(R Z7748 u28 28),Z657⟩,⟨Z1554,(R Z5249 u100 100),Z1554,Z1554⟩,⟨Z2404,Z5768,Z2404,Z2404⟩,⟨Z3619,(R Z6995 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3927 u100 100),Z7165,(R u65 Z32 65)⟩,⟨Z928,(R (R (R Z4801 u12 12) u76 76) u100 100),Z928,Z928⟩,⟨Z1776,(R Z5403 u115 115),Z1776,Z1776⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6610,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z292,Z4094,(R Z7357 u28 28),Z292⟩,⟨(R Z1124 u118 118),(R (R Z4881 u12 12) u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1992 7),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3203 126),Z6799,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4387 u93 93),Z7621,(R Z461 u12 12)⟩,⟨Z1360,Z5019,Z1360,Z1360⟩,⟨(R u108 Z2224 108),(R Z5656 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3454,Z6893,Z3454,Z3454⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4647 u127 127),Z7777,(R u16 (R u7 Z707 7) 16)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5286,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2448 u103 103) u127 127),Z5826,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3663,Z7024,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z3996 u12 12) u76 76) u93 93),Z7224,(R u65 Z64 65)⟩,⟨(R u84 Z1003 84),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1824,Z5434,Z1824,Z1824⟩,⟨(R u57 Z2941 57),Z6719,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4208 u100 100),Z7495,(R u7 Z316 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z4935,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2083,(R Z5559 u93 93),Z2083,Z2083⟩,⟨Z3317,Z6821,Z3317,Z3317⟩⟩,⟨⟨(R Z514 u12 12),Z4443,Z7675,(R Z514 u12 12)⟩,⟨Z1385,(R Z5046 u127 127),Z1385,Z1385⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z5687 u100 100),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3519,Z6915,Z3519,Z3519⟩⟩,⟨⟨(R u16 Z761 16),(R (R Z4708 u115 115) u127 127),Z7815,(R u16 Z761 16)⟩,⟨Z1659,Z5320,Z1659,Z1659⟩,⟨Z2507,Z5998,Z2507,Z2507⟩,⟨Z3722,Z7061,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4019 u12 12) u76 76),Z7263,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1019 84),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u117 Z1903 117),(R Z5459 u115 115),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6739,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4263,Z7541,(R u16 (R u7 Z342 7) 16)⟩,⟨(R u57 Z1248 57),Z4953,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),(R Z5591 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3357,(R Z6843 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z618,Z4528,Z7713,Z618⟩,⟨(R u84 Z1438 84),(R Z5221 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2345 u125 125),Z5725,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3574,Z6964,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4746 u12 12) u76 76) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5347 u115 115),Z1712,Z1712⟩,⟨Z2576,Z6162,Z2576,Z2576⟩,⟨Z3776,Z7111,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,Z7146,(R u65 Z20 65)⟩,⟨Z899,(R (R (R Z4787 u12 12) u76 76) u100 100),Z899,Z899⟩,⟨(R Z1759 u100 100),(R Z5381 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2668,Z6526,Z2668,Z2668⟩⟩,⟨⟨Z267,(R Z4067 u93 93),(R Z7333 u28 28),Z267⟩,⟨(R u54 Z1089 54),(R (R (R Z4863 u12 12) u76 76) u115 115),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1963,(R Z5510 u93 93),Z1963,Z1963⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6769 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4347,(R Z7595 u28 28),(R u65 Z421 65)⟩,⟨Z1328,(R Z4990 u127 127),Z1328,Z1328⟩,⟨Z2206,Z5626,Z2206,Z2206⟩,⟨Z3425,Z6872,Z3425,Z3425⟩⟩,⟨⟨Z684,(R Z4602 u115 115),(R Z7754 u28 28),Z684⟩,⟨Z1562,Z5258,Z1562,Z1562⟩,⟨Z2411,(R Z5774 u115 115),Z2411,Z2411⟩,⟨Z3633,Z7002,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3974 u12 12) u76 76),Z7180,(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R (R Z4805 u12 12) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1787,(R Z5420 u93 93),Z1787,Z1787⟩,⟨(R u120 (R u119 Z2909 119) 120),Z6634,(R u120 (R u119 Z2909 119) 120),(R u120 (R u119 Z2909 119) 120)⟩⟩,⟨⟨Z296,(R Z4102 u115 115),Z7371,Z296⟩,⟨(R Z1128 u118 118),(R (R Z4887 u12 12) u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2035,(R Z5535 u93 93),Z2035,Z2035⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6806,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z476,(R Z4415 u93 93),Z7641,Z476⟩,⟨(R Z1365 u28 28),Z5023,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2233,(R (R Z5662 u100 100) u127 127),Z2233,Z2233⟩,⟨Z3470,Z6898,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),Z4666,Z7784,(R u7 Z716 7)⟩,⟨Z1633,(R Z5298 u115 115),Z1633,Z1633⟩,⟨(R (R Z2453 u103 103) u127 127),(R (R Z5846 u115 115) u127 127),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3689,(R Z7043 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4000 u12 12) u76 76),Z7241,(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1831,(R Z5438 u115 115),Z1831,Z1831⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6723,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4218,(R Z7512 u28 28),(R u71 Z320 71)⟩,⟨Z1222,Z4939,Z1222,Z1222⟩,⟨(R u57 Z2093 57),(R Z5566 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3321,Z6827,Z3321,Z3321⟩⟩,⟨⟨Z531,Z4464,(R Z7690 u28 28),Z531⟩,⟨Z1390,Z5195,Z1390,Z1390⟩,⟨Z2313,(R Z5696 u100 100),Z2313,Z2313⟩,⟨Z3545,(R Z6922 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4734 u12 12) u76 76),Z7830,(R u16 Z778 16)⟩,⟨(R u1 Z1678 1),(R Z5327 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2522 57),Z6022,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3739,(R Z7085 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4024 u12 12) u76 76),Z7269,(R Z163 u12 12)⟩,⟨Z1023,(R (R (R Z4843 u12 12) u76 76) u100 100),Z1023,Z1023⟩,⟨Z1924,Z5466,Z1924,Z1924⟩,⟨Z3018,Z6743,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),Z4278,Z7552,(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),Z4960,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2145,Z5598,Z2145,Z2145⟩,⟨Z3375,Z6849,Z3375,Z3375⟩⟩,⟨⟨Z625,(R Z4549 u127 127),Z7725,Z625⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5227 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z5736,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3589,Z6975,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4769 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1717,(R Z5355 u100 100),Z1717,Z1717⟩,⟨Z2596,Z6266,Z2596,Z2596⟩,⟨Z3823,Z7122,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3839,(R Z7130 u28 28),(R u1 Z6 1)⟩,⟨Z864,(R (R Z4774 u12 12) u76 76),Z864,Z864⟩,⟨Z1734,Z5363,Z1734,Z1734⟩,⟨(R Z2611 u118 118),(R Z6410 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4031 u12 12) u76 76) u115 115),Z7278,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1049 u53 53),(R (R Z4850 u12 12) u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u54 Z1934 54),(R Z5480 u127 127),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3029 57),Z6751,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z386 u80 80),Z4307,(R Z7568 u28 28),(R Z386 u80 80)⟩,⟨Z1296,(R Z4971 u93 93),Z1296,Z1296⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5606,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3384,Z6856,Z3384,Z3384⟩⟩,⟨⟨Z647,Z4562,(R Z7738 u28 28),Z647⟩,⟨(R u126 Z1541 126),Z5237,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2390 126),(R Z5752 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3608,Z6984,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3882,Z7153,(R u65 Z25 65)⟩,⟨(R u84 Z905 84),(R (R Z4792 u12 12) u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1764 u100 100),Z5390,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u120 (R u84 Z2705 84) 120),(R Z6562 u28 28),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨Z285,Z4082,Z7340,Z285⟩,⟨Z1107,(R (R Z4870 u12 12) u76 76),Z1107,Z1107⟩,⟨(R Z1974 u118 118),(R Z5515 u93 93),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u108 Z3107 108),Z6774,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4366 u127 127),Z7609,(R u65 Z430 65)⟩,⟨Z1339,Z5006,Z1339,Z1339⟩,⟨(R u108 Z2216 108),Z5641,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3443,Z6885,Z3443,Z3443⟩⟩,⟨⟨(R Z699 u80 80),(R Z4620 u127 127),(R Z7766 u28 28),(R Z699 u80 80)⟩,⟨Z1574,Z5269,Z1574,Z1574⟩,⟨Z2418,Z5796,Z2418,Z2418⟩,⟨Z3647,Z7010,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3984 u12 12) u76 76),Z7210,(R u1 Z41 1)⟩,⟨(R (R Z969 u87 87) u115 115),(R (R (R Z4812 u12 12) u76 76) u127 127),(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5425 u93 93),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u120 (R u119 Z2914 119) 120),Z6682,(R u120 (R u119 Z2914 119) 120),(R u120 (R u119 Z2914 119) 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4120 u127 127),Z7381,(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z4896 u12 12) u76 76) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2054 u56 56),(R Z5543 u93 93),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3237 u55 55) u61 61),Z6811,(R (R Z3237 u55 55) u61 61),(R (R Z3237 u55 55) u61 61)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4423 u100 100),Z7658,(R Z487 u76 76)⟩,⟨Z1373,(R Z5035 u127 127),Z1373,Z1373⟩,⟨(R u108 Z2271 108),(R Z5673 u100 100),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3498,Z6906,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z742 71),Z4686,Z7797,(R u71 Z742 71)⟩,⟨Z1650,(R Z5312 u127 127),Z1650,Z1650⟩,⟨Z2482,Z5962,Z2482,Z2482⟩,⟨Z3707,Z7054,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4006 u12 12) u76 76),(R Z7250 u28 28),Z88⟩,⟨(R u84 Z1012 84),(R (R Z4830 u12 12) u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1843 u44 44),(R Z5447 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u121 Z2955 121),Z6731,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4234 u115 115),(R Z7525 u28 28),(R u7 Z335 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z4944,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u57 Z2102 57),(R (R Z5576 u93 93) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3337,Z6834,Z3337,Z3337⟩⟩,⟨⟨(R Z541 u76 76),(R Z4488 u100 100),Z7703,(R Z541 u76 76)⟩,⟨(R u84 Z1422 84),Z5202,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2323,Z5711,Z2323,Z2323⟩,⟨Z3563,Z6927,Z3563,Z3563⟩⟩,⟨⟨Z811,(R (R (R Z4739 u12 12) u76 76) u100 100),Z811,Z811⟩,⟨(R u65 Z1695 65),(R (R Z5339 u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6114,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3757,(R Z7097 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R Z7135 u28 28),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R (R Z4778 u12 12) u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1743,Z5367,Z1743,Z1743⟩,⟨Z2623,(R Z6494 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4044 u12 12) u76 76),Z7290,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R (R Z4854 u12 12) u76 76) u115 115),Z1077,Z1077⟩,⟨(R u54 Z1943 54),Z5492,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u57 Z3033 57),Z6756,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4316 u93 93),Z7582,(R u1 Z395 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z4978 u93 93) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2175 108),Z5610,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3390,Z6861,Z3390,Z3390⟩⟩,⟨⟨Z652,(R Z4586 u127 127),(R Z7743 u28 28),Z652⟩,⟨(R u126 Z1546 126),Z5245,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,Z5762,Z2401,Z2401⟩,⟨Z3614,(R Z6992 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3895 u12 12) u76 76),Z7160,(R u65 Z29 65)⟩,⟨Z910,(R (R (R Z4798 u12 12) u76 76) u127 127),Z910,Z910⟩,⟨Z1770,Z5397,Z1770,Z1770⟩,⟨(R u119 (R u117 Z2758 117) 119),Z6582,(R u119 (R u117 Z2758 117) 119),(R u119 (R u117 Z2758 117) 119)⟩⟩,⟨⟨Z289,Z4088,(R Z7354 u28 28),Z289⟩,⟨Z1114,(R (R Z4876 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u7 Z1984 7),(R (R Z5524 u93 93) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3119,Z6795,Z3119,Z3119⟩⟩,⟨⟨Z446,(R (R Z4374 u93 93) u100 100),Z7616,Z446⟩,⟨Z1355,Z5012,Z1355,Z1355⟩,⟨(R u108 Z2221 108),(R Z5652 u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3449,Z6890,Z3449,Z3449⟩⟩,⟨⟨Z703,Z4643,Z7773,Z703⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5279,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2431,Z5817,Z2431,Z2431⟩,⟨Z3656,Z7017,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3992 u12 12) u76 76),Z7220,(R u1 Z45 1)⟩,⟨(R u84 Z1000 84),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1819,(R Z5431 u100 100),Z1819,Z1819⟩,⟨(R u120 (R Z2930 u118 118) 120),Z6715,(R u120 (R Z2930 u118 118) 120),(R u120 (R Z2930 u118 118) 120)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4198 u93 93),Z7390,(R u7 Z312 7)⟩,⟨(R Z1203 u20 20),Z4930,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u120 Z2072 120),(R Z5551 u93 93),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6816,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z491,Z4431,Z7668,Z491⟩,⟨Z1378,(R Z5041 u127 127),Z1378,Z1378⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z5680 u100 100),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3505,Z6911,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z749 71),(R Z4692 u127 127),Z7803,(R u71 Z749 71)⟩,⟨(R Z1656 u80 80),Z5317,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u108 Z2491 108),Z5986,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3715,(R Z7058 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4015 u12 12) u76 76),Z7258,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1016 84),(R (R Z4836 u12 12) u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1894 u53 53),Z5454,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2962 121),Z6736,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4250 u127 127),Z7532,(R u16 (R u7 Z339 7) 16)⟩,⟨(R u57 Z1242 57),Z4950,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),(R Z5587 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,(R Z6840 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z599,(R (R Z4510 u100 100) u127 127),Z7709,Z599⟩,⟨(R u84 Z1429 84),(R Z5210 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2339,Z5717,Z2339,Z2339⟩,⟨Z3569,Z6959,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4743 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),Z5344,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2570,Z6138,Z2570,Z2570⟩,⟨Z3762,Z7104,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,Z7140,(R u1 Z17 1)⟩,⟨(R u84 Z892 84),(R (R Z4784 u12 12) u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1756,Z5374,Z1756,Z1756⟩,⟨(R Z2635 u55 55),Z6510,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4054,(R Z7322 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u54 Z1083 54),(R (R Z4860 u12 12) u76 76),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1955,(R (R Z5502 u115 115) u127 127),Z1955,Z1955⟩,⟨(R u121 Z3060 121),Z6761,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4330,(R Z7591 u28 28),(R u1 Z402 1)⟩,⟨Z1322,Z4983,Z1322,Z1322⟩,⟨Z2200,(R Z5616 u127 127),Z2200,Z2200⟩,⟨Z3417,Z6867,Z3417,Z3417⟩⟩,⟨⟨(R u16 Z663 16),Z4594,(R Z7749 u28 28),(R u16 Z663 16)⟩,⟨Z1557,(R Z5252 u100 100),Z1557,Z1557⟩,⟨Z2406,(R Z5769 u115 115),Z2406,Z2406⟩,⟨Z3620,(R Z6996 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3939,Z7170,(R u65 Z33 65)⟩,⟨Z930,(R (R Z4802 u12 12) u76 76),Z930,Z930⟩,⟨Z1777,Z5406,Z1777,Z1777⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6618,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z293,Z4095,(R Z7359 u28 28),Z293⟩,⟨(R Z1125 u118 118),(R (R (R Z4882 u12 12) u76 76) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1995 7),(R Z5532 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3205 126),Z6800,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4391 u93 93),Z7625,(R Z462 u12 12)⟩,⟨Z1361,(R Z5020 u127 127),Z1361,Z1361⟩,⟨(R u108 Z2225 108),(R Z5657 u100 100),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3456,Z6894,Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4648 u127 127),Z7779,(R u16 (R u7 Z710 7) 16)⟩,⟨Z1606,Z5290,Z1606,Z1606⟩,⟨(R Z2449 u103 103),(R Z5827 u127 127),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3665,Z7025,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3997 u12 12) u76 76),Z7231,(R u65 Z65 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1825,Z5435,Z1825,Z1825⟩,⟨(R u57 Z2945 57),Z6720,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4212,(R Z7502 u28 28),(R u7 Z317 7)⟩,⟨(R u84 Z1219 84),(R Z4936 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2086 57),(R Z5560 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,Z6822,Z3318,Z3318⟩⟩,⟨⟨(R Z515 u12 12),Z4447,Z7676,(R Z515 u12 12)⟩,⟨Z1386,(R Z5056 u127 127),Z1386,Z1386⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5691 u100 100),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3521,Z6918,Z3521,Z3521⟩⟩,⟨⟨(R u16 Z772 16),(R Z4730 u127 127),Z7821,(R u16 Z772 16)⟩,⟨(R u1 Z1663 1),Z5321,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6002,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3733,Z7062,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4020 u12 12) u76 76),Z7265,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1020 84),(R (R (R Z4840 u12 12) u76 76) u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u117 Z1905 117),Z5462,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6740,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4266 u100 100),Z7546,(R u16 (R u7 Z343 7) 16)⟩,⟨(R u57 Z1250 57),(R Z4954 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2126 121),(R Z5592 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,(R Z6845 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z620,Z4532,Z7718,Z620⟩,⟨(R Z1443 u76 76),(R Z5222 u93 93),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2346 u125 125),Z5726,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3575,Z6965,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4749 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1713,Z5350,Z1713,Z1713⟩,⟨(R u54 Z2579 54),Z6202,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3780,Z7112,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,Z7147,(R u65 Z21 65)⟩,⟨(R u84 Z901 84),(R (R Z4788 u12 12) u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1760 u100 100),Z5382,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2669,(R Z6534 u28 28),Z2669,Z2669⟩⟩,⟨⟨Z268,Z4071,Z7335,Z268⟩,⟨(R u54 Z1092 54),(R (R Z4866 u12 12) u76 76),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1965,(R Z5511 u93 93),Z1965,Z1965⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6770,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4348,Z7599,(R u65 Z422 65)⟩,⟨Z1331,(R Z4995 u100 100),Z1331,Z1331⟩,⟨Z2207,Z5630,Z2207,Z2207⟩,⟨Z3427,Z6875,Z3427,Z3427⟩⟩,⟨⟨Z686,Z4614,(R Z7756 u28 28),Z686⟩,⟨Z1564,Z5260,Z1564,Z1564⟩,⟨Z2412,Z5777,Z2412,Z2412⟩,⟨Z3641,Z7003,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3975 u12 12) u76 76),Z7181,(R u1 Z37 1)⟩,⟨(R Z941 u20 20),(R (R Z4806 u12 12) u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1788,(R Z5421 u93 93),Z1788,Z1788⟩,⟨(R u120 (R u119 Z2910 119) 120),Z6642,(R u120 (R u119 Z2910 119) 120),(R u120 (R u119 Z2910 119) 120)⟩⟩,⟨⟨Z297,Z4114,Z7372,Z297⟩,⟨(R u7 Z1132 7),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,(R Z5536 u93 93),Z2041,Z2041⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z6807,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z483,(R Z4416 u93 93),(R Z7645 u28 28),Z483⟩,⟨Z1368,(R Z5028 u127 127),Z1368,Z1368⟩,⟨Z2234,(R Z5665 u100 100),Z2234,Z2234⟩,⟨Z3471,Z6899,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),Z4667,Z7785,(R u7 Z719 7)⟩,⟨Z1634,Z5301,Z1634,Z1634⟩,⟨Z2454,(R (R Z5856 u115 115) u127 127),Z2454,Z2454⟩,⟨Z3690,Z7046,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4001 u12 12) u76 76) u100 100),Z7242,(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1834,Z5441,Z1834,Z1834⟩,⟨(R u121 Z2949 121),Z6724,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4220,Z7516,(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),(R Z4940 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2095 57),(R Z5570 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,(R Z6829 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z532,(R Z4467 u127 127),(R Z7691 u28 28),Z532⟩,⟨Z1391,(R Z5196 u100 100),Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5697 u100 100) u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3546,Z6923,Z3546,Z3546⟩⟩,⟨⟨(R u16 (R Z779 u12 12) 16),(R (R Z4735 u12 12) u76 76),Z7846,(R u16 (R Z779 u12 12) 16)⟩,⟨Z1680,(R Z5329 u93 93),Z1680,Z1680⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6030,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3741,Z7088,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4026 u12 12) u76 76),Z7270,(R Z164 u20 20)⟩,⟨Z1025,(R (R (R (R Z4844 u12 12) u76 76) u100 100) u115 115),Z1025,Z1025⟩,⟨Z1925,Z5467,Z1925,Z1925⟩,⟨(R u57 Z3019 57),Z6745,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4282,Z7554,(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),(R Z4965 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5599,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3376,Z6850,Z3376,Z3376⟩⟩,⟨⟨Z629,(R Z4551 u127 127),(R Z7733 u28 28),Z629⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5229 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),(R Z5738 u115 115),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3591,Z6976,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1723,(R Z5356 u100 100),Z1723,Z1723⟩,⟨Z2602,Z6374,Z2602,Z2602⟩,⟨Z3830,Z7123,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38150 ok38150)
