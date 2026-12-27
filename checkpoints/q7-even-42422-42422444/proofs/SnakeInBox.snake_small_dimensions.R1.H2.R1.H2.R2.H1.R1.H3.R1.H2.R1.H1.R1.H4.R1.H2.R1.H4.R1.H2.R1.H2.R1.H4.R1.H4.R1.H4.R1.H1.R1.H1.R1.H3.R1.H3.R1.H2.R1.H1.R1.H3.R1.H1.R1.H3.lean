import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s37572 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100064886997046) (lf 1071931485487104008) (lf 155653)) (node (lf 11208532105) (lf 7084360458003596869660) (lf 1071967774337515594) (lf 11208532105)) (node (lf 1663051) (lf 1026919679543509044) (lf 1663051) (lf 1663051)) (node (lf 1126035161941164210) (lf 8456454220) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1207006484530167821) (lf 136348502523980) (lf 765688908372852748) (lf 1207006484530167821)) (node (lf 12953460909) (lf 85770363306012) (lf 12953460909) (lf 12953460909)) (node (lf 52232775721031) (lf 1008906379203444790) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326221) (lf 136347495776346) (lf 3326221) (lf 3326221))) (node (node (lf 1252047977019793426) (lf 702645113209454616) (lf 101165136805910) (lf 1252047977019793426)) (node (lf 136901614297269) (lf 94565114003500) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843297) (lf 1080987063388209210) (lf 1843297) (lf 1843297)) (node (lf 3211601) (lf 137998775877654) (lf 3211601) (lf 3211601))) (node (node (lf 10671579287) (lf 8486403077401597247512) (lf 7453250308979743342630) (lf 10671579287)) (node (lf 5033730115) (lf 819754094268170292) (lf 5033730115) (lf 5033730115)) (node (lf 16175112393) (lf 1035933475868033088) (lf 16175112393) (lf 16175112393)) (node (lf 900803497686532120) (lf 138002266783818) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 1335443) (lf 126452897726522) (lf 7453277314084833198088) (lf 1335443)) (node (lf 1450121) (lf 819740900128636956) (lf 8781587032269226901566) (lf 1450121)) (node (lf 44535388872717) (lf 100064014319670) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577650871) (lf 131948912394316) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695903) (lf 131950455947354) (lf 7231817312605183361044) (lf 1695903)) (node (lf 3691405331) (lf 8486511165991677591580) (lf 3691405331) (lf 3691405331)) (node (lf 1108007568553951430) (lf 9150666024534118629430) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3211553) (lf 1035953265735155812) (lf 3211553) (lf 3211553))) (node (node (lf 13745439023113) (lf 7379508360984463310872) (lf 999881586957287446) (lf 13745439023113)) (node (lf 9150449853405433594008) (lf 8265042159511796252716) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 17181712592) (lf 136347898544186) (lf 17181712592) (lf 17181712592)) (node (lf 3375461) (lf 1130512368456482842) (lf 3375461) (lf 3375461))) (node (node (lf 2617548835) (lf 8412679151501408124952) (lf 891803991590617126) (lf 2617548835)) (node (lf 15369543875) (lf 98964502691892) (lf 15369543875) (lf 15369543875)) (node (lf 15906676909) (lf 963880277460566088) (lf 15906676909) (lf 15906676909)) (node (lf 810733704162213916) (lf 1130525565817438282) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 10000343173) (lf 1080969472745799744) (lf 8781505937789120135176) (lf 10000343173)) (node (lf 24741897609229) (lf 85769020981276) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 8412616117599299239990) (lf 62128917192777) (lf 62128917192777)) (node (lf 140754267504828) (lf 8855446079352376918102) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10403094675) (lf 1117018060974129252) (lf 999900282278887444) (lf 10403094675)) (node (lf 103916265447573) (lf 9150666010240467468316) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691900407449987498056) (lf 1008916274136809530) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3359031) (lf 1117024657037197418) (lf 3359031) (lf 3359031))) (node (node (lf 84122707067016) (lf 8412535036313332006936) (lf 91265370996768) (lf 84122707067016)) (node (lf 4362592311) (lf 8486466138791496826924) (lf 4362592311) (lf 4362592311)) (node (lf 15369789637) (lf 105560230428736) (lf 15369789637) (lf 15369789637)) (node (lf 3441009) (lf 138001058660388) (lf 3441009) (lf 3441009))) (node (node (lf 29140078338053) (lf 9150593950447406153752) (lf 891813893100847152) (lf 29140078338053)) (node (lf 127008023109831) (lf 8412616116499787612212) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040902862) (lf 8486511190180933402696) (lf 16040902862) (lf 16040902862)) (node (lf 1035913685531148316) (lf 6493920521460625080328) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 145140366778372) (lf 109960223342664) (lf 6493929530858903093260) (lf 145140366778372)) (node (lf 8707709976289488437388) (lf 900805693421453340) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 8265105215404137693238) (lf 6107619411) (lf 6107619411)) (node (lf 3326211) (lf 1026943867054456922) (lf 3326211) (lf 3326211))) (node (node (lf 10537312403) (lf 136348502573176) (lf 828752501456273430) (lf 10537312403)) (node (lf 135802505339063) (lf 7084369473998944649260) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826911) (lf 117653784674362) (lf 1826911) (lf 1826911)) (node (lf 3178821) (lf 1130517864806744072) (lf 3178821) (lf 3178821))) (node (node (lf 18143888236565) (lf 83571339903000) (lf 114355115524128) (lf 18143888236565)) (node (lf 1441187619047604256) (lf 8855464070661142249516) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16040911015) (lf 1080969471202115648) (lf 16040911015) (lf 16040911015)) (node (lf 3219847) (lf 1130507971483648042) (lf 3219847) (lf 3219847))) (node (node (lf 15369412773) (lf 1116976278928293912) (lf 936853188446388286) (lf 15369412773)) (node (lf 48933703852041) (lf 8412679166894570913844) (lf 48933703852041) (lf 48933703852041)) (node (lf 974947) (lf 1080973870188331080) (lf 974947) (lf 974947)) (node (lf 900818890580885556) (lf 7305586267904576503816) (lf 900818890580885556) (lf 900818890580885556))))) (node (node (node (node (lf 1161964990027153412) (lf 1035927978913873974) (lf 6272640657369000624136) (lf 1161964990027153412)) (node (lf 1450151) (lf 810733700873879580) (lf 122058139484248) (lf 1450151)) (node (lf 1486246156249423938) (lf 1080962875072053300) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 8121147479) (lf 1080987063388209228) (lf 8121147479) (lf 8121147479))) (node (node (lf 702640716170477700) (lf 1008923973335646294) (lf 891813890684928012) (lf 702640716170477700)) (node (lf 132504104607917) (lf 8486466129995403804700) (lf 132504104607917) (lf 132504104607917)) (node (lf 47834326425623) (lf 8486529194683838267446) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277077) (lf 136347898544218) (lf 3277077) (lf 3277077))) (node (node (lf 100615985504407) (lf 7379472332187444281368) (lf 855766398478565398) (lf 100615985504407)) (node (lf 12416639129) (lf 7379562415175108132908) (lf 12416639129) (lf 12416639129)) (node (lf 53332690018385) (lf 1080989262411497530) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162451) (lf 138001058545686) (lf 3162451) (lf 3162451))) (node (node (lf 14966579351) (lf 900803496814116888) (lf 882806693175001126) (lf 14966579351)) (node (lf 13356277955) (lf 8855256909476329340980) (lf 13356277955) (lf 13356277955)) (node (lf 1876169) (lf 9150666030031676768320) (lf 1876169) (lf 1876169)) (node (lf 963853892469833752) (lf 138004682702958) (lf 963853892469833752) (lf 963853892469833752)))) (node (node (node (lf 1089541) (lf 136348770959418) (lf 882806691161735176) (lf 1089541)) (node (lf 3959791659) (lf 819740901202378780) (lf 891820484265033796) (lf 3959791659)) (node (lf 14966989007) (lf 864791190053584950) (lf 14966989007) (lf 14966989007)) (node (lf 25233924214) (lf 131949851967564) (lf 25233924214) (lf 25233924214))) (node (node (lf 14026940557) (lf 9060728922) (lf 855765297221861396) (lf 14026940557)) (node (lf 12282388643) (lf 1008892086894460956) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568553853078) (lf 105558217064506) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3260709) (lf 1080989262411546724) (lf 3260709) (lf 3260709))) (node (node (lf 48929945346057) (lf 8264952076524132401176) (lf 891797393312579610) (lf 48929945346057)) (node (lf 1414164371814563866) (lf 9150485875051465343020) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7181492323) (lf 8265042170506912530496) (lf 7181492323) (lf 7181492323)) (node (lf 3506533) (lf 1130534358689366042) (lf 3506533) (lf 3506533))) (node (node (lf 11476967587) (lf 9150548914451132366872) (lf 999890383050309670) (lf 11476967587)) (node (lf 1026930679425286276) (lf 864790090541957172) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826572574827) (lf 963880278534307912) (lf 69826572574827) (lf 69826572574827)) (node (lf 864776899422322716) (lf 1130534363252768862) (lf 864776899422322716) (lf 864776899422322716)))) (node (node (node (lf 11074117765) (lf 105562445430848) (lf 8781541966586139164680) (lf 11074117765)) (node (lf 97318390292621) (lf 7379562406379015110684) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573321) (lf 9150485880549023481910) (lf 123709085573321) (lf 123709085573321)) (node (lf 1720444884563509310) (lf 1026938369899003990) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013723795) (lf 126452897759334) (lf 7674737328758622568468) (lf 12013723795)) (node (lf 846777897163571348) (lf 810742494819418156) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6376087579) (lf 1080973869248479290) (lf 6376087579) (lf 6376087579)) (node (lf 3359035) (lf 1130480481410842632) (lf 3359035) (lf 3359035))) (node (node (lf 1269787) (lf 9150404799263056248856) (lf 108863999754272) (lf 1269787)) (node (lf 8523341883) (lf 1008900880974168108) (lf 8523341883) (lf 8523341883)) (node (lf 130307497435301) (lf 963875879414054976) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359091) (lf 1130496976098770982) (lf 3359091) (lf 3359091))) (node (node (lf 10773132750418740527108) (lf 8855464059666025971736) (lf 8781505959779352690736) (lf 10773132750418740527108)) (node (lf 8486466157489772093574) (lf 900818889976905780) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 202317723713584) (lf 8486529204579442917448) (lf 202317723713584) (lf 202317723713584)) (node (lf 1116978478823964700) (lf 7453151213295266594824) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 10268844169) (lf 1117002668079775816) (lf 7231817308207136849932) (lf 10268844169)) (node (lf 909361) (lf 900805694495195164) (lf 909361) (lf 909361)) (node (lf 1728707) (lf 8855401025763917086774) (lf 1728707) (lf 1728707)) (node (lf 3547567) (lf 1117015860944044122) (lf 3547567) (lf 3547567))) (node (node (lf 10537345173) (lf 6715317487938654404632) (lf 747680007421476886) (lf 10537345173)) (node (lf 135802505322663) (lf 819749696221659180) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451415) (lf 117654858416186) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342661) (lf 1130494775330652172) (lf 3342661) (lf 3342661))) (node (node (lf 1946378253) (lf 8265006119719660945432) (lf 7674593222366639472676) (lf 1946378253)) (node (lf 106115691389105) (lf 9150620983040286703660) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870067985174806694) (lf 8486511185782886891584) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408255) (lf 1130525563669954602) (lf 3408255) (lf 3408255))) (node (node (lf 125905692565637) (lf 774704902915325980) (lf 891820490707484740) (lf 125905692565637)) (node (lf 12101460473106039095304) (lf 1008905279020679220) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 679987) (lf 1026938369496236108) (lf 679987) (lf 679987)) (node (lf 963869285632622644) (lf 8781325793804024987656) (lf 963869285632622644) (lf 963869285632622644))))) (node (node (node (node (lf 1335429) (lf 100064887291958) (lf 7305658325498614562824) (lf 1335429)) (node (lf 12416589989) (lf 8855247889082935050268) (lf 7674728344649111994430) (lf 12416589989)) (node (lf 113263322349706) (lf 963870381587251254) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523800631) (lf 125351439925324) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187979) (lf 1117010364392734806) (lf 855760900920426508) (lf 1187979)) (node (lf 132504104607889) (lf 1008892084881145884) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511405016791359471638) (lf 1026920779055136822) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277079) (lf 9150612004428334268512) (lf 3277079) (lf 3277079))) (node (node (lf 118209782210711) (lf 8412490000317058220056) (lf 7674737329858134196246) (lf 118209782210711)) (node (lf 106115288703129) (lf 8412580083304722071596) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510223393) (lf 1080990361923141690) (lf 6510223393) (lf 6510223393)) (node (lf 3227993) (lf 1130534358420930582) (lf 3227993) (lf 3227993))) (node (node (lf 53328528777241) (lf 1026904284635693080) (lf 101166210547750) (lf 53328528777241)) (node (lf 13624729795) (lf 900818886352912436) (lf 13624729795) (lf 13624729795)) (node (lf 2040009) (lf 109957203198024) (lf 2040009) (lf 2040009)) (node (lf 1026904286984699928) (lf 1130517868430622782) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 4630585349) (lf 105562445021248) (lf 101164197281800) (lf 4630585349)) (node (lf 7181131819) (lf 864776894657544220) (lf 8781587036667273412678) (lf 7181131819)) (node (lf 16040714443) (lf 864791191127326774) (lf 16040714443) (lf 16040714443)) (node (lf 17249018041) (lf 1035945568885227606) (lf 17249018041) (lf 17249018041))) (node (node (lf 1204243) (lf 123154631311456) (lf 6494001592850987663380) (lf 1204243)) (node (lf 29140480991253) (lf 9150611967044938924060) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348761) (lf 1026926274868150330) (lf 53332287348761) (lf 53332287348761)) (node (lf 3391789) (lf 1080989263351119972) (lf 3391789) (lf 3391789))) (node (node (lf 48930482233353) (lf 810731504266543128) (lf 936849887898239002) (lf 48930482233353)) (node (lf 12953559197) (lf 1008900880974053420) (lf 12953559197) (lf 12953559197)) (node (lf 15504007363) (lf 8855337980866691924032) (lf 15504007363) (lf 15504007363)) (node (lf 3424615) (lf 138001460477984) (lf 3424615) (lf 3424615))) (node (node (lf 12013854883) (lf 83569997987864) (lf 792726998811541546) (lf 12013854883)) (node (lf 1468220762355195970) (lf 864790091615698996) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 69826438324327) (lf 1008916274136957000) (lf 69826438324327) (lf 69826438324327)) (node (lf 85771235721244) (lf 630578716770140168) (lf 85771235721244) (lf 85771235721244)))) (node (node (node (lf 13221798021) (lf 963880280748900424) (lf 1071931485487562760) (lf 13221798021)) (node (lf 97318390243469) (lf 8265006121918684200988) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353681) (lf 1008906378532192310) (lf 132506252353681) (lf 132506252353681)) (node (lf 17248952545) (lf 8855473100950141190230) (lf 17248952545) (lf 17248952545))) (node (node (lf 7748434236364146507923) (lf 126452897923174) (lf 792716001010778134) (lf 7748434236364146507923)) (node (lf 1499191) (lf 7896017206044386557996) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 6040420410) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522875) (lf 137997836353544) (lf 3522875) (lf 3522875))) (node (node (lf 1270064574820999186) (lf 83567984459800) (lf 122058139484192) (lf 1270064574820999186)) (node (lf 12886466742) (lf 1080958476085837868) (lf 12886466742) (lf 12886466742)) (node (lf 65427854647335) (lf 963875880487796800) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375481) (lf 1130512369261789222) (lf 3375481) (lf 3375481))) (node (node (lf 15369281699) (lf 8855473066865280729112) (lf 891809489148756016) (lf 15369281699)) (node (lf 48933166964805) (lf 1026919677798481972) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507191877809) (lf 1026930674659786824) (lf 132507191877809) (lf 132507191877809)) (node (lf 900814492802809900) (lf 5682272789415183171592) (lf 900814492802809900) (lf 900814492802809900)))) (node (node (node (lf 1269899) (lf 9328869452) (lf 855760899175350284) (lf 1269899)) (node (lf 516135) (lf 963856087936237596) (lf 516135) (lf 516135)) (node (lf 14161584277) (lf 1026920777310224438) (lf 14161584277) (lf 14161584277)) (node (lf 3227913) (lf 1080989262411497562) (lf 3227913) (lf 3227913))) (node (node (lf 10537312389) (lf 702645109854011416) (lf 7453250300183650320406) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 9150404810258172526636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025162959) (lf 125351037190202) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260743) (lf 1130507969470382092) (lf 3260743) (lf 3260743))) (node (node (lf 1946329101) (lf 8855301930079440338968) (lf 765702102512386084) (lf 1946329101)) (node (lf 869299194305118384) (lf 9150666019036560490540) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892581) (lf 1008911878103760960) (lf 1892581) (lf 1892581)) (node (lf 702645113813434392) (lf 1130512369932877872) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 3691307043) (lf 8412490002516081475612) (lf 999906881764573252) (lf 3691307043)) (node (lf 14027399367) (lf 1080962874132348980) (lf 14027399367) (lf 14027399367)) (node (lf 2023635) (lf 1117010363385823308) (lf 2023635) (lf 2023635)) (node (lf 1026919680415924276) (lf 6493947543058389352456) (lf 1026919680415924276) (lf 1026919680415924276))))) (node (node (node (node (lf 1597575) (lf 9328869434) (lf 6494019600652427411464) (lf 1597575)) (node (lf 1515685) (lf 7084369465202851627036) (lf 8191246185913173721150) (lf 1515685)) (node (lf 5167996997) (lf 1035927976698921014) (lf 5167996997) (lf 5167996997)) (node (lf 16712130775) (lf 126450951569484) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302667) (lf 123154631229530) (lf 7305586274501646270484) (lf 1302667)) (node (lf 3959857203) (lf 1080949679992815644) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068487) (lf 1035927978309894198) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162395) (lf 1080987063388291168) (lf 3162395) (lf 3162395))) (node (node (lf 7896026205551489900678) (lf 774702707247513624) (lf 8781559988681230073878) (lf 7896026205551489900678)) (node (lf 12953526425) (lf 864785694911365164) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668560) (lf 136347495776314) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211615) (lf 1130496975293464602) (lf 3211615) (lf 3211615))) (node (node (lf 1297089471455658008) (lf 1116976278525280280) (lf 8781505954281794551846) (lf 1297089471455658008)) (node (lf 1613893) (lf 1008905279020417076) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098538) (lf 109958276939848) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 1080947482513244184) (lf 1130514570432561222) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 2483200005) (lf 1008911878707740736) (lf 7305766411889671651336) (lf 2483200005)) (node (lf 11476942986) (lf 85767947239452) (lf 999913472794493008) (lf 11476942986)) (node (lf 1712209) (lf 900819986133090358) (lf 1712209) (lf 1712209)) (node (lf 2056381) (lf 117656200626262) (lf 2056381) (lf 2056381))) (node (node (lf 1812127763) (lf 123154363039840) (lf 6494019607249497178132) (lf 1812127763)) (node (lf 169328347742228) (lf 1035913684658733084) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526963769417) (lf 1116998268757737530) (lf 66526963769417) (lf 66526963769417)) (node (lf 3424565) (lf 126452293779558) (lf 3424565) (lf 3424565))) (node (node (lf 84122774184073) (lf 819738700165857304) (lf 8191210137324945391642) (lf 84122774184073)) (node (lf 1564735) (lf 1116987273641558060) (lf 1564735) (lf 1564735)) (node (lf 195719848542276) (lf 105559156686912) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457387) (lf 138004682096672) (lf 3457387) (lf 3457387))) (node (node (lf 8338730055520019054755) (lf 8412724187497681911832) (lf 7453340383171314171946) (lf 8338730055520019054755)) (node (lf 118210990497987) (lf 900818886621462580) (lf 118210990497987) (lf 118210990497987)) (node (lf 16108085478) (lf 1080973869248626760) (lf 16108085478) (lf 16108085478)) (node (lf 85771235835932) (lf 5534689829625983565832) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 1630343) (lf 1008916277022687304) (lf 7010429357724455305228) (lf 1630343)) (node (lf 8707709976289488486564) (lf 8855301932278463594524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1080987069898670224) (lf 1080963973643862070) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3162371) (lf 117656200757334) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 9060728938) (lf 999881586956828694) (lf 29139004497941)) (node (lf 11437512780695877238806) (lf 8855247897879028072492) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794701) (lf 7114162234) (lf 794701) (lf 794701)) (node (lf 3440961) (lf 1130500272620437512) (lf 3440961) (lf 3440961))) (node (node (lf 86871888846986) (lf 1026904284635545624) (lf 999903577189629984) (lf 86871888846986)) (node (lf 1581121) (lf 8855446056262632734764) (lf 1581121) (lf 1581121)) (node (lf 16040911075) (lf 1008911876090445888) (lf 16040911075) (lf 16040911075)) (node (lf 3473785) (lf 1130525563401519142) (lf 3473785) (lf 3473785))) (node (node (lf 12148121765) (lf 1116976278525526040) (lf 1071953475720118320) (lf 12148121765)) (node (lf 48933166964745) (lf 1116991671688069172) (lf 48933166964745) (lf 48933166964745)) (node (lf 17248952529) (lf 1080973869248757832) (lf 17248952529) (lf 17248952529)) (node (lf 1080958477897957420) (lf 6272568599774962565128) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 42334217805837) (lf 125353654517836) (lf 828753600296828940) (lf 42334217805837)) (node (lf 4362477613) (lf 1035913683047907356) (lf 4362477613) (lf 4362477613)) (node (lf 1605780) (lf 1116992771199811638) (lf 1605780) (lf 1605780)) (node (lf 3178765) (lf 1080990361923141722) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 8412417942723020161048) (lf 792716003695263766) (lf 1237015)) (node (lf 9076653868811560468630) (lf 94563100737580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269340830) (lf 8456454202) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162443) (lf 1130494775867523092) (lf 3162443) (lf 3162443))) (node (node (lf 103364630364308) (lf 7896107267041817853976) (lf 936849888569327652) (lf 103364630364308)) (node (lf 1153027620231119024) (lf 7084369478396991160372) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16711999689) (lf 1026926276613275712) (lf 16711999689) (lf 16711999689)) (node (lf 819738704125280280) (lf 1130525564072607792) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 15503646887) (lf 9150359765465805717532) (lf 999907981276201030) (lf 15503646887)) (node (lf 114912455598217) (lf 9150593965840568942644) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056371) (lf 126450683035724) (lf 2056371) (lf 2056371)) (node (lf 864791193341919286) (lf 891787497707929608) (lf 864791193341919286) (lf 864791193341919286)))))) (node (node (node (node (node (lf 286725) (lf 1008906381149601846) (lf 6272631650169745866760) (lf 286725)) (node (lf 1368229) (lf 7379508363183486566428) (lf 114361558040656) (lf 1368229)) (node (lf 58829979623499) (lf 8855473082258443518004) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023543) (lf 1026943867054456908) (lf 2023543) (lf 2023543))) (node (node (lf 95118293082253) (lf 136348770959436) (lf 792710506137124876) (lf 95118293082253)) (node (lf 11879686289) (lf 963856088204754972) (lf 11879686289) (lf 11879686289)) (node (lf 65427317923927) (lf 8855446061760190873654) (lf 65427317923927) (lf 65427317923927)) (node (lf 3178773) (lf 8456585306) (lf 3178773) (lf 3178773))) (node (node (lf 1252047979033067543) (lf 6641602569237720039448) (lf 999900282413105174) (lf 1252047979033067543)) (node (lf 12953526455) (lf 1080958476085575724) (lf 12953526455) (lf 12953526455)) (node (lf 6510338137) (lf 1117015860944044090) (lf 6510338137) (lf 6510338137)) (node (lf 3244369) (lf 1130494776001740822) (lf 3244369) (lf 3244369))) (node (node (lf 12819095707) (lf 900803495471939608) (lf 828759099599880230) (lf 12819095707)) (node (lf 5570601027) (lf 8264961099116549947444) (lf 5570601027) (lf 5570601027)) (node (lf 1974501) (lf 1080969471202246720) (lf 1974501) (lf 1974501)) (node (lf 83571944030232) (lf 138002669437008) (lf 83571944030232) (lf 83571944030232)))) (node (node (node (lf 1597587) (lf 9329000506) (lf 7674638242969750470664) (lf 1597587)) (node (lf 1515657) (lf 8264961085922410414108) (lf 999903577189843006) (lf 1515657)) (node (lf 5436448781) (lf 7379562420672666271798) (lf 5436448781) (lf 5436448781)) (node (lf 1117028512710705334) (lf 136347495776332) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 927828394321723526) (lf 131950724382810) (lf 7305604288900155785236) (lf 927828394321723526)) (node (lf 12282405043) (lf 1008892085552283676) (lf 12282405043) (lf 12282405043)) (node (lf 999917328870719638) (lf 1080963974583681078) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244321) (lf 8855473108646722584676) (lf 3244321) (lf 3244321))) (node (node (lf 48929945346069) (lf 810731500911099928) (lf 1071939182068957206) (lf 48929945346069)) (node (lf 34638576050203) (lf 8412616112101741101100) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 900825483691229248) (lf 1859683) (lf 1859683)) (node (lf 3391845) (lf 1130514567479771162) (lf 3391845) (lf 3391845))) (node (node (lf 2885984291) (lf 8486466127796380549144) (lf 8191246172719034187814) (lf 2885984291)) (node (lf 15369576645) (lf 7379562419573154644020) (lf 15369576645) (lf 15369576645)) (node (lf 131957302001836) (lf 8265105225299742343240) (lf 131957302001836) (lf 131957302001836)) (node (lf 819740903148535836) (lf 1130534361910591562) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 11074084997) (lf 1080969473014235200) (lf 7674737322161552801800) (lf 11074084997)) (node (lf 26941055082509) (lf 1080949679992553500) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791060552) (lf 8486403093894271664182) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826438225983) (lf 9150593984532266614870) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013707411) (lf 1117018061242564708) (lf 7453340371076686266388) (lf 12013707411)) (node (lf 101716973625493) (lf 1080949680932519964) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792317210438467608) (lf 1026930672914726970) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3408183) (lf 131949851967594) (lf 3408183) (lf 3408183))) (node (node (lf 101165338640532) (lf 8486322012608304431128) (lf 93464394285088) (lf 101165338640532)) (node (lf 69823350956087) (lf 963864885371519020) (lf 69823350956087) (lf 69823350956087)) (node (lf 125909316706469) (lf 1080969471202000960) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457393) (lf 1130507971080994852) (lf 3457393) (lf 3457393))) (node (node (lf 55528894341157) (lf 1008889887871205400) (lf 101166881636400) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 8486403092794760036404) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974385) (lf 1008916274808094792) (lf 1974385) (lf 1974385)) (node (lf 85771235967004) (lf 828743704423596040) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 145140366901257) (lf 109960491778120) (lf 828744804203675660) (lf 145140366901257)) (node (lf 401451) (lf 8265042150715703230492) (lf 401451) (lf 401451)) (node (lf 5839151171) (lf 8412679167994082541622) (lf 5839151171) (lf 5839151171)) (node (lf 3449251) (lf 1035951066443415642) (lf 3449251) (lf 3449251))) (node (node (lf 12147925139) (lf 136348771008632) (lf 738672808166719510) (lf 12147925139)) (node (lf 105015642841239) (lf 7379517379178834346028) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 1008923970718318650) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195205) (lf 137997836812296) (lf 3195205) (lf 3195205))) (node (node (lf 18143888236557) (lf 7379562404179991855128) (lf 122052099637280) (lf 18143888236557)) (node (lf 175926222913568) (lf 9150611975841031946284) (lf 175926222913568) (lf 175926222913568)) (node (lf 16577781959) (lf 1116998268757950528) (lf 16577781959) (lf 16577781959)) (node (lf 3416479) (lf 1130512369530224682) (lf 3416479) (lf 3416479))) (node (node (lf 15369281669) (lf 6715389547731715719196) (lf 104465953390654) (lf 15369281669)) (node (lf 12101460473106039095364) (lf 8486466143189543338036) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 974899) (lf 1117002667207360584) (lf 974899) (lf 974899)) (node (lf 98965106819124) (lf 7674521149379438624776) (lf 98965106819124) (lf 98965106819124))))) (node (node (node (node (lf 1106053) (lf 100064887128118) (lf 6494001586253917896712) (lf 1106053)) (node (lf 12416508041) (lf 8264952078723155656732) (lf 130854232637528) (lf 12416508041)) (node (lf 113263322349706) (lf 1116991672091082804) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147447) (lf 1117015860944044108) (lf 8121147447) (lf 8121147447))) (node (node (lf 774698310208405636) (lf 1026938371845161046) (lf 909828289194442764) (lf 774698310208405636)) (node (lf 12953460881) (lf 963856089278496796) (lf 12953460881) (lf 12953460881)) (node (lf 52232641372183) (lf 1026920777712959542) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 8486529217773582450784) (lf 3162391) (lf 3162391))) (node (node (lf 118208171548823) (lf 7895981166252251250712) (lf 8191210135125922136086) (lf 118208171548823)) (node (lf 16711622839) (lf 864785691555921964) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018337) (lf 1117018059967332410) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277139) (lf 1130507970141470742) (lf 3277139) (lf 3277139))) (node (node (lf 14966841503) (lf 963853888912982040) (lf 891813892429758502) (lf 14966841503)) (node (lf 13624713411) (lf 9150404814656219037748) (lf 13624713411) (lf 13624713411)) (node (lf 16712081609) (lf 1080969472141819968) (lf 16712081609) (lf 16712081609)) (node (lf 83572212580376) (lf 1130511271360757822) (lf 83572212580376) (lf 83572212580376)))) (node (node (node (lf 872488965) (lf 9329164346) (lf 891813890416492552) (lf 872488965)) (node (lf 7181017131) (lf 8855256896282189807644) (lf 999906875724726340) (lf 7181017131)) (node (lf 16040730831) (lf 8265006136212335362102) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161176) (lf 136347898544204) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11879456905) (lf 9329164378) (lf 882786895388737556) (lf 11879456905)) (node (lf 12282388627) (lf 8486529180390187106332) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 963875879145439290) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3309861) (lf 1117018059967381604) (lf 3309861) (lf 3309861))) (node (node (lf 18143619751945) (lf 8412526029114077249560) (lf 828753601236353050) (lf 18143619751945)) (node (lf 1414162721943142426) (lf 900814491930394668) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504023779) (lf 8412616123096857378880) (lf 15504023779) (lf 15504023779)) (node (lf 3539301) (lf 137999849668640) (lf 3539301) (lf 3539301))) (node (node (lf 12013838499) (lf 963853891597418520) (lf 1071947978161979430) (lf 12013838499)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 69826572574823) (lf 8855401035659521736776) (lf 69826572574823) (lf 69826572574823)) (node (lf 864776899690758172) (lf 5460866824533992112136) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 13221601413) (lf 109960223096904) (lf 936823495189987336) (lf 13221601413)) (node (lf 103915460059301) (lf 864776895462899740) (lf 103915460059301) (lf 103915460059301)) (node (lf 132506252353743) (lf 900819989488533558) (lf 132506252353743) (lf 132506252353743)) (node (lf 17249018097) (lf 8855464093750886432854) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161207443) (lf 1080990363466727526) (lf 891794095985967124) (lf 14161207443)) (node (lf 828761849185206420) (lf 7084360466799689891884) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6107586635) (lf 1117002666804314170) (lf 6107586635) (lf 6107586635)) (node (lf 3391803) (lf 1130484879457419272) (lf 3391803) (lf 3391803))) (node (node (lf 50031738724379) (lf 819738703521300504) (lf 111063023042592) (lf 50031738724379)) (node (lf 8523341879) (lf 1026915279752085548) (lf 8523341879) (lf 8523341879)) (node (lf 1062975421309026468) (lf 8265105220901695832128) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3391859) (lf 1130500274633703462) (lf 3391859) (lf 3391859))) (node (node (lf 10773348923200854310916) (lf 9150611964845915668504) (lf 7305793455477668479024) (lf 10773348923200854310916)) (node (lf 8486466157489704943750) (lf 963869282075770932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 202317723467824) (lf 1026930673317609544) (lf 202317723467824) (lf 202317723467824)) (node (lf 85771236130844) (lf 7674512142180183867400) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 13490135177) (lf 109960223506504) (lf 7305604284502109274124) (lf 13490135177)) (node (lf 352295) (lf 8855337961075482624028) (lf 352295) (lf 352295)) (node (lf 1728659) (lf 9150548930943806783542) (lf 1728659) (lf 1728659)) (node (lf 3383707) (lf 123153758814298) (lf 3383707) (lf 3383707))) (node (node (lf 99516071190661) (lf 702645108646051864) (lf 8191102048734865047574) (lf 99516071190661)) (node (lf 135802505322647) (lf 8264961094718503436332) (lf 135802505322647) (lf 135802505322647)) (node (lf 1576312652513886294) (lf 1080981565829988410) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3162439) (lf 1130496974353940492) (lf 3162439) (lf 3162439))) (node (node (lf 18143888187405) (lf 8412580072309605793816) (lf 828755800930730020) (lf 18143888187405)) (node (lf 141300197744817) (lf 1035922480751755308) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175128805) (lf 1008911876761583680) (lf 16175128805) (lf 16175128805)) (node (lf 3441023) (lf 1130534359763107882) (lf 3441023) (lf 3441023))) (node (node (lf 125906229436549) (lf 7895981168451274506268) (lf 909834889216999492) (lf 125906229436549)) (node (lf 114912455614661) (lf 1026919677798596660) (lf 114912455614661) (lf 114912455614661)) (node (lf 1666396739890462770) (lf 1035945568885194828) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 98965375369268) (lf 693629111553441800) (lf 98965375369268) (lf 98965375369268))))) (node (node (node (node (lf 1597573) (lf 105562444922938) (lf 7674593206973476683784) (lf 1597573)) (node (lf 11879620745) (lf 9150395794262824747036) (lf 882809986475393086) (lf 11879620745)) (node (lf 44535388921925) (lf 100061598400566) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 1080989262411497548) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187975) (lf 117656804900950) (lf 675621310113693716) (lf 1187975)) (node (lf 1080969475564863632) (lf 1026906483659063324) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 103367511432038939215052822) (lf 1035927976967716918) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293463) (lf 1026943868799320160) (lf 3293463) (lf 3293463))) (node (node (lf 6715326495144419672198) (lf 8486276976612030644248) (lf 891795195497594902) (lf 6715326495144419672198)) (node (lf 136902151184565) (lf 8486367059599694495788) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287299617) (lf 1117019159478976570) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277145) (lf 137999044313114) (lf 3277145) (lf 3277145))) (node (node (lf 53330676293661) (lf 1035911484024651800) (lf 999900283486847014) (lf 53330676293661)) (node (lf 14161600707) (lf 98961147248692) (lf 14161600707) (lf 14161600707)) (node (lf 1117024664420122824) (lf 1008916274136842312) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 1026904287253135384) (lf 138001460691006) (lf 1026904287253135384) (lf 1026904287253135384)))) (node (node (node (lf 1409392645) (lf 963875882433953856) (lf 999900281473581064) (lf 1409392645)) (node (lf 94569476931722) (lf 900805692213379100) (lf 999907975236354118) (lf 94569476931722)) (node (lf 14966972615) (lf 8855301946572114755638) (lf 14966972615) (lf 14966972615)) (node (lf 140754200477880) (lf 117654858448982) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1543675923) (lf 1080987064931844192) (lf 828753600833699860) (lf 1543675923)) (node (lf 169328347856932) (lf 1026906485403975708) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426882121) (lf 1035933474257109050) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244337) (lf 1117018060370149476) (lf 3244337) (lf 3244337))) (node (node (lf 10330573015638421454868) (lf 819738698957897752) (lf 999900282681540634) (lf 10330573015638421454868)) (node (lf 12685058221) (lf 1026915279751970860) (lf 12685058221) (lf 12685058221)) (node (lf 15504007331) (lf 9150485886046581620800) (lf 15504007331) (lf 15504007331)) (node (lf 3457383) (lf 138001997414432) (lf 3457383) (lf 3457383))) (node (node (lf 15235080355) (lf 1080947480969560088) (lf 855785095679164458) (lf 15235080355)) (node (lf 1468229558448218178) (lf 8855301945472603127860) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 7449960551) (lf 1026930672914874440) (lf 7449960551) (lf 7449960551)) (node (lf 963856091224653852) (lf 6051162634893771505672) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 1122439) (lf 109960223211592) (lf 6124985642184786214924) (lf 1122439)) (node (lf 130304007577765) (lf 8412580074508629049372) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898670280) (lf 1026920777310109750) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17248952513) (lf 1035945570495938646) (lf 17248952513) (lf 17248952513))) (node (node (lf 1220629) (lf 131950724382826) (lf 101165136347158) (lf 1220629)) (node (lf 34638307581975) (lf 810742496966901804) (lf 34638307581975) (lf 34638307581975)) (node (lf 794715) (lf 123151745384506) (lf 794715) (lf 794715)) (node (lf 3350935) (lf 1130493675550572552) (lf 3350935) (lf 3350935))) (node (node (lf 87421711769747) (lf 963853888912834584) (lf 130854232637472) (lf 87421711769747)) (node (lf 12886466718) (lf 1116987273641672748) (lf 12886466718) (lf 12886466718)) (node (lf 13208400242012121219142) (lf 8855401031261475225664) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408249) (lf 1130514568285077542) (lf 3408249) (lf 3408249))) (node (node (lf 99517413499043) (lf 9150620972045170425880) (lf 8191246178216592326704) (lf 99517413499043)) (node (lf 40136939708425) (lf 1035926877187440692) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177937) (lf 1035937872572366920) (lf 16175177937) (lf 16175177937)) (node (lf 94567328743468) (lf 675614713043927048) (lf 94567328743468) (lf 94567328743468)))) (node (node (node (lf 1400971) (lf 123154362794060) (lf 882782497342226444) (lf 1400971)) (node (lf 909351) (lf 85767947386908) (lf 909351) (lf 909351)) (node (lf 1720516) (lf 1035927976699183158) (lf 1720516) (lf 1720516)) (node (lf 3260681) (lf 1117018059967332442) (lf 3260681) (lf 3260681))) (node (node (lf 12147990677) (lf 7895909108658213191704) (lf 765694405930991638) (lf 12147990677)) (node (lf 9076653869361651925142) (lf 819749698637578284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025162911) (lf 7114276922) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342663) (lf 1130534357749841932) (lf 3342663) (lf 3342663))) (node (node (lf 86322065875085) (lf 9150449835259330035736) (lf 7305703376888051138596) (lf 86322065875085)) (node (lf 9445602264933595545776) (lf 1080958477025542188) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16712081639) (lf 1026926275271098432) (lf 16712081639) (lf 16712081639)) (node (lf 702645114081869848) (lf 1130514568956166192) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 6912663591) (lf 8486276978811053899804) (lf 1071964475802632260) (lf 6912663591)) (node (lf 114912455614601) (lf 1116991671688183860) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023603) (lf 117656200593484) (lf 2023603) (lf 2023603)) (node (lf 1035926879402246196) (lf 693629115311538184) (lf 1035926879402246196) (lf 1035926879402246196))))) (node (node (node (node (lf 1204363) (lf 123154362794042) (lf 828755799051681800) (lf 1204363)) (node (lf 1351817) (lf 7379517370382741323804) (lf 909831584239665214) (lf 1351817)) (node (lf 42336231399437) (lf 100062672142390) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 1080990361923141708) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695883) (lf 125353654517850) (lf 7453160227091591118868) (lf 1695883)) (node (lf 3557187603) (lf 1116978477548650524) (lf 3557187603) (lf 3557187603)) (node (lf 122609976533143) (lf 1080963973644107830) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195163) (lf 9150666047623862812768) (lf 3195163) (lf 3195163))) (node (node (lf 7896026205551422750854) (lf 6715425574329711493144) (lf 936831191771381782) (lf 7896026205551422750854)) (node (lf 16711688377) (lf 900814488574951468) (lf 16711688377) (lf 16711688377)) (node (lf 15101313232) (lf 8456585274) (lf 15101313232) (lf 15101313232)) (node (lf 3318163) (lf 1130500273828397082) (lf 3318163) (lf 3318163))) (node (node (lf 1297089473536073756) (lf 83571340050456) (lf 7305793449980110340134) (lf 1297089473536073756)) (node (lf 55530505183301) (lf 1026919677798334516) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630361895557480490) (lf 1080973869248512072) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1116976279532273688) (lf 1130517868967493702) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 4630683653) (lf 1008911878976176192) (lf 7674701293364533772296) (lf 4630683653)) (node (lf 1417261) (lf 1008892084880883740) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 7896107283534492270646) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105581) (lf 8412724221582542372950) (lf 2105581) (lf 2105581))) (node (node (lf 3422740499) (lf 123154631475296) (lf 7674638249566820237332) (lf 3422740499)) (node (lf 101716973740181) (lf 1080949679992946716) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287234073) (lf 105561572507706) (lf 53332287234073) (lf 53332287234073)) (node (lf 3473717) (lf 9150666050922397696102) (lf 3473717) (lf 3473717))) (node (node (lf 101715094462613) (lf 7896026202248525037592) (lf 8781505947684724785178) (lf 101715094462613)) (node (lf 35738356244535) (lf 94566456328236) (lf 35738356244535) (lf 35738356244535)) (node (lf 195719848542244) (lf 1008911876090331200) (lf 195719848542244) (lf 195719848542244)) (node (lf 3285391) (lf 1130494776941264932) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 8486511163792654336024) (lf 855777393594843178) (lf 1351717)) (node (lf 118211393167559) (lf 7896107282434980642868) (lf 118211393167559) (lf 118211393167559)) (node (lf 131957436235982) (lf 1117002666804461640) (lf 131957436235982) (lf 131957436235982)) (node (lf 1008892087766876188) (lf 5682263782215928414216) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 1122313) (lf 1026930675263766600) (lf 7305577262904345001996) (lf 1122313)) (node (lf 8707655931444491223180) (lf 864776898818342940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8855446076609906933904) (lf 1116992771199696950) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3187075) (lf 9150666042126304673878) (lf 3187075) (lf 3187075))) (node (node (lf 10182728842672787832836) (lf 9329164394) (lf 1071939182068498454) (lf 10182728842672787832836)) (node (lf 101717107957911) (lf 9150395803058917769260) (lf 101717107957911) (lf 101717107957911)) (node (lf 794653) (lf 131948912148538) (lf 794653) (lf 794653)) (node (lf 3473729) (lf 138001058430984) (lf 3473729) (lf 3473729))) (node (node (lf 85772310036618) (lf 83569997725720) (lf 1071961172301299744) (lf 85772310036618)) (node (lf 35738356162593) (lf 9150593961442522431532) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007367) (lf 1026926274868363328) (lf 15504007367) (lf 15504007367)) (node (lf 3506553) (lf 1130534359494672422) (lf 3506553) (lf 3506553))) (node (node (lf 11611185285) (lf 83571340296216) (lf 882809992917844030) (lf 11611185285)) (node (lf 48933703852101) (lf 98964502839348) (lf 48933703852101) (lf 48933703852101)) (node (lf 16174948529) (lf 1117002666804592712) (lf 16174948529) (lf 16174948529)) (node (lf 1116987274648551468) (lf 6493929528659879837704) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 1206988891270258692) (lf 9329000524) (lf 7305658327697637818380) (lf 1206988891270258692)) (node (lf 7583834161) (lf 85769021128732) (lf 7583834161) (lf 7583834161)) (node (lf 1761367) (lf 100064014581814) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 1117019159478976602) (lf 3195149) (lf 3195149))) (node (node (lf 47832447000599) (lf 8486204919017992585240) (lf 855785094336987158) (lf 47832447000599)) (node (lf 106115288719541) (lf 963864884029112364) (lf 106115288719541) (lf 106115288719541)) (node (lf 123160269275294) (lf 1026943867054456890) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195211) (lf 1130496974890811412) (lf 3195211) (lf 3195211))) (node (node (lf 103364630364300) (lf 900803494398197784) (lf 8781505953182282924068) (lf 103364630364300)) (node (lf 1153027620096901296) (lf 7379517383576880857140) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2040039) (lf 1035933474525855808) (lf 2040039) (lf 2040039)) (node (lf 83572212318232) (lf 1130534360165761072) (lf 83572212318232) (lf 83572212318232))) (node (node (lf 1035927981061849222) (lf 774704906270769180) (lf 1071965575314260038) (lf 1035927981061849222)) (node (lf 13490495625) (lf 1008905281033994292) (lf 13490495625) (lf 13490495625)) (node (lf 1859795) (lf 7114276940) (lf 1859795) (lf 1859795)) (node (lf 900819990092513334) (lf 936823494652723208) (lf 900819990092513334) (lf 900819990092513334)))))) (node (node (node (node (node (lf 548869) (lf 1008906381418037302) (lf 6493992579054663139336) (lf 548869)) (node (lf 12416589991) (lf 810733699934355484) (lf 999913478834339920) (lf 12416589991)) (node (lf 58829979607107) (lf 1035926878798266420) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523817079) (lf 1035951066443415628) (lf 8523817079) (lf 8523817079))) (node (node (lf 95118293049477) (lf 9060728908) (lf 855785093665898508) (lf 95118293049477)) (node (lf 16174686381) (lf 8265105201110486532124) (lf 16174686381) (lf 16174686381)) (node (lf 52232775720983) (lf 9150593966940080570422) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 1117024657037197402) (lf 3195157) (lf 3195157))) (node (node (lf 1252047979033059346) (lf 6715389545532692463640) (lf 1071957876451164182) (lf 1252047979033059346)) (node (lf 106115288719513) (lf 1116987273641410604) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338129) (lf 123153758814266) (lf 6510338129) (lf 6510338129)) (node (lf 3260753) (lf 1130496975025029142) (lf 3260753) (lf 3260753))) (node (node (lf 14966579355) (lf 8855337958876459368472) (lf 7453277330577507614758) (lf 14966579355)) (node (lf 5033746499) (lf 8412535051706494795828) (lf 5033746499) (lf 5033746499)) (node (lf 16711983305) (lf 1116998268758081600) (lf 16711983305) (lf 16711983305)) (node (lf 83572212465688) (lf 16845832280) (lf 83572212465688) (lf 83572212465688)))) (node (node (node (lf 1597603) (lf 131950724382778) (lf 792708307113869320) (lf 1597603)) (node (lf 828759099600830600) (lf 8412535038512355262492) (lf 1071961172301512766) (lf 828759099600830600)) (node (lf 14027448523) (lf 864791189114060854) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 8456585292) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 136348502523994) (lf 693635712381304852) (lf 9731940489)) (node (lf 12148170915) (lf 8855446047466539712540) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568553951382) (lf 1116992771602710582) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277089) (lf 9150621013826612281444) (lf 3277089) (lf 3277089))) (node (node (lf 18143619768329) (lf 7896017195049270280216) (lf 855768595756744730) (lf 18143619768329)) (node (lf 1414164371814629418) (lf 8486403088396713525292) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913040483) (lf 7896107289032050409536) (lf 6913040483) (lf 6913040483)) (node (lf 3424613) (lf 1130517866014703642) (lf 3424613) (lf 3424613))) (node (node (lf 3422855203) (lf 963853890255241240) (lf 936839987864404006) (lf 3422855203)) (node (lf 13490495621) (lf 864790089602433076) (lf 13490495621) (lf 13490495621)) (node (lf 1957999) (lf 8412679177889687191624) (lf 1957999) (lf 1957999)) (node (lf 819740903416971292) (lf 1130525566220091472) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 13221568645) (lf 1116998269764829248) (lf 891787498916200456) (lf 13221568645)) (node (lf 1351106279510458380) (lf 1116978477548388380) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1513271052884082760) (lf 900819988146356278) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1720444884563640414) (lf 1008923972731666518) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14161191059) (lf 125353386295396) (lf 855765298966937620) (lf 14161191059)) (node (lf 103915996881045) (lf 1116978477951549468) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376087635) (lf 1035937872303685690) (lf 6376087635) (lf 6376087635)) (node (lf 3424567) (lf 136347898544234) (lf 3424567) (lf 3424567))) (node (node (lf 101165338640520) (lf 819738702179123224) (lf 96762929217568) (lf 101165338640520)) (node (lf 8523358271) (lf 9150548925446248644652) (lf 8523358271) (lf 8523358271)) (node (lf 15906676901) (lf 1116998268757835840) (lf 15906676901) (lf 15906676901)) (node (lf 3482023) (lf 1130517866685792292) (lf 3482023) (lf 3482023))) (node (node (lf 55528357404677) (lf 8486529178191163850776) (lf 999900284157935664) (lf 55528357404677)) (node (lf 8486430125394151096454) (lf 8855337974269622157364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856716849) (lf 9150593976835685220424) (lf 62129856716849) (lf 62129856716849)) (node (lf 1080949681804935196) (lf 7010429355525432049672) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 9731907717) (lf 1080973870792310856) (lf 6272586616372495335436) (lf 9731907717)) (node (lf 401447) (lf 8412616103305648078876) (lf 401447) (lf 401447)) (node (lf 12470404365078690807826) (lf 8486466144289054965814) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3482023) (lf 123152416637018) (lf 3482023) (lf 3482023))) (node (node (lf 86321931657349) (lf 6346382606463792283672) (lf 828753600967917590) (lf 86321931657349)) (node (lf 100617327796375) (lf 819749695282135084) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701915) (lf 1026938369496236090) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227973) (lf 1130525561388253192) (lf 3227973) (lf 3227973))) (node (node (lf 2214830107) (lf 864774696439644184) (lf 130849266401312) (lf 2214830107)) (node (lf 106115691421881) (lf 1026915281496997932) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407143526599) (lf 105561572720704) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359103) (lf 1130514568553513002) (lf 3359103) (lf 3359103))) (node (node (lf 99517413499013) (lf 7084324429206577840156) (lf 999903583229689918) (lf 99517413499013)) (node (lf 12101424440460528091144) (lf 8855401024664405458996) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 811091) (lf 117653784674380) (lf 811091) (lf 811091)) (node (lf 98965375254580) (lf 675614716802023432) (lf 98965375254580) (lf 98965375254580))))) (node (node (node (node (lf 1138821) (lf 1080963975456096310) (lf 828753600028393480) (lf 1138821)) (node (lf 1515687) (lf 8412526031313100505116) (lf 1071978769453793374) (lf 1515687)) (node (lf 13826089098) (lf 900819985864540214) (lf 13826089098) (lf 13826089098)) (node (lf 8523800679) (lf 123153758814284) (lf 8523800679) (lf 8523800679))) (node (node (lf 774704907479523466) (lf 1035945571099918422) (lf 936849886958714892) (lf 774704907479523466)) (node (lf 16174817457) (lf 8855401011470265925660) (lf 16174817457) (lf 16174817457)) (node (lf 103367511432038939215151174) (lf 8855464076158700388406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211543) (lf 1026943867457142880) (lf 3211543) (lf 3211543))) (node (node (lf 118209782161559) (lf 774702704831594520) (lf 882787996242837526) (lf 118209782161559)) (node (lf 136901614297241) (lf 7896071249239915102252) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332689952801) (lf 125352782102586) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359063) (lf 1130517865746268182) (lf 3359063) (lf 3359063))) (node (node (lf 999903581552459926) (lf 83568924131352) (lf 909828290939273254) (lf 999903581552459926)) (node (lf 14161584323) (lf 819754096684089396) (lf 14161584323) (lf 14161584323)) (node (lf 2040049) (lf 1116998269160849472) (lf 2040049) (lf 2040049)) (node (lf 1008889888475185176) (lf 1130512370872401982) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 1409359877) (lf 900825487650652224) (lf 909828288926007304) (lf 1409359877)) (node (lf 32438613270563) (lf 9150404801462079504412) (lf 936857580050448454) (lf 32438613270563)) (node (lf 13893198023) (lf 8412580088802280210486) (lf 13893198023) (lf 13893198023)) (node (lf 25233924184) (lf 1008923970718351446) (lf 25233924184) (lf 25233924184))) (node (node (lf 14026940553) (lf 1026943869403299936) (lf 891794094777696276) (lf 14026940553)) (node (lf 819754100241744018) (lf 1026906484061798428) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332287348809) (lf 105559156588602) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260711) (lf 125352782151780) (lf 3260711) (lf 3260711))) (node (node (lf 48930482233365) (lf 8486313005409049673752) (lf 7010528444612839030810) (lf 48930482233365)) (node (lf 12953559221) (lf 963864884029259820) (lf 12953559221) (lf 12953559221)) (node (lf 15369789635) (lf 8486403099391829803072) (lf 15369789635) (lf 15369789635)) (node (lf 3359079) (lf 138000118136864) (lf 3359079) (lf 3359079))) (node (node (lf 15235063971) (lf 1008889885857890328) (lf 828759099868315690) (lf 15235063971)) (node (lf 47833655337027) (lf 8412580087702768582708) (lf 47833655337027) (lf 47833655337027)) (node (lf 7584211047) (lf 9150548940839411433544) (lf 7584211047) (lf 7584211047)) (node (lf 900805696441352220) (lf 5534653800828964536328) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 11074183301) (lf 109960491532360) (lf 8781587002582412951560) (lf 11074183301)) (node (lf 95119232770189) (lf 7896071240443822080028) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353737) (lf 963870381587398710) (lf 132506252353737) (lf 132506252353737)) (node (lf 17249018081) (lf 1026938371241181270) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013756563) (lf 1117019160485757030) (lf 999880487445659668) (lf 12013756563)) (node (lf 846776247694688404) (lf 7379508371979579588652) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6107586587) (lf 109959619084346) (lf 6107586587) (lf 6107586587)) (node (lf 3440955) (lf 1130485978969063432) (lf 3440955) (lf 3440955))) (node (node (lf 50031738707987) (lf 864774695634288664) (lf 114361557975072) (lf 50031738707987)) (node (lf 106115691372703) (lf 1035922479141044268) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892455) (lf 8412679173491640680512) (lf 1892455) (lf 1892455)) (node (lf 3424627) (lf 138001058676774) (lf 3424627) (lf 3424627))) (node (node (lf 11611185315) (lf 1026904286380720152) (lf 882802289893998640) (lf 11611185315)) (node (lf 1646665) (lf 98962086920244) (lf 1646665) (lf 1646665)) (node (lf 16175194321) (lf 8855464086054305038408) (lf 16175194321) (lf 16175194321)) (node (lf 94567328596012) (lf 666607517547266056) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 7379382255801213173892) (lf 109960491941960) (lf 693631314334793740) (lf 7379382255801213173892)) (node (lf 516139) (lf 9150485866255372320796) (lf 516139) (lf 516139)) (node (lf 14430134467) (lf 963870384271835190) (lf 14430134467) (lf 14430134467)) (node (lf 3178761) (lf 1035953265466703962) (lf 3178761) (lf 3178761))) (node (node (lf 10268876933) (lf 7084252369413516525592) (lf 6494019608349008805910) (lf 10268876933)) (node (lf 135801968320663) (lf 819749697295401004) (lf 135801968320663) (lf 135801968320663)) (node (lf 1576329145255452762) (lf 117656200593466) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3211591) (lf 1130500272888872972) (lf 3211591) (lf 3211591))) (node (node (lf 2214830101) (lf 8486367048604578218008) (lf 7305676355290286866468) (lf 2214830101)) (node (lf 106115557171377) (lf 1080958476085968940) (lf 106115557171377) (lf 106115557171377)) (node (lf 16711999717) (lf 8855446067257749012544) (lf 16711999717) (lf 16711999717)) (node (lf 3473791) (lf 138001058758704) (lf 3473791) (lf 3473791))) (node (node (lf 8412526040113556504708) (lf 774704903854850076) (lf 936856486981271620) (lf 8412526040113556504708)) (node (lf 13490512069) (lf 1035926877187555380) (lf 13490512069) (lf 13490512069)) (node (lf 2056439) (lf 117654858416204) (lf 2056439) (lf 2056439)) (node (lf 1008905281637974068) (lf 6051225685288554807304) (lf 1008905281637974068) (lf 1008905281637974068))))) (node (node (node (node (lf 1138823) (lf 109960223064122) (lf 747672310840082440) (lf 1138823)) (node (lf 1450149) (lf 810733703289798684) (lf 7674737351848366751806) (lf 1450149)) (node (lf 5436448843) (lf 1008906378532044854) (lf 5436448843) (lf 5436448843)) (node (lf 7986798647) (lf 1117018059967332428) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 117657073336406) (lf 6124994653782087483412) (lf 1302673)) (node (lf 1466419) (lf 1035913683048022044) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 8855473083357955145782) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326231) (lf 8855473106447699329120) (lf 3326231) (lf 3326231))) (node (node (lf 7895918115861830975622) (lf 774702705905336344) (lf 8191246163922941165590) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 864785693569187884) (lf 12416622745) (lf 12416622745)) (node (lf 12986944728738332016672) (lf 126452293746746) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178845) (lf 1130493676758532122) (lf 3178845) (lf 3178845))) (node (node (lf 53330676293657) (lf 83569997873176) (lf 1071957877524906022) (lf 53330676293657)) (node (lf 15235342531) (lf 963869282075623476) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 1026930672914759752) (lf 61030076604459) (lf 61030076604459)) (node (lf 1035911486239457304) (lf 1130525565012131902) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 2483134469) (lf 105562176700480) (lf 1071957875511640072) (lf 2483134469)) (node (lf 11544125578) (lf 85767007715356) (lf 1071965570348023878) (lf 11544125578)) (node (lf 16040714439) (lf 9150449851752004452406) (lf 16040714439) (lf 16040714439)) (node (lf 2105595) (lf 1080981565830021206) (lf 2105595) (lf 2105595))) (node (node (lf 1812111379) (lf 1080987065200279648) (lf 7674593213570546450452) (lf 1812111379)) (node (lf 169328347856916) (lf 1035913683316555804) (lf 169328347856916) (lf 169328347856916)) (node (lf 48934106505241) (lf 105560230330426) (lf 48934106505241) (lf 48934106505241)) (node (lf 3375413) (lf 1080990361923174502) (lf 3375413) (lf 3375413))) (node (node (lf 10330573011789929414664) (lf 7084369463003828371480) (lf 7453340374375221149722) (lf 10330573011789929414664)) (node (lf 12685058205) (lf 1035922479140929580) (lf 12685058205) (lf 12685058205)) (node (lf 1035953273856082082) (lf 900825487046672448) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391851) (lf 138002265882656) (lf 3391851) (lf 3391851))) (node (node (lf 12013887651) (lf 1116976278525394968) (lf 909828291207708714) (lf 12013887651)) (node (lf 1468229559387750471) (lf 9150449850652492824628) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 8523735147) (lf 1035937872303833160) (lf 8523735147) (lf 8523735147)) (node (lf 963856091493089308) (lf 6272523563778688778248) (lf 963856091493089308) (lf 963856091493089308)))) (node (node (node (lf 1237127) (lf 109960491647048) (lf 6493920523659648335884) (lf 1237127)) (node (lf 130304007577741) (lf 8486367050803601473564) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322158224) (lf 1035927976699068470) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17248821441) (lf 1080981565830152278) (lf 17248821441) (lf 17248821441))) (node (node (lf 29138736029715) (lf 136348502524010) (lf 891795194289324054) (lf 29138736029715)) (node (lf 11437512784544503578662) (lf 8412526040109193527340) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 745549) (lf 125351037075514) (lf 745549) (lf 745549)) (node (lf 3375425) (lf 1130494775062216712) (lf 3375425) (lf 3375425))) (node (node (lf 711654513434574986) (lf 83568923983896) (lf 936853181466918944) (lf 711654513434574986)) (node (lf 105565935550622) (lf 94566456442924) (lf 105565935550622) (lf 105565935550622)) (node (lf 13208400242012121219110) (lf 9150548936441364922432) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424633) (lf 1130517866820010022) (lf 3424633) (lf 3424633))) (node (node (lf 125905692565667) (lf 1035911485635477528) (lf 936845485422542896) (lf 125905692565667)) (node (lf 48933703852103) (lf 98963160662068) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177905) (lf 8855473093253559795784) (lf 16175177905) (lf 16175177905)) (node (lf 94567328858156) (lf 6051207670890045292552) (lf 94567328858156) (lf 94567328858156)))) (node (node (node (lf 1663115) (lf 123154631229516) (lf 891789696731185164) (lf 1663115)) (node (lf 909375) (lf 1008892084881031196) (lf 909375) (lf 909375)) (node (lf 1720468) (lf 100062672404534) (lf 1720468) (lf 1720468)) (node (lf 3293449) (lf 125352782102618) (lf 3293449) (lf 3293449))) (node (node (lf 12147925125) (lf 702645110793535512) (lf 828759098526138390) (lf 12147925125)) (node (lf 9076626847213796245654) (lf 864785690750566444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269340878) (lf 131948912263226) (lf 123160269340878) (lf 123160269340878)) (node (lf 3457353) (lf 1130485979774369812) (lf 3457353) (lf 3457353))) (node (node (lf 103914386137229) (lf 864774699795087384) (lf 792723700276658212) (lf 103914386137229)) (node (lf 1153027620231151800) (lf 1116987274044571692) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175128777) (lf 8855464081656258527296) (lf 16175128777) (lf 16175128777)) (node (lf 774702707851493400) (lf 1130517867491098672) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 1324114369164140578) (lf 774704904928591900) (lf 936857586492899398) (lf 1324114369164140578)) (node (lf 13490512009) (lf 98964502954036) (lf 13490512009) (lf 13490512009)) (node (lf 2056419) (lf 123151745499212) (lf 2056419) (lf 2056419)) (node (lf 1116991672695062580) (lf 792708304429383688) (lf 1116991672695062580) (lf 1116991672695062580))))) (node (node (node (node (lf 1335435) (lf 123154631229498) (lf 7231916385199915925512) (lf 1335435)) (node (lf 12416589961) (lf 819740899189112860) (lf 936853182003937342) (lf 12416589961)) (node (lf 5167996941) (lf 1080963973643714614) (lf 5167996941) (lf 5167996941)) (node (lf 16577781975) (lf 1117019159478976588) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302663) (lf 126453166162010) (lf 675621313871790100) (lf 1302663)) (node (lf 3959873587) (lf 85770363420700) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068439) (lf 1116992771199942710) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244315) (lf 1080987064327864416) (lf 3244315) (lf 3244315))) (node (node (lf 1253401) (lf 810731499703140376) (lf 8191291199919214952470) (lf 1253401)) (node (lf 136902151184537) (lf 7896107278036934131756) (lf 136902151184537) (lf 136902151184537)) (node (lf 17181712606) (lf 1117024657037197370) (lf 17181712606) (lf 17181712606)) (node (lf 3490145) (lf 138001058578458) (lf 3490145) (lf 3490145))) (node (node (lf 1297089473536073752) (lf 963853889181499416) (lf 882796792335859750) (lf 1297089473536073752)) (node (lf 11953832472922519257092) (lf 1035926877187293236) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175177957) (lf 1117002666804346952) (lf 16175177957) (lf 16175177957)) (node (lf 83571944439832) (lf 1130534361642156102) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 4630814725) (lf 1035933476472012864) (lf 855758701897170952) (lf 4630814725)) (node (lf 26941055131685) (lf 1026906483658801180) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 900819987072614454) (lf 62127843418185) (lf 62127843418185)) (node (lf 2105533) (lf 8486511197877514797142) (lf 2105533) (lf 2105533))) (node (node (lf 5570256915) (lf 1035953267681312868) (lf 855785094202769428) (lf 5570256915)) (node (lf 103915996995733) (lf 1116978477548781596) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769369) (lf 109956263641146) (lf 66526963769369) (lf 66526963769369)) (node (lf 3506485) (lf 1080990362862747750) (lf 3506485) (lf 3506485))) (node (node (lf 101715094446217) (lf 819738701105381400) (lf 90165859352608) (lf 101715094446217)) (node (lf 4362592315) (lf 963864884297777196) (lf 4362592315) (lf 4362592315)) (node (lf 1603336999258325028) (lf 1026926274868248640) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375473) (lf 1130496975964553252) (lf 3375473) (lf 3375473))) (node (node (lf 29140078338083) (lf 1008889886529028120) (lf 8781505956480817807402) (lf 29140078338083)) (node (lf 127008023060679) (lf 900818887560986676) (lf 127008023060679) (lf 127008023060679)) (node (lf 16108085454) (lf 109959619231816) (lf 16108085454) (lf 16108085454)) (node (lf 1026906486007955484) (lf 666607513789169672) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 145137145552900) (lf 1026930675532202056) (lf 6051207673089068548108) (lf 145137145552900)) (node (lf 8707709976289488486540) (lf 900805692481929244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1080987069898621072) (lf 100064014467126) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3195139) (lf 1080981566769725526) (lf 3195139) (lf 3195139))) (node (node (lf 10268876947) (lf 1117024658043895920) (lf 6272631657866327261206) (lf 10268876947)) (node (lf 105015777091751) (lf 810742499382820908) (lf 105015777091751) (lf 105015777091751)) (node (lf 630813) (lf 136347495530554) (lf 630813) (lf 630813)) (node (lf 3522881) (lf 1130507969201946632) (lf 3522881) (lf 3522881))) (node (node (lf 86871821664394) (lf 1080947480969297944) (lf 107758045659168) (lf 86871821664394)) (node (lf 175926223028272) (lf 1008900882987483180) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577847527) (lf 1035933474257322048) (lf 16577847527) (lf 16577847527)) (node (lf 3539321) (lf 1130500274902138922) (lf 3539321) (lf 3539321))) (node (node (lf 15369347237) (lf 9150666008041444212760) (lf 891817192172601406) (lf 15369347237)) (node (lf 44535120437257) (lf 963869282344288308) (lf 44535120437257) (lf 44535120437257)) (node (lf 141303419117745) (lf 109959619362888) (lf 141303419117745) (lf 141303419117745)) (node (lf 1116987274916986924) (lf 828744803935240200) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1207006483456303108) (lf 131950455947340) (lf 828755799320117260) (lf 1207006483456303108)) (node (lf 62126769446957) (lf 1080949679992700956) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775721043) (lf 8412724203990356328502) (lf 52232775721043) (lf 52232775721043)) (node (lf 3244301) (lf 126452293746778) (lf 3244301) (lf 3244301))) (node (node (lf 47832446984211) (lf 702645111867277336) (lf 891813891356016662) (lf 47832446984211)) (node (lf 12416639157) (lf 94564040261676) (lf 12416639157) (lf 12416639157)) (node (lf 1008928926440472734) (lf 1035951066443415610) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244363) (lf 1130507970007253012) (lf 3244363) (lf 3244363))) (node (node (lf 846763051944411276) (lf 8265042148516679974936) (lf 936838888352776228) (lf 846763051944411276)) (node (lf 1597507) (lf 819754093328646196) (lf 1597507) (lf 1597507)) (node (lf 1892553) (lf 8855473088855513284672) (lf 1892553) (lf 1892553)) (node (lf 864774700399067160) (lf 138001461477438) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 11879637157) (lf 6715425576528734748700) (lf 936859785516154954) (lf 11879637157)) (node (lf 14027399305) (lf 8486529193584326639668) (lf 14027399305) (lf 14027399305)) (node (lf 1859763) (lf 131948912263244) (lf 1859763) (lf 1859763)) (node (lf 100064618446902) (lf 74772696530952) (lf 100064618446902) (lf 100064618446902)))))) (node (node (node (node (node (lf 548883) (lf 1026920779659116598) (lf 738665111585325064) (lf 548883)) (node (lf 11879637129) (lf 7896017197248293535772) (lf 1071971072872398928) (lf 11879637129)) (node (lf 1486237360156401730) (lf 9150666023434607001652) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 8121147495) (lf 123152416637004) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 117656804606038) (lf 882806691430170636) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 8412679153700431380508) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106488855) (lf 1008906380545622070) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 131949851967578) (lf 3227925) (lf 3227925))) (node (node (lf 118207768879251) (lf 774702702684110872) (lf 7305766419586253045782) (lf 118207768879251)) (node (lf 136902151184567) (lf 94566456180780) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338081) (lf 125351439925306) (lf 6510338081) (lf 6510338081)) (node (lf 3342673) (lf 1130500273559961622) (lf 3342673) (lf 3342673))) (node (node (lf 12819095703) (lf 9150485864056349065240) (lf 855785095410728998) (lf 12819095703)) (node (lf 5570650179) (lf 819754095341912116) (lf 5570650179) (lf 5570650179)) (node (lf 2040037) (lf 105561572851776) (lf 2040037) (lf 2040037)) (node (lf 963853892201398296) (lf 138003608961118) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 7158066364012550996100) (lf 136348502523962) (lf 855785093397463048) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8486322014807327686684) (lf 8781650082664010203198) (lf 1400875)) (node (lf 14027448519) (lf 7896071254737473241142) (lf 14027448519) (lf 14027448519)) (node (lf 206716307161176) (lf 1117024657037197388) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11879456909) (lf 136348770959450) (lf 101165002129428) (lf 11879456909)) (node (lf 12148170899) (lf 9150593952646429409308) (lf 12148170899) (lf 12148170899)) (node (lf 1108003719927611542) (lf 900825483422728250) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326241) (lf 1035953267077333092) (lf 3326241) (lf 3326241))) (node (node (lf 48930482233367) (lf 810731501850624024) (lf 882790193923620890) (lf 48930482233367)) (node (lf 1414164371814629402) (lf 900814490588217388) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181475939) (lf 900825484630753344) (lf 7181475939) (lf 7181475939)) (node (lf 3457381) (lf 1130525562596212762) (lf 3457381) (lf 3457381))) (node (node (lf 11208532131) (lf 8855401009271242670104) (lf 8781587019075087368230) (lf 11208532131)) (node (lf 15369543813) (lf 7896071253637961613364) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929895) (lf 8486466154184659615816) (lf 62129856929895) (lf 62129856929895)) (node (lf 85771235573788) (lf 1130534362313244752) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 10000375941) (lf 105562176995392) (lf 8191246156226359771144) (lf 10000375941)) (node (lf 97318390292645) (lf 85770363158556) (lf 97318390292645) (lf 97318390292645)) (node (lf 1513271053890756680) (lf 8855337975369133785142) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1720444884563640382) (lf 8486529212276024311894) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10403111059) (lf 125353654730852) (lf 7453376399873705295892) (lf 10403111059)) (node (lf 846777897163571364) (lf 6715425585324827770924) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6376087627) (lf 109958276907066) (lf 6376087627) (lf 6376087627)) (node (lf 3522871) (lf 1117024657439916144) (lf 3522871) (lf 3522871))) (node (node (lf 101165338624136) (lf 8855256894083166552088) (lf 104465953177632) (lf 101165338624136)) (node (lf 69823216705591) (lf 963864886713696300) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369543845) (lf 105561572606016) (lf 15369543845) (lf 15369543845)) (node (lf 3539313) (lf 1130534359360454692) (lf 3539313) (lf 3539313))) (node (node (lf 55528894275589) (lf 1026904285038542872) (lf 7305766433879904206896) (lf 55528894275589)) (node (lf 8486466154191170060422) (lf 9150485879449511854132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 202317723713616) (lf 1008916276150272072) (lf 202317723713616) (lf 202317723713616)) (node (lf 1116978478555529244) (lf 7305577260705321746440) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 10268778629) (lf 1117002667811340360) (lf 7010456379322219577356) (lf 10268778629)) (node (lf 516145) (lf 8486403079600620503068) (lf 516145) (lf 516145)) (node (lf 1761491) (lf 963870382929657910) (lf 1761491) (lf 1761491)) (node (lf 3514795) (lf 1080987063388209242) (lf 3514795) (lf 3514795))) (node (node (lf 99516339658901) (lf 6641530511643681980440) (lf 7305658333195195957270) (lf 99516339658901)) (node (lf 105015642742935) (lf 7896026213243641315372) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701911) (lf 1035945568885194810) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293509) (lf 1130534357481406472) (lf 3293509) (lf 3293509))) (node (node (lf 15944730714125) (lf 7896071238244798824472) (lf 828753601907441700) (lf 15944730714125)) (node (lf 106115691421873) (lf 1035922479409578028) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143297191) (lf 8412724209487914467392) (lf 131407143297191) (lf 131407143297191)) (node (lf 3383707) (lf 1130517867088445482) (lf 3383707) (lf 3383707))) (node (node (lf 125906229502117) (lf 7379472334386467536924) (lf 1071961177267748926) (lf 125906229502117)) (node (lf 12101460469257547055112) (lf 963869284760207412) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 811059) (lf 1008923970718318668) (lf 811059) (lf 811059)) (node (lf 963869285364187188) (lf 8191029983444245594120) (lf 963869285364187188) (lf 963869285364187188))))) (node (node (node (node (lf 1204357) (lf 1116992772206690358) (lf 7231871349203642138632) (lf 1204357)) (node (lf 1368201) (lf 8486313007608072929308) (lf 7305793463174249873470) (lf 1368201)) (node (lf 13624688778) (lf 100060658876470) (lf 13624688778) (lf 13624688778)) (node (lf 8523800663) (lf 1035953265466703948) (lf 8523800663) (lf 8523800663))) (node (node (lf 774704907278172292) (lf 1080981567373705302) (lf 101164465717260) (lf 774704907278172292)) (node (lf 16174686353) (lf 963856090620674076) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151126) (lf 9150611981338590085174) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227927) (lf 8855464099248444571744) (lf 3227927) (lf 3227927))) (node (node (lf 118209782145171) (lf 8264916047727113371672) (lf 8781532967083465801750) (lf 118209782145171)) (node (lf 12953526453) (lf 864785692495446060) (lf 12953526453) (lf 12953526453)) (node (lf 6510288929) (lf 126450951569466) (lf 6510288929) (lf 6510288929)) (node (lf 3178841) (lf 137998776336406) (lf 3178841) (lf 3178841))) (node (node (lf 35736342732825) (lf 1008889885857775640) (lf 936849888703545382) (lf 35736342732825)) (node (lf 15235326147) (lf 864790088797077556) (lf 15235326147) (lf 15235326147)) (node (lf 1974473) (lf 963880277192048712) (lf 1974473) (lf 1974473)) (node (lf 1008889888743620632) (lf 1130514569895690302) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 2483101701) (lf 105562176585792) (lf 936849886690279432) (lf 2483101701)) (node (lf 58827831877675) (lf 819740902544556060) (lf 8191291226307494019142) (lf 58827831877675)) (node (lf 14966972619) (lf 8486367065097252634678) (lf 14966972619) (lf 14966972619)) (node (lf 16712130745) (lf 1026938369496268886) (lf 16712130745) (lf 16712130745))) (node (node (lf 14027202705) (lf 1035951068658057312) (lf 81369766297620) (lf 14027202705)) (node (lf 1482805) (lf 8855464061865049227292) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 1008911876090232890) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309863) (lf 9150666049822886068324) (lf 3309863) (lf 3309863))) (node (node (lf 48929945329673) (lf 8855247886883911794712) (lf 855785094605422618) (lf 48929945329673)) (node (lf 12953559213) (lf 94564040409132) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 900825485704495168) (lf 15369789603) (lf 15369789603)) (node (lf 3408231) (lf 138000520839200) (lf 3408231) (lf 3408231))) (node (node (lf 11476983971) (lf 1026904284635807768) (lf 7453277332776530870314) (lf 11476983971)) (node (lf 56630687899719) (lf 8486367063997741006900) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523751535) (lf 963880279876485192) (lf 8523751535) (lf 8523751535)) (node (lf 900805696709787676) (lf 5682227753418909384712) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 13221666949) (lf 963880280480464968) (lf 999873890375893000) (lf 13221666949)) (node (lf 130303739125925) (lf 864776896402423836) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085524113) (lf 100061598548022) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249018049) (lf 1035945569153761366) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161240211) (lf 1117019160754192486) (lf 693636811892932630) (lf 14161240211)) (node (lf 846777897163456660) (lf 810742496027377708) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6107521051) (lf 117653516156986) (lf 6107521051) (lf 6107521051)) (node (lf 3473723) (lf 1130488177992351752) (lf 3473723) (lf 3473723))) (node (node (lf 1270046982634954770) (lf 900803493190123544) (lf 12348751904) (lf 1270046982634954770)) (node (lf 105565935550622) (lf 94565114265644) (lf 105565935550622) (lf 105565935550622)) (node (lf 61029808136231) (lf 8486466149786613104704) (lf 61029808136231) (lf 61029808136231)) (node (lf 3252619) (lf 1130507971215212582) (lf 3252619) (lf 3252619))) (node (node (lf 12148056227) (lf 1035911484293300248) (lf 7674737344151785357360) (lf 12148056227)) (node (lf 44535120453701) (lf 1008905279020564532) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194289) (lf 9150611991234194735176) (lf 16175194289) (lf 16175194289)) (node (lf 864785695783780396) (lf 8191020976244990836744) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 1155211) (lf 117656804573260) (lf 101164465258508) (lf 1155211)) (node (lf 909355) (lf 900805695837372444) (lf 909355) (lf 909355)) (node (lf 14430134419) (lf 1008906378532306998) (lf 14430134419) (lf 14430134419)) (node (lf 3211529) (lf 125351439925338) (lf 3211529) (lf 3211529))) (node (node (lf 12147957909) (lf 7379400274593406222360) (lf 828755799991205910) (lf 12147957909)) (node (lf 7010591510958326464662) (lf 8855256905078282829868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1576329145255452758) (lf 123151745499194) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3227975) (lf 138001058463756) (lf 3227975) (lf 3227975))) (node (node (lf 2214830093) (lf 864774698452910104) (lf 7674611236765148987428) (lf 2214830093)) (node (lf 141300197695665) (lf 94566456573996) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023753) (lf 9150593972437638709312) (lf 15504023753) (lf 15504023753)) (node (lf 3539327) (lf 1130507971886301232) (lf 3539327) (lf 3539327))) (node (node (lf 1368103) (lf 8264916049926136627228) (lf 107764488273988) (lf 1368103)) (node (lf 110514274869385) (lf 98963160776756) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023651) (lf 1080981565829988428) (lf 2023651) (lf 2023651)) (node (lf 1026919680147488820) (lf 6272586614173472079880) (lf 1026919680147488820) (lf 1026919680147488820))))) (node (node (node (node (lf 1204359) (lf 109960491499578) (lf 8191102041038283653128) (lf 1204359)) (node (lf 12416491657) (lf 819740897981153308) (lf 891817185730150462) (lf 12416491657)) (node (lf 44535388921869) (lf 1026920777309962294) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986667575) (lf 125352782102604) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695889) (lf 123154362794074) (lf 828744804740546580) (lf 1695889)) (node (lf 3691421747) (lf 85769021243420) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 9150620988537844842550) (lf 122609976631447) (lf 122609976631447)) (node (lf 3490073) (lf 1035951068054077536) (lf 3490073) (lf 3490073))) (node (node (lf 7896026202252887867526) (lf 9150359763266782461976) (lf 8781541974282720559126) (lf 7896026202252887867526)) (node (lf 16711622837) (lf 9150449846254446313516) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490641) (lf 131948912394298) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162463) (lf 1130494776270176282) (lf 3162463) (lf 3162463))) (node (node (lf 1297071879269613592) (lf 1080947480969445400) (lf 8191210143922015158310) (lf 1297071879269613592)) (node (lf 14161633475) (lf 98962086772788) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098570) (lf 1035937872303718472) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 83572212711448) (lf 1130534361105285182) (lf 83572212711448) (lf 83572212711448)))) (node (node (node (lf 4630618117) (lf 105562445135936) (lf 7231979435594699227144) (lf 4630618117)) (node (lf 94569476931722) (lf 963856087936090140) (lf 8781587038866296668234) (lf 94569476931722)) (node (lf 16040845519) (lf 864791192469504054) (lf 16040845519) (lf 16040845519)) (node (lf 2056429) (lf 1117010363385856086) (lf 2056429) (lf 2056429))) (node (node (lf 5570207763) (lf 1117015861950873696) (lf 747678907909849108) (lf 5570207763)) (node (lf 1387137825643986964) (lf 8855473069064303984668) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882073) (lf 1080969471201902650) (lf 66526426882073) (lf 66526426882073)) (node (lf 3391797) (lf 1117019159479009382) (lf 3391797) (lf 3391797))) (node (node (lf 10330573015638421454856) (lf 7379517368183718068248) (lf 855768597501820954) (lf 10330573015638421454856)) (node (lf 12684992669) (lf 94565114150956) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 963875879145537600) (lf 1876069) (lf 1876069)) (node (lf 3441003) (lf 16845045792) (lf 3441003) (lf 3441003))) (node (node (lf 15235113123) (lf 83571340165144) (lf 101166478983210) (lf 15235113123)) (node (lf 1468229559387742274) (lf 864790092957876276) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 8523735143) (lf 109958277054536) (lf 8523735143) (lf 8523735143)) (node (lf 85770967400476) (lf 6493884492663606050824) (lf 85770967400476) (lf 85770967400476)))) (node (node (node (lf 1368199) (lf 1008916276754251848) (lf 828743704692031500) (lf 1368199)) (node (lf 6936768500368374268044) (lf 864776897476165660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1080978823360086160) (lf 100062672289846) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1157561459784024256) (lf 1117010363385987158) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 29139004465171) (lf 136348770959466) (lf 82469277925398) (lf 29139004465171)) (node (lf 11437512784544503578646) (lf 8486313016404165951532) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 745501) (lf 126450682921018) (lf 745501) (lf 745501)) (node (lf 3408193) (lf 1130496974085505032) (lf 3408193) (lf 3408193))) (node (node (lf 711654513434574986) (lf 1008889885857628184) (lf 104459510726688) (lf 711654513434574986)) (node (lf 12819284126) (lf 8412724198492798189612) (lf 12819284126) (lf 12819284126)) (node (lf 13208400238163494748198) (lf 963875881829974080) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3449251) (lf 137999850078246) (lf 3449251) (lf 3449251))) (node (node (lf 125906229436579) (lf 1080947480969691160) (lf 999895880608448560) (lf 125906229436579)) (node (lf 44535120453641) (lf 1080962874132234292) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057660081) (lf 1035937873914544200) (lf 132507057660081) (lf 132507057660081)) (node (lf 94567328989228) (lf 6124994647185017716744) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 1155085) (lf 125353386082380) (lf 738667310608580620) (lf 1155085)) (node (lf 1450033) (lf 1026906483658948636) (lf 1450033) (lf 1450033)) (node (lf 14094467220) (lf 1080963973643976758) (lf 14094467220) (lf 14094467220)) (node (lf 3326217) (lf 126450951569498) (lf 3326217) (lf 3326217))) (node (node (lf 6641530511650192507012) (lf 8264843990133075312664) (lf 7305703369191469744150) (lf 6641530511650192507012)) (node (lf 9076653869361651826838) (lf 900814488306401324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926440472734) (lf 136347495645242) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490121) (lf 137998641659924) (lf 3490121) (lf 3490121))) (node (node (lf 86321998758028) (lf 900803493458673688) (lf 855785095276511268) (lf 86321998758028)) (node (lf 1153027620231151792) (lf 819754092120686644) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1974503) (lf 9150611986836148224064) (lf 1974503) (lf 1974503)) (node (lf 810731504870522904) (lf 138000521166896) (lf 810731504870522904) (lf 810731504870522904))) (node (node (lf 12282290339) (lf 8855211860285916020764) (lf 108863999901766) (lf 12282290339)) (node (lf 14027399365) (lf 8412724202890844700724) (lf 14027399365) (lf 14027399365)) (node (lf 2056403) (lf 125351037190220) (lf 2056403) (lf 2056403)) (node (lf 98965375664180) (lf 101164196823048) (lf 98965375664180) (lf 98965375664180))))) (node (node (node (node (lf 1597579) (lf 125353654517818) (lf 7305703361494888349704) (lf 1597579)) (node (lf 1515697) (lf 7896026204447548293148) (lf 8191291221909447508030) (lf 1515697)) (node (lf 5436448837) (lf 1116992771199549494) (lf 5436448837) (lf 5436448837)) (node (lf 16577781943) (lf 126452293746764) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695879) (lf 9329000538) (lf 7010456383720266088468) (lf 1695879)) (node (lf 3691405347) (lf 8412724189696705167388) (lf 3691405347) (lf 3691405347)) (node (lf 135804116066455) (lf 100064014712886) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178785) (lf 1117015861346893920) (lf 3178785) (lf 3178785))) (node (node (lf 18143619768341) (lf 7084360455804573614104) (lf 8781587010278994346006) (lf 18143619768341)) (node (lf 16711622809) (lf 900814489514475564) (lf 16711622809) (lf 16711622809)) (node (lf 140752589668560) (lf 131949851967546) (lf 140752589668560) (lf 140752589668560)) (node (lf 3514795) (lf 1130507970409906202) (lf 3514795) (lf 3514795))) (node (node (lf 10625756967207516209176) (lf 8265105198911463276568) (lf 7674737338654227218470) (lf 10625756967207516209176)) (node (lf 13490495683) (lf 1116991671687921716) (lf 13490495683) (lf 13490495683)) (node (lf 16175177901) (lf 109959619117128) (lf 16175177901) (lf 16175177901)) (node (lf 810733703893778460) (lf 1130517869235929162) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 9463472261) (lf 105562445267008) (lf 8191210127429340741640) (lf 9463472261)) (node (lf 26941055131661) (lf 1035913683047759900) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 8265042165009354391606) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941693) (lf 1008923971389489238) (lf 1941693) (lf 1941693))) (node (node (lf 10134659219) (lf 1080989263955099748) (lf 101165002588180) (lf 10134659219)) (node (lf 99517816152213) (lf 85770363551772) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426767385) (lf 963880277192015930) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522869) (lf 1117019159881777254) (lf 3522869) (lf 3522869))) (node (node (lf 828746454143238280) (lf 8264961083723387158552) (lf 101166210138144) (lf 828746454143238280)) (node (lf 69823350956091) (lf 8412679162496524402732) (lf 69823350956091) (lf 69823350956091)) (node (lf 195719848296484) (lf 1035933474257207360) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408241) (lf 1130500274499485732) (lf 3408241) (lf 3408241))) (node (node (lf 55528894275619) (lf 8855446045267516456984) (lf 855785096081817648) (lf 55528894275619)) (node (lf 127008023044291) (lf 8265042163909842763828) (lf 127008023044291) (lf 127008023044291)) (node (lf 131957436235982) (lf 8412724213885960978504) (lf 131957436235982) (lf 131957436235982)) (node (lf 1026906486276390940) (lf 6124985639985762959368) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1188989885655097348) (lf 1035937874518523976) (lf 6272568601973985820684) (lf 1188989885655097348)) (node (lf 8707709974640019669132) (lf 7896107269240841109532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 963870381855916086) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 1117010363788755030) (lf 3260675) (lf 3260675))) (node (node (lf 99516339626131) (lf 1117024658312331376) (lf 6493992586751244533782) (lf 99516339626131)) (node (lf 105015777091735) (lf 819749694074175532) (lf 105015777091735) (lf 105015777091735)) (node (lf 1567305452923486236) (lf 8456339514) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3547567) (lf 1130514566271811592) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 1116976278525132824) (lf 108857557303328) (lf 1286173)) (node (lf 175926223028256) (lf 1026915280154820652) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040911047) (lf 105560230543424) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 138001058709546) (lf 3187075) (lf 3187075))) (node (node (lf 12148056197) (lf 1080947481909264408) (lf 909831590682116158) (lf 12148056197)) (node (lf 48933166948361) (lf 8265105214304626065460) (lf 48933166948361) (lf 48933166948361)) (node (lf 9445818464107209818288) (lf 9150666034429723279432) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 819754097556504628) (lf 7231799291609604079624) (lf 819754097556504628) (lf 819754097556504628)))) (node (node (node (lf 1207006484530044932) (lf 131950724382796) (lf 7453250294686092181516) (lf 1207006484530044932)) (node (lf 1369155863667154988) (lf 1116978477548535836) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 48934106587207) (lf 8486511180285328752694) (lf 48934106587207) (lf 48934106587207)) (node (lf 3260685) (lf 131948912394330) (lf 3260685) (lf 3260685))) (node (node (lf 1252030384833749010) (lf 9150287705672744402968) (lf 936849887629803542) (lf 1252030384833749010)) (node (lf 101717107974297) (lf 1008900880973905964) (lf 101717107974297) (lf 101717107974297)) (node (lf 122609909481630) (lf 123152416636986) (lf 122609909481630) (lf 122609909481630)) (node (lf 3178833) (lf 1130488178931875862) (lf 3178833) (lf 3178833))) (node (node (lf 103364630315148) (lf 8412616101106624823320) (lf 828755801064947750) (lf 103364630315148)) (node (lf 4765294659) (lf 7896026217641687826484) (lf 4765294659) (lf 4765294659)) (node (lf 16712081637) (lf 9150620994035402981440) (lf 16712081637) (lf 16712081637)) (node (lf 900803497418096664) (lf 138001998348358) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 12416508069) (lf 810733698726395932) (lf 111063023157322) (lf 12416508069)) (node (lf 936859236700815496) (lf 8855464075059188760628) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1728691) (lf 136347495645260) (lf 1728691) (lf 1728691)) (node (lf 963870384875814966) (lf 999873890375434248) (lf 963870384875814966) (lf 963870384875814966)))))))
set_option maxRecDepth 524288 in
private def p37572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c6c9c5c21f1e394e2619c9389068e0cec6c3938f0c7218d49c5538f8c7218d41ba421184220dda9c4d38306724e1c19f9388a71b4e0c31c85f90bda18d49c65389a70618e42fc85ed0c6a4e249c6c2f306ea30c29c4d3830c7218d49c48c312717087c1bb53898bf217b49c253878bf217b464f82f3270b083417c432984520ca210bc21d042e3c6c11e8f14a7070604974537f80e24dfa9c0c071005600b47788efd26ff03040b9815aa6fb0c0c1878b86a6f716ac0fe52f5830618e431a92f48cb7060c31c863504ee196a9bcc29d068e0c9a77bc12502423bda9bbc42b0b9a16f23b2c7670eca4b429b1c299064e4cc636487670ea218a2993cf190b2a3c8a972c09525c949be9378ece9f3f10fc2018f9ea5c74d8c13b86390c6a4cc49b1932704ee18e42fc85ed0c6a0bd40c392e2a6eb10d49b9c55f0b814dc621580a2a6df098c9b6c2651e914dae21b84faa64f09dc99686390c6a0dec9b441059ed23d8c9938104a6d30d440fc86c6a6cf061c16f8356a677029499d536581824c029b1d35126aa02849b0c5c10aee16f29afc055030e0b7c089535d824a01729adc6a326b31d3c3385353816202e49a953578ece1b229aac35306060d5a9a9d3011e2d4d4613481fca69f02841ab534d86320c241a8534ba59618a29a4c02d00b94b3696686289f333d4c2a78f98a68f1d8433d5333a666177a045c06f011519ae33587650c914d169288720a5f317ac97c8720a6870e6423953418092021a996c1fd04d24cb2045c0a901154ca62199328a67f16a473e533d80ea103299dc06f007e021a99ccd150b52343a999c42526654cde3a786eea66b0fec2394f7789023dda999c06f08194cc61bd8350876f0e1424583b6a65f008411c532d83fa4c0c995c2731e954ca624d84fea60707f41379303261e4bc49775327816202e49808f18a64b017400080fea64716547c053218e9e1a3a98fc06f01154c762d88ad6a6371d7c345530380de06bc0fe826f25dd04162458104a5df08347af41fd8c7218dc97781fd00de4c0c984931b04b206be0d78238a6374c2498a8f88a6330fac1d453178a9a0eda98ac36905ba0d42984cf5b03fa4bbc9848f7b049209ac7b5530383fa4bbc126825126063daa988c06f01114bde31c86350cb70d5c979835283fb07f404c92f683fb4bbc98786390c6e196c7b5825f04d607f47ad52f7a5de4c3c97b83529de71d8434d465b9de64bbc9878f390476091c11c8f470042009401a93011e52058c03d86790cb61a6498883530142062c0c384111f523c447d180b9262713440a85311a5de4bdc987c6390c6e4c3612e8261261701cc0d48238a61309947ad53078ebe1baa977d2ef1f114c1634f8198a5cb18e431a92e482b301c40ac52e78bf217b402a805705ea4b9a981c2631ef54bbe9788f6b26063dec1b4835105ba4bba981d2f104c63daa980c18325b94bfe345875f0cd94bf635092fb8ec21a1297cc7670e914bde1b48f88a5eb0d5c979c30306f54bc60398234a5df09ac7ad527d80ea49f2976c4250a3d4bae3b487358ec61cd2974c071018e0572973c09d06ad1d0e04a83568ccb19943a152e581564b8e1bd8352a5c318149648646a5bf0e8c23952dd80e2057296dc43309fd49563029254a5b317dc2f683c5078e10cc25246c78b8202841a946698cd21b1a955d2ab0d9106c60d881b30c014b5e95c92c9a5921d9296ac10d05e94b4e0698140a5a3181432452a7a54e1b22967c62b259b0ad4965c7530d6f1d8c35b46638eaa198c36c835ca59319ac3a8862a891b184c1d7848ca58f0a8c16452c581a60ad2961c61b0c9e0c1c31952c18c0a18aa95fd281004d4af633586d4a577119c95a52b98c22192295bc19506bd4ad607984748d831d9c36052b381d205e2958c467255f03a423a46b98d720d7c33186d8a55b1d94955c7670d694aa614b82b4966703ec16b49f196ae1364599474d89b627c234bc74d0bd5199e3338696a54f1d9c3a852a588a21482951c6630d8a0b5a386c7670e194a863ab86b885230a44051529f8042008c29a529d8c2e12c4247c0fb091d4a6e1ce80090dc21d7c32c52998c8a171c22ec7650ece1cf2229c453012e117294bc2bf018603da94ac075085a0e442085293861e4a4619682c6a51f02fc07b528d8866062424d84f6a5170cbc320528980b20f1430e83c2a50f1cec3485285878a156c2b18600a507026c04f8026a50306ac0d68600a4ff016421683c2a4fb10bc208527b886e028a93cc5ef0bf6129238bc75f0e2d49de214845aa4eb110c254c6eb0ebe1bfa251c4a90be2128a939c6350a4149c628b8640a4df3b7c2688ee4a4db1294251861d09f1102e03a838b081513e6213805907d60e241e244f589f2028427a526b885213ea934c053015a0fe4036440b884a102a933c42707e60f0a932c1eb03ae009a931c3370c8149861988640846706bc119525f8c5214ec92ec7530e471d8c391525b8bfe17c418481f905e949662ff85f10302060c17952578892113c05152558c52191c929c75124a31d9c3b2524f8c1212dc315524d8c9a492e186863282af033c0ab52498c1618aa923c46908d6009a922c27d0b95490e14e833b064949060d781faa47f48fc25784b31a5148fe69284b91a9548f691e8c3b0972318291ec4af096630fa91dc43d0882382a1f1c3af07c5) (ReplayFast.packedGroup 6 0x3d2464e8239047600840ad815f19c60d6c9dd8f4b27724eac39d8ee90cfe01ea671c1251e7a065c77b86a5274e1cec77c867f26fe01ec7744567a77e4e94785818503064e0c9e18f61274a3cb405085ed0c6a17dc13a82671ed63d742e085bd0ba2159c28f8f6709563d8c286848b1c8a0d2467153c383064f0c9e2c26d04c63dba9e1d3bf1e16052410b818503064e0c05085ed0c6a17dc136826f04623cc47cb85c10b7a17442b3851f1f2212ac7c693c18a1a122c67153bfa74a06140c193bda77a3e521dbd325030a060c1db8f591f2a4e949dec26d1ed14d762b385c0876f3c2c992818301320edc7a78f2b024a3cf498b8f49193a08e411d802102b6057c9ae87610cf601ec77493b7a756099c7a5535d8d420d040cb5317a64a060c1368f4e9e7b00ac0168ee926fe3be21dbcf0b03060edc375875f0cda3cf4017931726ba3cc298bcf3d005e0edc375875f0cda4e94785826d26ba3cb2977c2751ed53cf60c1931703fe4bbc79e5317a74a060c7af820325df09b47a14f3da74a3d7c0ff8f3c876f3c2c0c182d1076e4c5c9d2826d25dd4c5e050809d01323e3c94a84111f1a00941be848b262e07ea1dbd3a50292085c0c183b70b2a09d47b043b7a74a3c2c0c180a1276e17049d2854d076e159c7c6826d1ec54ede7cb826d1ed53c2e992818327063c0c78593a504da3c129dac50d088d4ece05085618ac21702992c18327064ed413893b28d2719d43499324a7674ecc9c181830bf217b40f782f9030a02649c08f311f2a049402e866d0ce219cc3af874f0e761a2c35193b901fe040c63d80b109ce4eda9ddcc7b067e304a9dcc6a50d22026409280ff020602c427193b782b6057c0cc53b3a766060c9c193b584e23c2a9d9c18301320b4c9c08f31024a017433787610cf609941358f6f1ec232749d5823904763bc4010807b02be056a79fcf3f26163d729d8c2df2579091e0d482468dcb1d3c37253af817e4d7a9d6c6d30de54eae037824904694ea62e785bca74f02d40598f1727063c0a9d2c073035d091e0398247046d3cde9ad81969e1f3cdc78753a380f6017c9d0d3590cf94e7e05c80fea73b060c1a9539ba5ba03040bf5399867e0d729cad3830bf217b409f936505e53c063b486cb8ec61b2a77bc19701fe4c843514ef5a5ba03049c18ef71dea04ac78053938e0e4e463698680a68301bc053825126814e3e3aa86d89e6f3cdc78081311d993cde09481271da13c3e7878f37024a3b8a9b3c5d10b794af61b483508eab1d5c3aa47d79e3e4e0c7854329823e0ad2114c2990569085e10b822906521f5c9b392bd1ede098c7b081af271309947a753859efa088c76e52bda70618e431a92bd271e1f5c31c85f90bda18dc17c82f3035e07fc181825927094af63eb86390bf217b431b8359270a256c17c82f3035e4af24adc35912b64e2468d538f86ee4dea9c6c2b52717034c23a538596022dbc19f8b14a6f7256c65a47d78c7218dc039806f04ba1f5a9b3c32904523c6c1338f1e865308a419492e31e354af60ff82588453085c2fc85ed04524af49b3938311b6060c9aa835305ea0a0414681f916da16e49bd8b66a6cf085c114936706a24da61b48f1ca6cf4d9c14092f11e3208241358f16a6cf085c11485f90bda0d4c0c39367043e0bd29b3c35301324da40d781fd04de3c6295ec2290bf217b45b7828106a20d4c0c3821f0cb7082417a4229845217e42f6865b1e3e4af4140895b043e4e4a95ec65b1e3e08a42fc85ed16de0cfc1a38b1515da0c0c9c9495b92b60cec1a38d8692b7327c19f8c308cb7087c32d46c986ba4af4364465ba70608a42fc85ed05e6196c1408b6f12b62bb232dc5f90bda0bcc114865b1862361c4adc3471ef9196e2fc85ed05e608a47be833f0676327a114c5f90bda346c5808281196a08a49c59383043e0bcc9c8422986a6060c32d42178bf217b41148d1b042e4e144ad938311b6060c9aa835305ea0a340fc8d171a1e16e49bd495ba70a085c114865b9e3a3c4c9a6821d26ce196c4ad5385842e08a49c2938aa7130d0c60d53859a3617e42f69383043e0bcc60d938f271a32d210bc2291a3617e42f6821727124e0c9ca93991ede4e6c9c28cb4a73718e431a8376a73318e431a827906ee32d29cbd2cb05654e161a1938518354e569c18d1b0c7217e42f6863506e60bcc65a939198364e361a18f7ca7133c7478d8229104608ec11a8f19047a086478a52f58b8616e210bc23b25e20ca478c8f1d269a4d9c10b895b1e26196e77f81251d9d0ca60c1865b26aa3db2114c5f90bda0ca411493892706236c0c182f506a6082497a538984523c729bec60f09ce1922363c6c7265908a6194823b25e24d540c182291e310ca61948f1f04764df29c3c29905654df664e82291ec13276038823491b7060c1ab432984764e24194834711b6327411a8f18993b236c11d9383046a3c1416992ef1e910ca69c483290d921d9c3a8823b26fa0cfc64e939100e208d47af537da7120ce49c393832721327664e83030616361c5c38d84993b327c618831b193a2e1e3028628865317e42f6832906724e24195829d05324e449c19387067e2e1c9c681ff26fa0be46184b878bf217b49ca937d25260bcc5c353958c7217e45d88c3105fa0b1a9c8c23b25e23c629c4d3892722086478e539384120bc29c8cf15047a)) (q (ReplayFast.packedGroup 6 0x17b42fb8f6106ae0b9c25344a98b7a17042e1854d0951104603a841089530ed425484469e7b06bc33d93a91f2e09cc992467b835e4af421984370cf63e349968003035e4af421993270cf706bc95e8437085219ec7c8932d000606bc95e84290cf63e441a983691f0519ee0d792bd086e3e5c13792bd086e06bc33d8f3d274a4c0c7b04f3da57a10dc33d81af193b3e5c377c269265519ee0d7867b274a3cf47b0467b835e4af421b8f97085e10cc04d80030bea17b42b4867b1f321bbc64e93ab04e63d22377c4170ddd3e667b28f991f1e08d499c835305123442377ccd919be16c466b467b835e4af4001814b0dde19ec64e93ab1ec20d4c1b48f5e993b06bc95e84371f2e09cc77446ef835e4af421b8f97085e09cc7a9467b80560e1420b807d0cfa19ec3a787610dde1c0464e53a780ae028a9cfc3dd08854dfe0319353a6b606720d7c26d035d4d3621b8560993b0f5c1d88c9d0885103603a842f081906be13a81ae9ed710a427f41afa57a4d347b58073035e0ce42b3534d886e1584977934184ce09c47a552ef886e4ea295ed2ef09924af47d4c26f1f514af697784c91f524af403a8f69035e09cc7ac53279f1a0d4c1b48f7ea64b000c7a7932506a53e2e03a8425015e3e2c208532586d23d327cbc1fd1f2d4c5e015807ea5df3d6c95ec4c9099e3e82959c38507ae0eca7c9c29106d24b9a7c5c01901453db60398239004a10c42084f479eca01cc0d78f469eb701d4218840c9e8f09c47a94f438b7a4d747b885d11f353cf698a8f5e9e734e947af4f2f9e5e09b41378f8d26ba3e5a797d3a51ec23d8c9ae8f029e533c0c7b0826f1f2d3c5609081008d3b049408040038006082434e4f11842e4c9c7944f0b8c86134454e4f0384da4bba77cc7030e9e1bbc1d9837d070a09b42088f649ddb4d64381469d8d3a000c1068f6c99c7133c679474ba74a1d2a614c1251ded1a7600193a50d3a4c0c3a5d3c50d5f099c7b0469da766000e050869d0b7a000c0c380990e9609c4132826b1ec21abc7b7474b81421a742de8003030e02647a7826d04ce3d247a586af850a08d234ec003030e159e2b3868b84e609d47a745679eb609c47cb400380063c0c2b382731e21159e00180990142159c7828f03046a16f413282851e0d159e001826b1e050ede2d2932c83eb1d8c3a585ea800707d400180a104ca09ac1398f2f1e5a3ce497882850b7907d60018f2a831b4eec19d834319f102266148d65068e32b2001c1f50112000c0c683b705a24af47a643b7831a07d4044800303163d649a983b71e2e0494050939f1dee1a2c0b1875f1dd21a7c9d5819d1e9214341378f5526ce3d6a0c6c089031607d400180a1265a17042de8f5901f217b431a85f726ee157c2ba8f550a3e3d44255850d09160f5c6d14003831a000c132826b1e7d000e31a800305a20d4431c818d06f604941db86930cda19c43af874f0d161a8c0ce856704ca3c6a2b3c18b017204042b3869b84ca3de22b3c4e309ce4d344db418d80060b440c58125076e4af478e8f87017206347a086930cda1d7c3458101090a3e120c6c24704d63d7a044c1f5024a0edc044818d04ca159c78f8f6f01724e7c77b868b02be058c3af869d1de219b402f9341005e3d0a2b3c271031b03e41db85670319022607c83b7031a02242b3cf4f0ace3ba49db826d1e91159e1db8f1703ea049404c8163032e159c35283230e763d2433f823504761a3e015807a8acf02e434d814e81130edc31c863505a602240bd868f06ee4eac1358f6081130b4c04441f586b207d416883510d5e0b4c34780898d3a0edc78f80b901f20634092808900be19b43af868b020211ec27a85010acd022604a8099005200ac0448ef08acf0edc78f805f0ce21d3c351856703311a761e68ce31f221a747c583df1f25338e1f08f928d3b0edc78f80b9024a028404a869d02021a2c3af869f0ace066428084548acf025404c816102c63bf42b38ef08d3b028404e847b1f26121c7768f8c8d1f0edc168835105a63c7c05c8125014202740af8ce303321a8c3a786710d1e1a7408083cd08f63e4c24383df1f1a3e2c776c3890785338e1db82d106a20b4c78f80b901f20634092850109ea11ec080868b0ebe19b434e8f93079a140405080950a2611547c8469d824a018a34dc69d0d361d3c3b0868f0d4204040cc8c9d88f6140427a46af86b207d41688351024a0edc31c8f4f06760d0c4b092b3076e3c5c04a8099148e05840b18ef91dd2159e023808883eb04941db856700063c5c9cf868b0ebe19b40fa8f3b0d2700bc02e41f5812a026402e802900563ba49a080871e9609349b74003876e09940018f1b03ea3c54123826b1e3107d609283b70142068434982730e363ca435781f48007099464e8125273e1a2c3af866d00063bb4356c02b00b9000e092939f0d221cec356868b0ebe19b4050826b00ba09cc001802f19c607d60fa854d0b81338e7b582471e8d159e2b38639076e05ec64ec125193a4e7c345875f0cda1a4439d86ad024a028402e826504d609cc001802f1e7e07d49d5854d0b823daa64ec3b704ca09ac78d93ab1e31159e1db815f024a028404c8f1701724e7c347874f0d3a053c0a88567081a3d4a2b3c4d11eb2062c19e8f4e876f02642fc85ed2706060c0c293251e160edc2b382f91e9e3d647958f3d262e) (q (ReplayFast.packedGroup 6 0x6340444105820a0edc97b4105820a0edc3a586ae835f0fdc22b4105876e06bc082932c835f0edc7b781af020b0edc08293771ee904161db8105265a041433881050acd06be13a8f7a820b041400181af06ae15d42b082dd1e8d15d61db85750cf609949b98f508cf710d41328f508aeb4dd47b841af820a0edc0d7874b020a06bc9c4810504ce06ba11ac55303ea1cba0d7c3b71ede3dc421a935d2681041621c83b7035e17d42f686350c6e0eac08285df0aea4c0c9848569046a1a6c7a5854f267e39da2bac1050aea19c69d28f288aeb04142b342358b8a1a6a082c10507ae06bc2d28235067216f42e085750ae636f492a8dba846b04142b086ae820b0edc11a93a5020a4c0c7944105886210dc11a93a507ae0eac1db81af000617b42fb867106ae0b4417384ab020a098c33d8e330462338233dcf7909163c1a082c3ab1ed23d947828385020a122c34a93ad076119c61db93c5046a4e9433d4235876e08d4338469b9d0e39fc2d88e788ce3159c3779308846b10dc1db82350d363d6211ac3b7046a089c13fd36f04d63d2a11ac0030d5e0d4c1ac843101360f5c1db8c9d047208d40d4823b1dd209947a98f3b005e018433686710ebe1d3c37586b3256609fc2a692f49dd30edc7b98f3f070a00bc030866d0ebe1bac7bb83b0993b4db47ae46af876e1abc7a786fb84ca3dba357c3b7268119ee1db84a98d5e3d721dbc4a9076e4e9402b8277000619ec37d835306ae0d6416882e7193a3d0c0fe826f00063d9c7968f05015e049405c80a31dee01bc0b18eea993b3ba41378c9c9ddf0c8c3218cf8993b32747d384271f393ba67b384271ec5327621584351f3519ee25483b7274a06bc00183ab0df60ce41ab931505ce19ec77481fd1dde327479e826f1f3119ee37d83b700060d5c17384a9274a06bc33d81fd1dde327479e842904de3d9a64ec3ab0bda17dc27084ab19393bbe37d83b700060d5c17393a504de3c1264ec48b1c6616d471c467b875617b431a85f7086e10ac2e7851f09563d9c7868f2b091608c471945cf886e10ac7d244a99dde10e41db93a5000618d42e784a90ac207f464e826f1ed112a625485cf076e000c1a9931506723bbc21c93a5035e18d42708f550a3e3e5c9ae85bd1e663e4c28688988953173c1db800306ae0b9c77785ed0bee0eac79c867b09523ea425384fe89534c542548f868cf7173c79c83ab076e000c1ab82e706a64c5419c8eef08724e940d785ed0c6a17dc2708f550a3e12ac7cb8f2b0b7a3e4c144889f045e1f522e7ceef076e3cbc77783b7274a173c79483b7274a4ef4254c3d7000613fc27d847b0a0212a22e7c3b7274a3ca41db93a5035e19ec79884e10b9d19ee1db8eef0b8215342de85c3274a13841eb8439035e18d428f867b0a1a4ed444c8ef89ddf0edc9d286fb262a3bbc7a381fd1eab09bc7af4f47886a3dfa777c6fb1dde07f41378f39876e4c5479c4f3d9f523da2777c6fb076e4c5421b8f870bee1bec1db800306ae0b9c2f683ab086e12ac21c86350a3e4e940d78eef1e5608c47418e6509ce38ca795ccf919de139c6704f0b89160402777c5f70bda0eac25584390c6a147c7968f050a1a122c71646fb8df63bbc1368f7c9ddf0edc9d286fb1ebd173e21c86350a1a147c2e746fb840a0eda33dcf3104da3cb22e7ccef1cd6399411883491ec10ede2e7800306a60da497381af076e19ec37d8f55015e3e2c9b380a31ea607f4039889f0b2a3d2237dc5cf035e0edc33d8eef03fa000c1a9836925ce1bec7bf8f83252a02bc7c080a300e6227c2ca8f5e9ddf000c1a983691dd34d9c7c146fb8cf60edc2e7800306a60da497381af0bea17b41d593a903fa15a42a78f83113a02bc051467b876e173c0018353035e18d421c92730a3e19ec7958f590a1a39ac73288991f2616f473385a903f919ee0018353067209cc7cb828d0b790ede1db85cf03fa000c1a9836904e63d321dbc0030b9e0d4c1b4842b1f06173c21a800306a60da47bf85cf00060d4c1b48f4d0b9e10c4001835306d209ac1db8f81070a4acc001835306d206bc37687610df6101c20b8f5f27563bba2e7c5cf0cf63e4477493670acd3ba62e7867b1f223d3c0d785f50bda109c2158f8d0ad23e5c2a78e771cfa16a42ed8e788cf73ba433d4ef182c63c2a774c5670b9e10ac1388f548d171d8437d45cf8b9e10e400186350d16327629084fa8de701cc051468b8b9e10dc2b345cf8cf6173c3458f8d086a159a345c5cf0ace10d41388f508b9f173c33dd3a90acd173e2e78f4f0ace06bc2188f8f070a19ec1db92b28cf71bb43b086fb080e105c1358ef127563d822e7c5670b9e09c47ac84811ead173e218809b07ae09b41388f471e920e149d5823507623ba411d86f3082e4e4498b43b78a9a173c2dc41af8cf606bc99383b70ac24c0a1dbc67b193a3cbc0d7c1af0d163cf41db468b8d1606be95e80030cf613ec0d78f9726564ce497bc00325ed4ce60d7867b193a4dcc7c6532b8c6a16f42e88520a4e749cc27d4c9d8cf606bc9938c9d0ac23e5c98182691edd327699381af193a4cac993867b0b7a17347aa82651ee94cae99392bd000619ec27d850109fe11ec0d783d726564e942548f97260609bc7b0532ba64e4af4001867b09f6140427f847b035e32741eb84a8a64f082479e532585ce0d5a7ccd3a509fe) (ReplayFast.packedGroup 6 0x1c42343c74f0d0d19863af86608cb31d7c32c46df8ebe1be236ec6df0db91b4636f86d08d7f1b7c35f471b8e3e1c7237bc71f0ded1c563a287388e271d1439946f58e8a1bd2385c7450e4d17ae3b385ea8e0f1d9c39646d38da61c1a374c6d30dd11aae38d86aa88cb1cec23247098e761c4a352c73b0d4919763b0865c8dc71d8437145eb8e9217aa26fc71509bd119638584648cc31c2423240098cc2002232fc65f0011197632e80088cb31964004495b92b64dea768c6190c653b3e02692969d9b0164933408f80de023a207c075081d07ee02b81fa847301cc11c423380e608ca11bc073046d0f1602c83c482270154089411980aa046208dc055023501b6029806c810f01bc043408d80de023208bc055022d045602a811482af01c40ab415580e205520adc07102b50f1e02c83c6879301641e443c380b20f0a102c40104093b2e09d93ae9d930e4493f4ce380ae490265bc0031dc532760018ede9853000c76c4a3180063b5a4aec0031da9241e0018ed08f9b000c76646fb80063b2a375c0031d911ace0018ece8d33000c76e46858262066233dcf3700b919e628983e126fd19c609581611e6e4d222e7c02d269215d633787610d0a036a2b3c047262112a61978258879702fc065847486f300fc052931086e301641e5424786f218f41b8420582ba17e42f682052706173a10ec4e71679082e2d58e76840b088416e820502ba0da41a9818b0416091c9d592f1047608740018ecf1da249bc7698ec9017200d40b1807b02a219e4115c75f0d31082e10e80031daa09ac76b420582ba4ec4001821d1d9905761028f81040a3df40ae84a9041605242fc85ed2706081417982170c6a057431c837304550be6121803500f508160ae822300063b741338ed881ff02cc08f80fe82bb000c0ae8205040e3b6a16ec0031db5057600182dd02b908ae115808885bb0b7410e86390c6a0dd410593830bf217b417c8f8101124e0c0a482170457100c784822b05a63d32115c22b1849082e00185670aea3b3c1058f1c8aeb1bec31a86390aea0ddc2b393a50ce23dcc79a8f6506b60c8c65d8cb50dd64d347d185a90b6232dc2bb8cb28ce3159c2ba86350c720ddc10793a500063b5c76c86b31da115d62b380030cf6159c00186710aea159c10387cc8faf0ef425347cda74a000c7738ed70b2a0c8c6714575a5de159c00185750cf7081c76e45758ace000c2ba8671840e3b7a2bac5670aea081c33845758ace4e9433d820700063b5c19185748e9706249944747808a49a22b3c5670df7000c9c2422b84560cfc62e46ef886615a2375ccad197618d47d084e50a3a32ba359c32306b632d465684031951159e2b393408d1300fc052931e8ce3000c31c8ee724de3b947688eef1dae4eac0bd8ef11d9115d631a851f000649bc7728ee11da21434677422b983608ac60945678006057411082dc8ac302bc202c42901450b7600182711da909fe50b8343146108ae2018c0e82bb088476e41058e761a22001c405020a09fc0018f5b2605000e202810504fe000c1ab82e705a20d4c1ac93a500ea08ac0ac815d0aea057c05884310ac209bc0fe422b80061014338827e820b101413f800306ae0b9c16e8353274a18e431a837b0ace01c4001815d016205640af840506ae0b441a98359020a085c02d86350aea3bd49ca856104de08c411581fd12aa241c33d84370512147c4a8895d1f3e255a2b3c40500060d4c08282170ace3c64131823104563c6c33d86b30b7a3e4c14487cc8d673c947898eff0bda18d42fb8437086a3c9c255851f27823c82338c35705ba041478e45cfa73a236c1b482f484ff101400185f90bda0d4c1ab835905a2173c038938302b2057417a815f004202c41b4823904fe15822e7c40500060d4c0828f1704ca4da478d44058b9e101433884a91e9d19c620285cf0df512a69d284a88b9f173c33893a51e051a461ad81968ce310149a045cfa6c21014001809b0b9e0574010823909534f1425445cf820a099c78d45758c721bba2b3c1051e2115867828c291e5910161048567020a000c31c867b080a3c7c7c8807102b2057400b80c10dd604143eb8f1f00e2000c0ae80c11dfa04849c08431086e10d47c78f951f1a0e143594405a752101433d81050bda17dc21b84350aea158479285cf27063c34255848b1c720d246704575886a026c13686708ac310c404d857504da15822bac575274a10dc04f809b00061d1c9c1815d004202c4060874b0a9a4acc378826d0e763da47828efb0d22122c78a474b8bf217b40fd820505e51d1e2ba93a5020a09b478c45758136000c2ba815d004208e413682711e9115d608282711e2d101633d8105000618e42ba8f1f1f2201c40ac815d002e030437581050fae3c7c038800302ba030477e81212702085c2188437086a3e3c7ca84051f191bbe038815902ba005c06086eb8dde028a2bac26d0cf6041400186390aea4e947b38f1900e205640ae80c10dd64e9c377c0a702fd1bae0828f1927063c14038800302ba030477d8121005a085c2188437086a15847b48671080b1014359c3d709161abe02f869b87621a56983866c8cf710ac9b343b780e20eda2bad3a9013609c42ba4671820a000c79083b71ec515d608280031e2e0edc7a44561820a000c7918f65076f4cbc0ae418d8e8e1b7c36e83628113)))) (q (q (ReplayFast.packedGroup 6 0x2649c487a110020d5c00d80990226046c3dd909f0f9201bc038937f225d1eee18e88bb0f911e9e40087a127121e9c00d80990226046c1a787bb11760c7c3e445598ab218023ddc7bb21231f2426b88a6a0b3052c89748b1866641623ddc09b01323b44326864b09f616f445890910f721eec3e587c50f8613942d49226a123052c84848b180ea01cc038912d226a44dc89c91252276142c2ca88b0a12322ac41b88991146227c2d4819322b522ee09d88ba90230c7c76848018f4e20049c484d7102141c633285c6916b167c12e48498e2a1b3a408c8b50f491fe64248811067e1fe2424c33b068e2122400c8ab068e2002833c5270a7541660ec825e917701bc0388805917620123d0c0990036046c3d08f728fef182c3fb4f3fa18a059c84848bba0b242a40b3907090774a8c3b54805a0ce44923efc7df05ad1fde16b862b0fbf19a43ae47a181320d5c06987a701f21f7c3d088010fee0cb49d087ea8f434e2440287df00360264089813b27121e9c07c84d701a620ec3d5832d0f424e4445ac3470f9520ee03a8071067644bc26791de8fbf1f7c9c4801b0132044c09d80d30f4e03e41ba87f701de201426b87a10f560cec9c8480589ae1e923fbc01b0132044c09d9389100220143dc47df80360264089813b27121f7c3fb880111321ee432a8805a6ee20da3fbc01b0132044c09d93890f4e026c40287f70f76195432887ab0b7a1f2c3e2833b23ce16a43e147f7813601c49bb814b1076194c32a88b50b7a22ec1a387f7116120ee04d80711076194442485bd10860d1c89d85a9107d201604d80710f4a20140a586550ca21fe42de8811101a0cfc40587f78b5244ea3efc01b0132044c077850101324e243d3809b274e1f7c3f587a102961fdc27d834709ca3cfa9d3c0d30f4e03e4269880127434e441a388aaa713006c04c938902254e56198817aa723182c14e82b50e720b5a40cc06f00e205ea3d3c01b0132044c40c87a727134ac408d53858d2e1daa7d2c32f1f494e061d18f0c9033135c40c509f8c32193c3195067a13e05ac833505982c2058c82c537b89ca20629bbc06f26f64ddc9bfd08502c6451a9bdc071225e4dde19d834310554dd6086846708e6129425384331e3d4dce31a81b7836a06dc300536d81160cdc988536989fa025422c53678342196278fc3891e3d4d8e0d081c8a6c304a4081535d814e092498f534d830605529a0c60d0c8d4cfe2138456a673491c939532f808601b23b2c7650ea14cae293925ea65314fc993d25d0c510e562368499072a1802977c05525dd4c5e293853ca62b3d442cc53098b924c163328758a6073d6492452f78a4a14a464552f588ce129a977c05909454b9e015841700f94b662688406a21b0f841ee910ca5af0e2423947458e8a19f295ed3a100f54a8601d80da8aeb0f7c2ba805ea52f033496e52858cba19ba93fc051004d49ce298861f0c0149be04b85bca4d30604063811aa4cf10cc1e44f95885a3e52920c2a3066a0b22180c61b060218ca12ac255014e4c7a8e6d2a10db146f611785a92379472e1a392d6a35f46bc1bd51b5a4a219128d7cf090a414616292853a9f5315547d3c7070e413e96140837a9f470764163431181de0c441644fa18c9e19027cfc0c102a93e6e2d486469f33193c18e86329f2b0e441e24f938a721c4439b4f918c9619027c7c6bf05653e362f385389f17079c1664f878c4212aa179c62105e53e0e23384769eff0e8c23c4f7b8caa14627bcc6510c813dde328844d0a413dd614b834305ad3dce23384749ee30cb43204f6f85460b2a7b4c32d05913d9e36692a104513d96310810d09493d8e329828d06f51b8e37187009ec31d4c3154f5d81e211da7adc52f0a5a009a7acd38f06bd3d5e07982cc9eab07841634f53835208da7a8c7550e6d3d3e14083729e971d543154f498a4e166a7a3c0a91e87012c9884f3f82b244e279ec16b00f53cee01883d307661a5402f4f399e6e47441ef91ca9e6f0f4c1ec91cc9e6b060406381549df701ec77d81989e670604798c13b02253cbe1c4849b1ddd3cb6025931e9e5714d43004f29872a0e4c3004f27866a0b1a792c42707893c3623384729dbb3c3476e91b49e470a8c1634f2188660dc278fc3ed07893c76023931e9e370db43204f19827603da78bc18902253c5600593109e274c6c9824f0d84d63c322eec5dd0bae1902788c0a70092094498f4f0da31a3b7610f8edc9e13062c2b04f07831649ea782c51308853c0e1bf83b09dff02fc08d4efd830e01549b84efba68e1a8277cc4370b7d3bde17582e30c013bd61f0851300c63bc69ad81989ddf10cc1e14eeb85320c92774c42100f93b9e0b380da9dbb3b748c2826b235d3b9621383c29dc70acc35b86d706b93b8628981989dbf109c22a45d98bb2174c3204edd84c609948c04edb812a0d4a76cc02507513b5e06d8ed5820a197a769d35900c11d9e2f586b48ec70dfc1d94761830e096e05f811284af096c31f82568ebf008406482c903d91d5e9ac805c8e9f0e241d44749808e023a3a2c68701b51cee36e835e871b0e3c1c686008e731b0435a473385ee0452398c4d502a10bde31082f085df0bbc2f982f68e5b182c9b1472780b24a12392c05925b11c7e001926e8d2f1d5c34b471d8eae1cc2362c7570d891c463ab87248d631d8c35846f98e9e) (q (ReplayFast.packedGroup 6 0x21cc04f809d00b24324919847308ce13da439c515063a21cc45b50c98a2a0c7445b904b097e12cc3c6888901de3ffc3f688b90c422e1c40190758ea61adc9544873879a006400583a920ea21ca84ac05900ae468484a919ea0eb160c2b888b3115e10f430386290eb219942e385ab1171412e825805900a63f1c83a90c907c2432a83ac05300b2412c7e3805521321bec1e6809f0126002c86581410252509c83a936d216941d602c90a3215a05dc83a905aa097412c1ec8f73219a45f604f809d09fd42d62ec8456a0eb058c3b8504b9ee64f8c02980551f723ef438d8fcc9f9717ac3a8471b824e121c3c34515879a027c04980530a02448428a871b08aa3f2a38dc5010a2a0c748909439079a014ca0b904a8cf717ec2f784a68a2b41d489083cd216a0f649ef862d0eb61d7438d86dd0a2a136c10c809f0126115402b8055223646948be8125005e19eca1e827106b9475610f91d4a87b015c13291a4a7bf42d41ec907522420f3404f809300ae4f7c22d91a5043e50ee13291d4a7bf42d41e99121063a15dc46683af287622442c188c10a4a3ffc47086030c8a4f7c3b4543b87b20f3404f809300ae153c9c4c455234942d685a831d271250e625c84bb0f3603a426d87c6a71344841e6805900ae48b48d0938904e648d2a16c61d1ffd42ee35b82b8a16b41d489083cd282e015c85a821f04ca42ea83ad121079a027c049942d00b244841e6809f01260f6483a5437a20204948a7542d88aa480a914c3d323d944a61e69416a0eb11548fa4f1581263c52835d06b2252059c83a506b82d605848355121a85a0f741f09121087611041e6805924520064005887d286b160c1d4509d824a4272a19c05900aa435409090aca8634f84316542f8c0a1912a16d12100b2014ca1685131ff150b6890805300b24112a15c019001616741d45429867e4b42a13c09d002e4b72890c3d5283e44828c0c2c1066203a41904feb8d6e0aca7d8c5250a713ebe8c0862c9f573ebc7de8fab02c63eea7d7cfaf1f62059c7f54faf82d605847d75425838614fa3a2c74500f9508e8cb902aa8430cbc144837aa14f015402990a6a81b1634447519787ae0f748f451638b421902890c05900a6413c1eb9232a22b1e3422087989dc70a5c7714f3b86fe3cea86cc6191ffd425602c805700a60f541f09010a08f1d9c159503fa26a14e280bcf8f23090c76a0f831c9faf015c02a8053202e3f5c0979094a02f015c029812902463efa7ffc05900aa4bd218ed4210636015c81f91a900aa448418e8fff2842027480b9163024a0c2c3bc82d306aa488a81fc31d284240fc823831f1ffe015402c911507b243642c8940ca08f0c6ca10503fa8420c6c18e84871ffe04a4a1090170616016404e805723461de416983552431405e18f94209fff016402a8053209e3f9c2439046863b015402c84a3284202740298889202e465c827831d10663ffc3c3830d06aa40fc3ff4fff80a606547ff431d80aa014c7f3831d0f0e049c7ff5197a8420c6c02a80590946224c4449421013a20cc8cb94230f0e0c341aa87ff0686442aa11c055032a43628cbc05500b2128c419942111120c7c3c381950252458a80bc05500b2128c449809d00ae014c8d4901721d604a43c3831d061a20cc1aa87ff0686465aa10c053283e40cca0f9420a45f1834a11511d80aa0164251809f0126116c91c911d245e0f64243884ea84716ac94c542180aa0164251920923f2440c1ec84870b22213aa0fc09f013a13eaa0ed031024e3f72853d097214e3f0c02a80532837047c7ee50a780aa425c0298ff6a12f429c092812b212d429e853812121a550660929150a82f027c0498454a07f01540298fe705a640faa0ad1f90a9e4832a09c343257250461ae940f8dba1dbaa06c8570efe0654416540b80ae015415182f4a813015402990ff205e04948a65389813e024c9c454078ce61bc41eb83b1000a017aa02c37f07a20ec2a01ca87095e2a7aa00c4431da61c0a9ffc03f014a01b29fec0130032007c01293fba48e11da37ec413080e0e7437286fca7f34a0c1e253f7886a0f129fac0970b814fce1c58410a7e302d40b38150a7df030c00882a501ed4fb67ac862ca7d714649779256a7d30cdc9cdd39b02f54f9e06092dca7cb00640058f7707514f8e02a805302814f863a993df8e4614e29eec6070c4d4f6e23393d98c421802945c65525154f5e23a93d588f211a41d453d38c364f461858632a79f149c29c53cd8c4212929e5c39b0a714f262dc81fca78f18fc78ec17b1e3a05e29e2c62109413e367c682b49f27149c7c98596a7870a9c07182cca783169c2948596a77f0d0c1af53bd8096023a9ddc37304ee17229dcd1f3206a0f4c8fd53b7a01a46241e9918aa7671c443a053b18a4e14ec7c7cf8f0e554ebe03780730b42079c12f53a983b2095a9d3c1d9059d41f6121907ca74310f42e353898b9a116a9bfc5f10c654dde3d3915b0f731ee426a87b0a44f01ac0a251b9a4a2191a8c0c7530d6e08a28adc4dd09ae21c289dc45f268544d638586baa25f0a5c06c82b4a25b0c6418780f6a24b01bc038817c8faf18743eb478589b21e12878c34724a943163a986b7270d42a604c807506ae057245dc22f0b31200630b8b328f7708bc20191b921e20b4c8c0459b8a4e08bc201859a8f4f0cc440c47a18f4e) (ReplayFast.packedGroup 6 0xf64874821f04ca43e21d6c05500a61f3406983cd1fca0f541e88fe31fbe466c1d6821f1f5a3f6c836907b25de3f9c240902311224256326851ca04701540298fe5097e408a83dc05500a63f943e680d324e205047e98219025a05ac7ea877104860cdc3ba506d9ee64dd4240940c9fc305ac7f04ff9a592191279bc6630c59000e28a80d327c641ec2e78ff907ae0f640018057234a145409090950a42173c13291d480073fe42e783d307b2015c001919d27be3cda001c5cf0a2a3fe41e683d9000603fc02b83ad20da450410f8265228941b6090942700a6034c02a814102ee1dc40b5816120d94256270848b25de1e1a83dc3cd013e024c22a907b00aa0164844d41f094541ee2e78ff907ae0f6404f809d20f6122c27b9238a0f714547fc812120f53fe62e78ff90a2a048c24380d31ee641ee069805500a6408e0a087869ff3408c07f471b81a611e207fc51500a603fc38d8121024640c238dc5cf00aa014c7ee83d9220103fe28a80d31ee6014c02a80ff1fba173c28a80d3027e3fdc38d9030875b466c04f80930016115422b936d1ef103fe28a802d00ba03fc7fc41f183da089207fc66d263619bc28a802d0b9e0f6402b8055075a453c8809191081603fc05991ff070a07c21d6c51500aa19b498d866f0b9e0f5c0168057229a43fc8c780ff016604041d681f183e219727fcc5cf07a60f648f74fe1848601ea78ac27d06c5173e28a80591e2a3f8404e80170b9e057ca1a85151fc23c547fc85cf80b2015486a80b301a650cc2e74f15a8723c547f08515025600b402c805520f6444405993490cda44a498d85010d3a50ac916507b9fc21454095802d212a14048904f1582be14540b580590126015c0058f15262241ea78ac51502be50ec0b580591e2a422410f8059002e0994138934d238d50ee0af80590126002c988906aa8730f3404f809308aa3f8428a812b005a50e43abc7570d4550e62808fe10a2a04ac04e8059002e06640af8ff9286b05548354ff982be3c527f0c05900a614547fc8fe1208944862869120a7af05ac03e4fe180a6016402a8fe10246034c0a08f730f0d3fe628a805300b201547f0902b01a650d47fc9045024612cc9eb85209dcf00cc77353d780aa014c31881410f353fe61e6809f0126115c28a805300b201547f08ff9023e034c029805900aa0f340059045028212cc3cd857f27ad50de2fd8476a86b014c02c80551fc24114a15c485281b12b4259831d116d468e98285c6a253049484acef100b901fe121807e9e371d64316436f86de3c6a821c22f2485404e2d58552a02316ac1a193409ff717fc2f984aa9e73182431545158a2a015c029901120263ce47fd902504ca40527fdd04309c24bbc02983d50902146c7fd8888a087016402984e125de015482190451fc21424242851b11113ce679c84e125de016402a9129212a0f848888129090a1e1c18f88910a3612e4444509580b2468c84a512980ae0f641eb943b2349404e8948515202213849f2809f00a6006480985cd0bb210440ae9351a6a230a29f2c63d0a394dd61e6809f0126116c44485c309725034448504b8caa14727fdc50b1ff5404628a84e125de016402a8053043e40448158fdd2062051438d8ff6a0231384977805900aa014c80891f721fa121409481450f0d404627092ef00aa014c1ec910109160514a1b87869e7301648088f3907b2403e1eb92029e7347dc28bc3e123e914568258515201e3ce41eb83d926ea145c10f92028a2f0f341e983d90a2e000c049805500a6005c00593df2336190410f81450bb64f941498331065a03da9f2c01700160ccc19b80f6a7bf087c8f75375a01e145428b8521201e3ce41ec83d300ae4f7c8ce8f3784ca3cda8ebc1c30572474e89a853ea16b027c04990b49e73145480785170a42016479c8057234247dc10f91a384ca47428cdc09f012650ac22b4f39a01e0f7c28a90131e72468c8cd51cf8c424dd28cdc05900ae09948cd4f398bb6016479c91a38b064f92809c093079a027c22b451780b2468c8ea9013239e145c10f91d2a39f016410f91cf07c247428eac3d707b2475c28b91d52405475e904821f23ad468e02b91a307ae0f6413291a90a2e46928d1c05900ae09948d185172129404e8fb91f907c2145c8fa500f8a2a0164029900f2022404c84a821f04ca407a809d0112026408e02b8053202a087ca1c5013a022014c04e805700aa0f548098fe30a421954326821f1ff6408c0939435288250f4a1f8844a88302740298847287f0d6c1848355207550f63028b870ea249441388648a86b1df43ce879b06b640763b28b86a0230164029902b20620f54817500fa87a024c1e6809f08ae016402b80530032002c80e901107a250d4807501da87a024c1e6809f08ae4f7c02c80530bb6099480e83d1203d50f604983cd013e115c02b8053202a176ca1cc26520494f7e04983cd013e115c00c800b28694e262cf8640a36b0c6407b504f80a6413c614519f8c1644769a592a8a19b08fc1219002a193090480c504f813e015c0298019082221ce1028c9c8aa30b04320451590e614541e6809f013a413c1eb83d90aa222bca1684fd0aee44722a8c3cd013e024c02b85512711413e4398515013e027402b80532192413c80a8551115e50b427e4551863a22dc2a8854f0c4e1d448da88b890e7))) (q (ReplayFast.packedGroup 6 0x2fd42718be69253139c2728bdc924b249449484b717bd08461088374924b12f42578924979f55645e74ff98b523fe2aadd31f02fd556626c84d31799555e25e84af097225e2aaad555096e12fc6d1555592fa12cc4cf5155a2aa487c2899158a2ab142c2849154a2af455c90e850d2445554e29781b8a8f7182c3048c2689574a5499e947b0955554626c84d3189d553e13e835caa9b1354733554b935a13544c7554989b238aaaa3c4d91c4d55162d4942ea347468c960554389b23792aa0c0e902fd54be22f85e92a5d54fe2ce8f90a823504432350718eb210f4838553d8a5e14ac9fc553b89d250baa9cd309170d54de2d585c6aa6b2e1c3a89251098e535aa99c23d0b9154c62748644aa5f4b1423b552d81d23dfa598cb4909aa2cc2a95cc6f09aa3142a94ce2509ba2afaa93c3af20255496220860d0b56139c94c55238386181492f55218716103a965d2cb0571497e5c38feba4be1d4c2f38fea9f1f178c7c74e659cca13642698dfa9ccb399426a8e06aa3b03a423c54d9a9b25472a8fc4d91b31536626d94d8aa3b381c26e8aa2aa37136c5145519895e12e46d4548d89ca5232a8bc4d909a637daa8ac34326f9519e06c818f28cd544e5f984d517b1382ea8984d509a6382aa89ce6909b237faa88c61f0a661802748ce7309a63a42a87c4e909ca390a5e7cbcf09aa2fa2a86d50109a6542e26c8e00aa130a5c967550798fa54162698c70aa07136462e55019c1a13547354d3baa0234ec26a8d58aa03134c26c8d38a9ff380c26a8e60a9fb491c23954fb89d238eaa7cc47329ef0e6499354f5a4ba189aa5bc04f07515196a3294b6a9e7034c95454f18c3a1802a77c0d308ed53b6a768a7f09b22a9aa76c4dd09b6382a287c34329da143c281835f281e4ae2a76c343249251fc3a8850729d7494495c54e5a9ca136426d8a76a9d3539c69d84dd14a1539e26c84db1495539670184dd153d538ea718e0d09ba2aa2a71c4d909b62a02a70ce9309b2385aa6fd4df179e137450554df89b2136c5024a0d97a2137450654dd80a2013423b52eb8b6252dc9759340a887167ca2146638cc618a2771c3431dc54c9e99393cea9b752dc97594d6a5db4bb499e54d989a62a5aa6bc5b10c1a19127b0c29703ea3d82a6ac4e70c8953461d784b329a218aaa69c7070ea153463ac87130aa51d9e30a8766a99f1494303925ea99b0a5c30a85eaa99714a42d89456a9930a341b954c7a26a0ae2a62d41128e1530e0e19397a72e4922a60c58f179152aea558bb6a63b4c7456e54bf8c0e18a2a5ec049011d52ee0e194b9852e0acaa5bc5290b62165aa5ac0030ff552ce0249310a96344d415b54af850a0962a56c27704b152ae2d88baea8cf0d0ca3354a981524c42a53c5b10c8d10c621284310bbd52962128410889b1134a2c473b8e761dbaa51c1dd04b152860018856a72f0a5c9cb549f8326063c4dc549d8c3a15a28e3c32f238d526e31687530d6e08a415a82971835526685d862aa5974b2c316543fa87e294aa4bd4951b7e12fc4dc5495897212f44bf549381420d52a48c19311f9523e6e184bd130552362738e2ea917063ca3f4f4b8c0a3d2aa44c30305dd3e861978fa08e231cdc38893ce9c7f12e42598e3ea90f0cec9815485800621aaa41c00310cd20b6001882ca903064ca3fc343260551f60018860a8f70284089547980424b72a3bc64d0c8151d62368026a8e70a1413054718c220d0c32340ff8a52181c07f52aba5563baaa37c33f170e4a9c775546d84524b2c5c353898c0e4e249e0546ba8c6511ea23876a8ecf0a5c3b392a8a8d34ab432354678d724aa2a32c60527c21cdaa31c60d0b5619126eac5a90b62375274ac5a90b623a52a30c5a90b62300a85dd0bb0ea5517e2378600a8bb13a471e545b8b624b82a2cc6510a3d4d269a48144850f0a1c13047658eca18aaa2bc3af0aa5515619f8d0aa38f0a041304dd9a38e3762a29d251288951462d492e0a89f1afc15a5075a0ea4922a26c6bf2551512e38a876d0c8d51260f4854aa88f1d545c354458b564d02a21c28920f51f8600187e0a883181492f543f832225aaa1ec6bf045150ee0358140a87316a48785435980616c460451cb8c22472a3afc0bf0ebd50ce2188410a027183480946fd87021bf29b4c42926d13b9e05a8ee680ff00d403f5363805e4d8a79ec0331e794e8e01593a282ab06140aa53d780664f5aa10c65328414c960c3932486230cb4188542b86864ae29b6c0a926d93cce0638f32a84f056c0118159014210440c1815ca09f014c827805712bb09944ae541f830a033a9d7c333275d50363268ed082af06140ab53f7812e08dc0128410a7c31d5431453dfa6fe11ca9c4cf510c554dd62e593050c594d362ff82f4a693046477f8146a5b702a404652c9831613ea79fcf3f226d4af630986090c1e3afa938d1850a76149c70c51d5a38e375c2d38ddca38f16ac2d48dd29fc700ac7f1519d892a4b6a8cdc1851f3d4486300838d222314cc0134ff98c0a3fe286ac3891dc941ee32985dea0db0e042098406a047157c9fb4fe7815a0ff40364fe3a57a0172067c0cf25b93f7e19b8fad8ca24e22798c0bf05b63cc27d4c525230a16ac7d446e3873a1b8c22145cf808a0fec03645158c0e14949f08628875b149407fcfcb0c51000e02a80570006173c28a80ff075a) (q (ReplayFast.packedGroup 6 0x1e0242cc78f097e2162b4cc5fb08e55a5e26a88a690a312dc25f8850ad2b3bcc3375693866205fab48c4e10a395a3e19f8932acb3188408684a6acab062c1a9550f874e5962882c2d3220939a6a8796551cd159beb378d8cab0f4cf40ae54478c42561a95ed2bd288d51a69fa85dea83708e412f517581d214740bb941f08e9037e19a817f02f6037c8ba5097867e51a49c34fc3a12e3fdca0d8fc2ad1b100c97552fda5fa036ab3dc43102b947ce11e835ca3b70e849fe51b1a36233bc26a8cd2a363134c26c8cd0a35b08f4775517580e2009a8b5c63d02fd41f68d6907d22d545c68db91c3047e423a841d1db23e2190c8f9508180ea59ea83bd0772362420c1209174a0ef41dc11e8243210141de83b823f22e12b7e1a1833f15bd4b8e61492e302b95a2e21484fcad130cec5c6558d812a5632b43c33924a95a160c08114a10b46fc842824322ed3ba601b8ee8ad070514086818706ad5a060c080c7022557a671b95e91cad59de827817b02fe01c4b3b80c126ca013c0ae967b8716009a857c40f0a5a0e2c2a5509dacf642bc84e8fccacff02cc080567d85120982b3dd6791fca04ac86b5679823e04847fe5677804a008496e9301014259d6208815c872f0e5c208567385ea0bc40c381148d731ae415955cf812a573a7cacf9524fa1282b38c4330789054e0a981789eeb18447ba566f9a420cec652566d867e0d7a9ecc2a327b11cce39982eeacd7478c904864324151ce6a5c87391ee910c6218933cacaf470c13291908fbf18143ef92c0ac6f58dcb2b5669867e3032b33c33b1a35555e1c49660aaab555caaa566585ea598e0658600a8bf1884a2f5661854a0a9c0135659866a0e84b2c565d85525972b14c0572c51597e0c48144acbb0aac013565b88521152b2cc0f32ca147168c9826523893bd60988ef4acaf32e41a38c34acab139c71b5653a32209cc9055651a7860b341528026a95730c42d88c2e976352ac5d8564f81e60b3a449c8b91152138c449564d8c4211bc1558600891b1184274848cac97491c01380e108e94b5631092d4ac930434177564781ce0b3ab22c5ff05e1590e19f8343182158d6a3896350c8d590621e83e2ac7f478c8e1835b229d58f619f8324ac770cec4b055a1ab4226b4274899eac7326dc27189aaac6f0d0cb1ac33f183d3e1e0888f86ac671b143b55631818603143004c6b8c0a31aab17c299052e3052b16d0c5170d58ae19f9444ac53015404e835305dd589e041817aac4b028c04193e8a88f181c729542fa88e50ba94cc5a92531588e18d940cac4339742598de0ac3f34d42598d56a44f04341849226ac3b10e4290561ba9ee11e2b0cc7690e464f3ab0bd617163a12fc4855617896612dc48450478c16411ab0ac5ff08e5584e9348140a3a7474c159561189aa3672b07c4a71e2e1282b06cd25184603ec4b1560b986225bc07d8d50ac132c6c26a8b1eac0f366426a8db6ac0b2ef426a8bb8ac07149c9e556019c5257fe26a8e86abfb18143058ca2a4bf070c92f4bef97e213545eb4bd597aa13545f755fb84863f8aafccbf509aa2f6aafbc0a91e5957d632693d2abe726d426a8998abe302541aa4e239d02135471155ef83ee0bd2a00c413280157b61c483c6abd7149c2cb485389aa214aaf4c4031be1123e274848eabcf0c3c7b155e58caa168c7b855e381f64402af0c4e12855577e3059326abbb56e416355db86860d72aecc5a926124b02247c461091d575e1cc8514a8af169ca2b4c0796e2070c6034f25861650321cac601094e0e542ad8f24abab022c29055d384fa5042635c60f0c2231aaae8d40f0c8d573e04b84feab9b26e425b8e3aab9712bc25e89a0ab9313645e855c7838652c498b55a789a6569a255c40d09555716329829106f5570e98f817a9f1f3e3c29d55c18c3a1804888c531222156fe25b89c29c1b135470647658c0a1d9278dcf1b0a75532632994c89e974df47a5876aa08f070c823845f03860a5c15986bb0e164d0c29e55bd84fa49142888362ab770e6423c55b9839e077c01355b786323d8aadac46d24e556ce26a8e14a7274e4c2214f1b8e163c6a388c7112b3d3d863058f60a4bb189c92e9066a37346e439e54c5868616a4a6255b189aa379a823c297208d56be63783431cd555f6274942a9d2b3a54abe8e9cab5b0a5c30b8696ab27070cac955ab829205e2ad4d34520cd3e667cc85f1255d569e26c8b2eab4b13942738e34843b139410e55a3a8564ab4a5c55a189ca139c4ce544ba896567e2938598a763070c9d8418d831a172aacec27d248a566e36d835cab334ecc2e552b7a56e565e8e682b4ab2b0e341d45593852e405aac8c4a5094e10cc27d556b8c1255aaac7c09709f91b6e33286daab1b028422a558b832a2432ac4c0cb022d561e2368600aa6b16a4a9c5465aa6a519297dd2fb0dd905f6025817ca53b1184271929cab0b16a4a3855838c1a369aac0c27d0b9155fe383873caafb169c74b557b8c760deaabcc5a90c221912abbc319028d55d62d485c6aae709f43315315a62a18a27e5c6070a523f2c9ee5571a52a1282ab7c5b10b3155b614b860b05a955ae29485a729a155a6001877eaacf181430586071931559629781d10a95558e001884b09b2215aab0c42f27e5557e2578bbaaabb14a42d38598aab3182c3048b7e97cf03cc23c49299252) (ReplayFast.packedGroup 6 0xc6428e96f3048e4ddc20256f388520fe4b78c28d08ad5bbe8c582d323b95bb63a385208d031ba434056eb954223ec0ca8a54ad0b29bc53184e514c149ae3268520a2af06249355155a2aa455a063c0c72d094a3e020928eadd3046408b8095001e01b2b73d6e71ae225d40c88a5aadcf5b9c554818f13855b9e0ca819312013c161ea8f04adcb4ffc11244a98b3e12a2b71c13b2dc302fc08b56df830e0462b6ec10d02893fae07782ce9f1f3fac2f08f8e9fd73fac31455b7866256dab6dc05103d95b560698f729e9712bc7a553bb897a4c0a9d9c0f32481191630385b10c894e169c2864889d713ac0a88ef30e31497e2d591852d961c8c19c873f27752a9e21e839b1417171c9d9853893df33ec1a38c7c8b3b294450596d50b3a2a9c2c68aa50c7618fc55089ef0502170c2c385a293df0c6c1b98339288a1db492f8587153d1676b6a8aa1141616745528aa313de29d2b67d2552d7654e24f7cb870ea61d6439a866527821054a9b459d8b3e16744f78a9f154616c4b6796d98ea62e1ab6ac5772da95b5eb5d8f9aad9f1cd4b67959eadab2a942bd8aa70c0a15c454f8b870ea61d6439a8665154629d4b69c5a9264e57ac20985c6ad770ce4b5d56d1869a091ab64c33903de0bc2b62c7130ed95a1e21e9536a7730cb4b43525f8b56149438587130cca14e480985c7079e16445314a0b94a24ee43a987590ea21c8c3329251141615ec18d864f1542161c54f858d154a16aca2291850b920ce413b8373065e5b42505ca3b14162a7c553834924aa160c55285ab0ae22a82505ca51154e18149dc875124a21d6433296c5154a5b244f7925f14160c3cb6986470b920ce413b8246ada75b1455285a915455b2652896c5154a4ee43ac832f05025b2455156cd8606091ab64c5a92ae15b169dc87530e46163c2bb8a63154214949e58a74a7735b145528b87154e15ec18d85870b222a8454f8a630a4a16acb6482770442172439f87410e461c7429c901307320eac1e983cf277240bc21585bead932e1c553857b1542161c54f85250c9e0c6cb6496d12d9a14ec196872b1476282c35f9386ada327bc0e18a0b065a0deab62c58d2d8911be23784a6ad9f08bc51d56cd8af60c6c3278aa106e60ce4b65858d15495b2ea22934523095b26140832f170e2a9c18d96c78c9e0deab62cb87154d5b0e1828246ad7f0bec963568785f63c8aab8c5270e161c54b5f853aa94316a4b43837704ee54e2a0cc32f0512194c1bb5305a4fa55c239cc6110e714b4e268912a9077184441d92b88933126424a81b6a353121ca024405815a014c0c58404a1d70e141d850e3816a05422bac02d0ae9221e09290e2867b0cf41ae48858c1e20ec9be486f8292222218ec3ad110a0eb44378887063a027c04e84fd10ae0eb402b84af235209c43b250e981ee3dca873c343203922e69568228916f0cec44448b383e61552457d103283240ca456c4d310691ede26984db0f6d225e0748140912714543c8488985320c9a437c4d910dd221626c8884910f0eb444984e709ca221a42bc3ad09b222023f6c31902890eb6a5088b7075a22243f688af10ae22cc45c85ab285e138497748578006163c42b481ba60a18a2401c11f06bd0eb61d688af0fdb000c2be88568f1b17f42f782f4875b0eb440194a1116e1824001862910ae1d4c2c48723115a46140dd881b0f1a1fb241cc2990bd5206e04e805700aa0bf415182ef25260d4a3c6d4a1116e18a43a987230a4a14e41cc8751103611fe35b82992a5e17aa1d6c3ad294222dc304805500a603ec3c6847f062a18a43f68753052e1adc96982b488ff11fca5088b70c12015c029822504ee528445b805900a6000c31488570eb2163c2c48665116622b428a85cb09ef0e6421c83fe88ff528445b86090376000c31488570ea61624391918511590eb6a5088b700b2015423f9113096e1e3430490fd06120c5440187ed052e13dc06983ad08c2225a27bc78d00aa016487e83150fda0c24401829729424b3445b447fa94222dc30490e709ee0c6418483151072200c3f6829721d2120423f83ad01a60ad435a9251285622e21d6d4a10006215c45b8f7f115a0eb42be88aea1d3439c27b83150fda0c244018297294222dc304805500a64b4c96744f7a94222dc3c684b709ee22e4138827325c1439e02a847b013e0274880848109fa440a27bc05700aa4394874805500b2015c87394a1116e182423d809f013a0c2418a88030fda0a5c16c86690eba18ac24084f721d543a602a8057294222dc3c684b721d14a169428060a9431644a5056c1853a0cec16a56bfab3e06ec1138258ad7b4c4413056bb84ee0dcaa1bc5a1286e152ab5cc1b704713ea63068fa89fc300cc7f0567f823e59fab23c3352c8d579e19695e6a49b186c9264f9d9f3a07f4b5bd29502b94ce601293388497092c7a956b587ba4a1e018805e8d5f0494a0383d7250e1a7400380010d5d5ace020806c9f470ccc7d156b1815a01ac22b56af86661902ae2c2912b8a18fc2ef4f599eb218a21b0c27d06c15ab614c96ab81b24b3ab54ca292d4f137462b5597ab2e59b2b52c4e525710a1e0418286ad470cfca0856a1821e129cb3884a4a8bf5974a2f42f3821a3d942ff82f2a5a31324968569f85320cfc35c40d18be217cc068569d86623d8ab4dc33f1721216642c84b9097a))))) (q (q (q (ReplayFast.packedGroup 6 0x8441b48fed0ead0846b768731018602c4787865506621474290823308520ddc1fb836c829f195419882110466013c1ac850106d207fc0a7819b049e08ec3ab86a1268e01ec1318265005640220a7c5492db600941d48f770b4502c6b7686fb0e62030c1198f0f023a195428e8521009e05bc1ac8501016208ec197928b029e0e5412982c30ba60ddc07b818b0036005c92b414f806a0b82058d6ed0e62030c11980b1029e0e52119d41d0262049488040b18496030c39886550df61474290816f2dda14040588359006a0b841208f0f023a10a4027971106da0cb407b8021046e08cc80d40b18a020d64b76816f0df61cc4061824b006a0b8412080b11e1e013c1d18f770646049409390310b460dba191c11d06463f647ee830f1f990c8e1ac8ed285c33f5403d424b81861cc40b796ed06b214043ab88870df6030c08e8655009e053c1bd832d01ee0084b83414f81625bb437d873101863c3c08e804f02de195416180f700425b6c18181ff0746152450d8a5d1f82279c320824b14660d9453087bb14d102c6b7686fb0e62030c787811d0caa148428e842908e205bc1ac8501079a02c4170838925121d5c0cd814f0d420c8c9a382f907291d5e3ab8131024a43e23abcfcf1fb50c8e1618ecf25025bf4300414f86b2066c35093471e1e0474027837b04660cb407b90cf004258c47df96fd072902c61e68f0f023a10a402783592e220db4b89832d01ee466c01080b11fe6066c3508ef3029e08cc11b901b0646409a170c757079a19541ac850105c218fc1bd85d3110f3fb41cac3950262221a7f6c2f91fab19fc352819a85c33c3c08e804f06b23dc407b802103361a849a382f9046e098c17047578eae04947e7c12720490b86170802b026244a48794395a00e049c7ea42e1ae0e400a119c02b026244a488040c3adda3f047e487cd25c65bb40b786fb0e620d64280819f0d461a849a38fc11f923f3c061839505c21954290851d08521a7c9ac919b04661f340278f7125163fb43f680f711ca0084b83807720ee3fbc80283d922e53fbe11f90cd07b245b27f6c2e1251619547b896ed0df61cc41ca804f1fda0c647e64fed828a3f3607b8ecb804208da4f6c02101ed1f3632a8521015e147421496f0846708cc05796f0846700d403d823b05f21d5c7658fbf1fe2408480f823301720e149b3900a85c3030c7e4873105c21bea3abd0f91fb60f6487b45d3809e0b0c2a491b485c3195428e863f0a4210a431b971106ee0dec23885d308520b8422b449989aa27b2170c18b2b9e0d5c17084a6872b195428e80771f99030e061816f06b214040cf802b0ead030e0b787312dda030c3d387ed0ee5030e32a86fb0a3a14847e490d509e611ec1c4842925120d64280816f033e1a849a386a326421cc423896ed27ce126405880c302021f341ca449980ee4e5486a838908524a2402c804f004e3fb41c48059009e009c86a84f908524a243e6912109324a049f78fd5028a0db47df4fed88f6040400080b900f61acc24c92811fde09047f64fd1817204027e7c16f1f921cc4b7680770caa14743f688ef1f9b0cc49ca818527353f2632a8fc587ee14827e0c655081614827ddd63101ed3b2e01a805c8e63195437d851d2dda01dc3988189017e013c09d8f1705f603dc97493948e631954290851d017e013c398837506620cb407b82470312015421484ff021a1e842b047318caa148439880bf009e3b2c198832d01ee4ddc7dd4fbf806a0be4864807a9f77195428e818900aa148421480a32d06573a765c6550a421474214837b07ee5c42398c639081605749928ecb10e60dea37dd6ed0caa5c0c37d8731025a14747e0909c9dcf060c0ac4731adda05bc03b96930df614041ac96f70e625c0c32a819f0d461a1c773851d284e3f047e847318a020d6437d803302de04ac3ab819e8df7195429086552dda05bc03b96932e061bec398802b06b21404769c19b1da61a8a398cf730a3a3f047e68fc51f72049c7e383eb11dd1bee03b96930caa509c7b983cd21aa5bb40b783590a02066c35093470df63f1c015807d0816107486346fb86b205bc28096ed1ee65c0c7dd819b0d421a2c03b96930df61cc47e08fc48e633f3c2058fc9070a134420e84068df73efc1ac816f0a025bb47b997031f76066c35093471de60f3437d802b00fa102c39896df083a426a398c0b90e613f167e68fb9024e121c4794fc19ee6062423a846b02293efe0b785012dda42947e2826704e23f041048fbea14b102c1ac819b0d424d1c015807d00f608ec852841d21854296133827104da429410f90b1046642e2852c247041242ca7ddc3cd21aa3eec85183d921495b7e0c396df022a0b7c17382e305d6003c01196ff2cc95c561c783a8ae0f151cb6d50cf836e08da7f9d7071fe60494867571386ce5c42a13c51d02ae11d28dac3a9004646d21b6c36d2e211acea1386b2ae2317740578456ae1f121c261570d87d6435278cc0bf1e315c2e1c283b2ae1300ac02f57078262049c7e85705812a028422b57039ee619540a3851d028211d418281890197032c08d56fb801e5beab80c29d064d5bb632a96ed015a1482b7fc54107515bf62a196daadef02ccb7b56fb80460ea2b7cc3a92deb009401196f4adef047c0b5803325fa0672b7ac2ad07195bce51084d514395bb632a96ed0a42) (ReplayFast.packedGroup 6 0x567ab9bc50b20d312041d8906909855cd66608195194d5cce19d83471a6915d605a85748d371a6cad4573182f6011c0bc572f83ee4b52b96c22f2ab951d6062947491330c5407784750bfe11a42358898909316644248324ae573d6c0f3963aae530ccc0f39650a953011ca545727acc259d43005725ac86309ab91ce691d3d5c8621e9374ae3f10f40c6571da9ea14fab8dc43f0b8d51ce2cf81db28e55afe19d818f1eb14ab6a5c92ad28e10bfe19693b9009a5afa075c2a305fe03ac16556ff86125922b7bc227064950c60c793ec91530cdc0bc40678c12181c30586050c0622a471c8c7b1cfa22aca1889b7021a07e492d8309094e4b541df965d00ce0512a18d6ff0c0a5bdc73a86091c7217848939430826718b409986670eb55c6631e901eae2f0a8c17f92d4ae2715dc73e56ff8c0a181c73e84bf0afa36f2b7bc6050c0e15c473e4f8b86663e2aacdd59b0b915bc619981d90a915bb654884dd1be95b7e21c851a86c309f41b086db0b915a3e011801301ed5a0e2718e5cacdf38c42738e62acd3399cad28e86acc7134c26b859cacb3061496e50d38caa0cc41ba41fd8ba607f2505c525141508ce11990d2ac8f0a5cb5556458b4e171ab1dc5a10a9558e61d084729eaf0cd47ab47df868e0a7407d84b70fbd58de11786faaba3062c27e531583ca03d416645ef8bfa17bc1784935926a4c541a183471299529619883768ba3174414950578116004ca525055865a5afa7b3cf6720ae099410f905489df143427755c580620f7403055ad87e23b22ad4c3d700c156860d0802f00c2072c33ac6ab0ce9566646d82468ec70f3c3b155978ca657129f7c38927dd4dc61ad819ca0a702bc9b84f679ece414aac1d2ff020153be098805ea95b194429053fd87124ff2a2fc01300d93c0e1e78f02a5ff4bfc031545589160ed208dc1870235513e0649662a893062c27f4ecd9e523b32772c3f11dc949fe1c6927ea84f062408a541d885e0e5a7b3c20d20ad15767b3888884a30944afb45598aba15629f7c3ed20454fae23a92af1f3d4f9e26b8df6a79b2acc26b8e74a6cf167c14290b0a12752fca6990929a2b51546bb42e185c2345419d8c98a69732446bc833b1a19306660c8c2d068e32c260cc343067e305a570c2e106860cfc60c4adf95be2b8457a834716312b7e56f8af306762c1a98ac9352c7625d249ac9351295434e8a78ff70252434a97cc233228d4ba6b1b966ea1bf30ac1a38caea12714942ab5061825204bc0989092921f2434269890ea0bb4174120823d20c1417682e823f21bd4a9e08893cc87270e4c2394103824a040a8dac9af09aa2642354c1050d5111162098444a2e70f842238eed00bd45b600383b0926b5a3c49a512997062bac0e18c7c86530ca41af4c15867e0d0c60a507f815a5aca832c3432cd133b66768c6d0676355a45acc4d09ba287a458cdc709b2367a44dc60f2b052266adc82ca90f330e426e8a1a907f539c694483788ce53c23e7c6dd27311eae3d587ce9027003400e81ed225222d23f2d249254e490a3d5c7ab107e20dc418881301bf08bc06f47b980de01cc45840df80ea01bc039807100f241fc83284030296208a00ac01500de007c006801d22b61f9406f87b890eb21e426a889a8fd71fac43a84d310e11fae26a84d911311f963f584d50fc944a6006801d225122d619b88b4a24b17fc23a48a3866a03cc89247bf9136135c3df47c59146135c3e2424b849650aa894c28503d9449e1cc8f0ca24318f440c50bd80de01cc31d863d04bd41ae1178252a00b08bc9ab9242916b01bc03988b49f6f048485e4fb58532565a108d06b04213ece7da90051f6608f47db5005847e0904802434f81324ddc1a750f98ca63dc283ec09906a54066117907ca007058c0cc4f4f803e00341d448d3865e3d3a3ecc7d911a608bc4124fb59f6a400c1219018a1ef0764b234f918b3e3e4239bc461080656b439b8596a1e74f3c993872b0bc6513a86ac609219b53d49e74cefa19a33bc26d8a38a19b135c2698a3aa1932a7426d8e6aa18f16841d39448a187097c85cc0a7262142c619981d904b10a6e19f95d12cd9035e14d80d7056942968c28555037607bc11250a38ad2164a84dc60b269652e2839c5e7056541a6983870e8d2b1a54875505b884a115a554d2f90a7116762ce8aa8a04b4c1c370502183f6089280fc4f30a391ed68ad87b49eb3182c7ac501b8282088c0a1500b89e24faa804c9ef1d25401ead0963913853fce14c822f06553fc6ad48f9a9fdf14a42d393149fdb0c6c7a74fdd8676490c1ae822729593f6e29386290ea61d447ecd3271fab0e6423f4fcf89ba263a7e6c1c31f1d3b660088ed89f8353bc15b4fbfa8be009a7b2d5990a7d066e286819a9e47119cb2c4ef389aa29c2769d67507160572767c4671ee611cc0278f189967119c7b248878c0a4c9a3ddcf730e63013c23946fb868e0a7419246c98b5216622f4c2632b3d174e21b85bc8a930bf4791439582ee4db40bc436d859218e43004365ad962782191c4730be25912170cd8119660d1c61742c3884e0f22129d24306761b22127c5e90921092ea0793be82cf092c0b3816120e5092e834816b224d084682d90ad02c6428a0a7c81b0b95030e017805e816319541ac85012dda05bc37d873101863c3c11980b101e60cc4320814f072a)) (q (ReplayFast.packedGroup 6 0x5f3e2e2844683fb07f40ae57cd8e461cd49e7841927813fbe3038feeaf9713642cec4dd0b395f0625f84b3134d114622885dead2b3a3c72584e71d61438e87196952f81560e0949582a2cb04a48b24fb79f6e409a9d3c333274d3a5674a8e98954b2a9453e84db1c1149ee039927aaf9330fc63f83af18c15e9e04a80a108b509fe13f97a7148d5f1e5fd84e917bd53eea7d8e92af6313942718daea7bb104c2cb5253a492494ca384f51a7ba3d44aae5279af6249e2be2cd9509ba29920fdc2e703f55f0e24390eaaf8300b4095805caf7f02bc22d576188f655546e284b1130d3aee75d9760a4830bf492057bd861e5a72bddc5ff08d211acadc8f568e771ceca2257b9aaaa26a46d684bb1c855eb6a0f919b08e95e862408485220d3b3e0c2842f25ba008c2084a1389aa2a6a2adc3370ab6284c76794ecadab0c2c5104ecf866e18f431c83332daa5ee4ba3861908ce3c34bd08ecf2dea5eb2bdcc4671ee63c34bd08ecf2d1e5eb61f696709d9f18642338eceaf0f1864bc356d59426156c19b96358af653b2767ced11d9e1292873c46708e63c8cbd68cb294270cdc5098c1389b6439a509d63514260a64b6a855b066e4b3403384d718255ece26b8db0af5b0e24b3852d788ce3dcc79192d72e955d8e8328cccae3306dc12b56358ab60cdc19994dea1cf134c26c8a729e3f136453c4c1389aa29d2509c33719de156eb6a8c132f66439c19d829d0ab63c7c19b83332e32284c15a86b524a24d5c92197012ec618441379634ae33304cbd990e70c7a0cdc19996ff0c160cec31487530ea21474365925109c25c04a148a1502962fd2b7fc60b2dfd439e609863d1e3e5ecc19b83332daa5c64bda851d09c2439ab8ccd21173e578695493e58d6a147492895e098275ecc199855b066e3c7c60997af27ca1384b8c96d5117228b651684d718f13c7ea068619066e0ccc31e84671e1a147476784a709e215ec78f57199702135c4fe56ff853a4b32953c4f3254d3ee60938fb8ac9b01bc12b455b8ab6473c2ad9719065e0d4c0fc96fe85e70d4c179538f86be4e3c5c3455b866e0ccc2ad4a1397e6135c509455b8c4218e423387bb1ee63c3407b80bf2c9a4bd425284f10ab52406bd68900af6f135454057b599f2135c52357b3865e0cdc525d7b3149e135452557b389ae137469c57b1ace219ea609cc1309ae285abd7cc7b09ae28ba13fd7a704fd076e0e681db004d5e9ebd38a5b068e2862136c26d22855eb626b89b6af57135c6b2455b8ab63c7ab44d6891741424e3039092954b136426e8aa4af530cecb8057a7867e0cec517566d832659b28dfd1e1237e17148f357a586163b42bb3d767258128ee0ca818f14753c069bc8f0125715e8e10493a504ad5e8630c8ed11d9e129aa48c27104da45fa4ded4911ad62a8c0c789bc917322e4a14534b82c259b260ccc1926955e7e19f8888af3b17cc2fc85ff2d714df61a3937caf370d1c95c4c6b8c161814636461798d6185c65257998c12181471c57979cd23a22ba5c0dd01da009ab7ec1952e95535630794d49fdb0cbc7f6428786620a1a98ac3332629174605785d0a1ef0c5487b528f82724a3a0d6c1ad2df912a614484a8af2b00ac030579389025012871c16121c55b4618296d0a57b189495e567d8b3e59f23ddc4670f754ce600f9338accb0aacb3257918c125342b3bc6392ced123e307848e8cf304c433c475f801e1d7ab3cc1232cf14af630292bcacfb0cbcb3e553d8a5a54f2a88c2a92a215e3e6d08dbd09ce36c295fc04d257d5e3618f940c827b04f483f468f847e1a3a1b5c36706d619029a6c5f12699508ea1191f4af1703c40709110a6330e2498c5491a92206440ca8a56a92352444b7578981de3dcaba5d66d271e5d2abc3cf311da15e162cf9262af070cecbbb57818d8a0b52099c0fb02655dfe198973c89fb49dc214809509f95df62d2942eaef703b41d28476aef319343195777853a20021e5c0cb249a0f2c08a40cb81963bfc23a51af8caa0cc48d790d2aeeb0e7c2395309a61218a2bb9c0d32b555dc62d59254aedf07e4a44576d8b56183486e55e3896e578abb5c52527955da60c7924f2ecf4e3cb3654a38b420cbc14094a2aecb181cbb2851487c711041f15765873252fc3a9847f0ea114ee0e19016856f14ec89a82b6aec73a240a58ac49d775d8c75d85b11d815d8e2d485ab1d6d5d8675f8ec70b4e3b12b62c52528c65b1480951b98caa3dc286ed1b90b8d417e2d58a0aa0bb437482e905ea9e314aca78575f894e02fcb07575da5862c2215bc299056d531ea639184aeb744fc872812520195d66327832d06265d5e16397558be618ca2a8c5f10bee15443195453a8a61c82ba9c689027d3cc62338f7308e6013c1d48023071e0e2c1c484a1094e062409d935f02263cc40ae93daaea30d1c58256f786725bdaba7c29d03e9429629287690ed61c8c38e90a49037181c40d85c6ae9b1c748094681806e0e74340807ca0e7070c39186b720e614eaba5c4bd25815d2686292c0ae8f0c347685745a55e0c7c9bf5743867e4df2ba0cde31b8e12bc6d7573f819e05da148c2910ca65292b9ec28b06f54d969b2817eae7725ec26a8976ae7304b47705557ad1e14d494f801101ed474e14c91d2a1db0164aab50dd80ee417486e824321d9586679483c2aaf35864abc559f8b52) (q (ReplayFast.packedGroup 6 0x181c2be88088f5320547eb87a900b2014c1ff83990b1215f43fe87ee8f5320547eb87a90032015c02a8053100e0c0ca4482250b1e0ce42c4857d03763e3c45f88c52ee222f2403c05900a60ffc1cc85890afa201a3d4c8151fae162402980590afa163c1ff83990c1618a43a987230f524f3c7d888c88f5322fc3d488bc904f47dc8c8854f241520567eb805900a6215c1ff88c10afa23342928019109e0c0c40788150fea0e647d887210e561afc413822911c35334435c0d308be11d242bc5891fad213e04f805700aa014c112858f0b1215f40dd88dd118223348c2872124a2215c40788e10b7e213ca2248578032015c02a8856902b163c2c4857d102a230242bd48906725b2c4704815919a205446e484f8b5644147d4481580320cb4187885700ae014c11281bb0032195492f88e08f5b3dcc02980192e063fd446c801900ae014c00195690fc2213c3d687fb06060894435881503765d223d6cf390ea21b0430480030032195414b964710021eb419c94a49feb006432a809d065a4154187835706e53f5eab180191f4f195429048d991b212fc259878691b31dfc25b884e91ab006400b800b2259234689282c891971954198837a90cf1384825485f8a320b3233dc0f30cf5216e07991251ead214e273920890434494166454590c2006432a904f002e002c7bf83a301ee3dc423985ff0a8a4a4240dc01900aa014c3f64711845e1c423bec0571fae42da091d0611f72048a3bccff521a204a48a247378b4e560233dcf570a3317fc23b43558b42498a00cc003013e024c00c87370cf6146442f83b308ae0d5228cc5190006006439b867b0b2215f4466835508721de4446860904f6053a3bcd2ef09c223443bc85188cf721942be88ca876715ec2be886686ab000c00c83b306aa206c3be867b0afa21aa3bec57d109d19ee02c805525de19ec270877c9037146444692ef09c223443bcd01d067e20821d9c5710b12217a1aac35528fa00642be88c886ab0d54304821f00321de4001805900ae014c429956910b612dc993881b23a20dfc1d98273275a40548d286772b89206e31487590cca206c2e3485380b2014c1ff8399264e15f445e481b8c521d4c39a800310b6149c99393dd10951cde00c80030aee163c42f40199036236400c858f11ba214c46088810e6e2352091c05500a641847e981231f7923662c880188e6f016402985a72f9a1cfc2e3843907fe0e6420a8f928033214c40d854d0ef20d54001809f0126015400c800b290655a442d858d062e0c2c29288650fc21fec14b9017038e436442780fb28fa16ec208884b0752115c2d39119221e447c39b86fc90a7206c2c485872905206e40d88d910a63e9c00186070a3218a43a89251102a58ac4354fa78b12206c46c88530f53153404f88c50b7e51ac2d587a909c24bbc44548d99036000c2c7858310b5214e00188650b1222fa40dc81b10a5228619d91f3248521f625b818f0265214e001887d1142163c42948a189aa228243ec0031096163c43e481ba97e1d6433287530e46149429b86250a9a016402985c30a720e642c983ff0872206ca9b85a711b122b604f809308b11de61aa83090ef11ea602c8055285e1ea42408485222d20ce19b82588fc7181c3f147f3a7164aa23f1c5a726111de6001877910a6212a3cfd21922151de63f9877906aa0c5418f805500a60504069879f0f8e1374440479f8c1618a43a986b725521e7c26e87e28fe70d5418a87f306aa0c7c41947f38ef215f42c48fa70fe622b43f74fa78c1618a43a986b700aa4aa4069901a915b145444bc3992a39224e2d08fdc90830cdc2d09476907b016402a9089063913de02c80530a2a13dc0a747a3a2820b4c86b47798f46014c02a889686ab211c4308841107a1e6c44987870f3a0d54b148778914b1e0c26e877091273c34a1693810732224c3ca486180aa014c0a24807900e145440447fd8a2a1fca3d1c7a309ba1ff2419c88109aa22921aac519013a0b441a183551065211e02a805304652116079833508ee17fc164484180aa014c0a282332ad120ce02a883321f6121c8f1483dac5216342c3883d0b22146402988410c22000c432885b108a51c43b686650b9209dc2bd90a510bd21162d488609067016402b8055106521062c89484907b1644a5a48358a4a0ebc29c8fa7202520ceb779106905b167cb5745198a32211a3d4c05900aa20f228cc8ad1082146441a88328a33146442085c3013e016402a87a9105a15342d585bf107b48d42459122905b20f42be882c905f486488447a98a32210441788450c0a18ac3a89251105a518c3d4482f8b2220b23d4c57d107914664208835106614643d484dd105d20d6416805900aa4bbc33d84e1106a164442248358efa51ac41e477d80b2015cbbe949c8a332104416805500a65f6428c8845096e225c3be45198c9a15e428c883d087248bc2748834afb311ec8be4841afb22102456c8ad07595f662c7882c82fb013c0be57d78c12182c3ff431181de449418850a38406428abeac4d919795d4e9349752af8f0a7414c8b82a497186c92554478b4e2fa69ee85c6925324a4be38be89f7f1884253867b0bee17fc7df51d1a45a17148e84c6b8c1231aa7dfd4471f7d486690c848b090a485a90cd219090e488a87ad0fb06b643d2be9c48121f95f4690585c52385) (ReplayFast.packedGroup 6 0x41948834503a03a140cbd99684a20f11d423c85ff0732182c5c393290ea61d740dd86cb1e721b7416697011eb22284199816513cd43be87791058ea64232532c85d0ff62992535ca6b029636e2877c6cb2e0229bc69a81651eb1438642b8878a1b308bcacf5053997a303430590531985434614096e5238d431632a94a4a16f2e1c3a892510c163e6c663505381e6216c23c81bb20a542d6135956ca14f0d1c14e860524921d4c3a886cb0d82429637d909984d60b52847c689028d1f3e13e87ce8ffb1e9c3fe904a90cf219c80e508d8c522e1c3058c4aa11709f4aed5065a0ca308c8329733194d4196bb1833b20ca312a844c4dd1b1d421e26a8c3894bb027452e50818a4a5d92838c4db12f9411e2939046a0c712dc65f504f96f62b8c606904f038643127d9d05d02523eca7c9cf9314d523063058bbd12f62304b23505387324ca2827cc49126e493c61d501788ce1f1a7ffc3ad08e93fd66e794951b7d3f5e0c78f1494bb298426a8a5c9f8f28cc26d8cc094cb330c6e78d2b14ca25fcb5f8c409f7f079426e84db1b25079653184d914b9074e199847710be11ac23481e503a6009a65eca3309ba32f2141c28301453e4e26e8d9a9eb7367426e8a6c9e732924784c4dd1a453c1e83190e1048243ba6e6cdcd1e0e105c20990869e0f47ac210908a9b9b42348fe841b23d9368623a847908d20ea46cac04b02fd2ee696e93949647511c9e748dd978e248425b8bba91b3367426a8dba91ab365c26a8db4919b36e426a8d9a91930e64a978f60918b12dc6c748c19b7625ec25b8da0813f027c6ca48bf987e136461c48bdafaa3302456c71b0451229669184d91a512206079847510b611e4234888091335be42394891aabe2efa043c0871b81223e6ce84d91b8922365df84d9177121964328bc682df330c6e78dcd1a5631040b78bc0911702ac036488180a20ea243bc0f3248121be234847290cb070c5944861830605e242bc8a301e6213e4048474909745d495780e908f2148428e804b283e0e52423c28b01452116053808c8007000c9fd483d800649ea40dc0031f7d205600192d6901f000c95f480980065eea0edc00303b5201e001974a8fff000cbc547fd800646ba3fdc00311311fd600197288fcf000cb9547e1800651d23edc00322211f1e00195c08f6f000cb93429180060a423d9c00324fd1eb600190528f3b000c7ad479b800653f23ccc0032b2d1e5600190808f23000cb254787800659823c1c0032a1d1dfe00196508efb000cb2e4777800658923bac0032b711dc600193388de7000c379475580063c1a397c0031e11158600185608db7000c93240a38006028a2a2c00324ad009e0018026875b000c923436f8e6a1cba18ed7050a3d054614e97a906761fdc1af80b902ca054411584de84ab1b2c437817882df0cec3058299259a1cb433180d3029209f44548b228247100c7c9409f89aa36ca04ec4dd09ae3642049c73f2b01021e26c8d9680f3000caee40599e2a1b6cac04057aec25ee202ac319048d014e8388626803302fc08a4017a89e0452001c83d0032000cb11917d107a412c00c400b8a52515a001c019013e02740018f0d063a13fc8254003800600641fb8fa71079000e00c8017000619541988057209e027cb8885208007005ca4180190662015c40d904f00160eb4029830f06060dbc00195690fc21fec25e860b052e4b3c069825502fd014e1d6948300ae0064146881b04ee014c3cc877f222a12e42e587410eaa4b043ce40538006015c04f8019051a5efc1d68865281210fc42540178032005c187832d00a6015c7ff85f3042a0b1a00bc00b002e206c07b8f7300a7014c0058017103605bc07b90a700a601e440d816f00ae006414087750eee0c74ab485451f9a1e42029c81b114a01e400c83032fae002c00b881b02de03dc02980590ffd014e02a805300b21ecc3f3964701b2048a02cc4b700b101e60058017103605bc07b809300ae006414080870f361f6c3e387f501b201e47b3416f8032015c0b78215277105be40d800b00320c3c04980570502021c02a816f0f361f6c3e38891101e03ec831807980f2220227bc37f073905be40d8019061e015c14682772fae05bc46c87710f321e1c25783ad0a8a1e4427b857d0f291dc640d88d92fae015c00c828d04ee12f425b83ad111e151444584f70afa22320b7c81b00160064187809300ae0a04043877d0ee2423c0b7914e8efb00641878846826712dc099405980aa014c84e405780ae01641fb858f115a006404f809d20960ece78684fe80b3006402c833100ae413c85a40598f06015c21c801900b20154029801700161eb43e387f50f6e03dc3cd8fc301b20c0c00194830efa203c1d9858f225e233446e86bb0cca171c2a78fc7219604a484c47b780320c6442794828f5b1e0c02b801700161edc07b8f73063a1eb43f7c3f708f11ede9f188d510c11e0e3c18019065a0c3c3d4c65506f51e0e00c830f00ae0eb4a0b83f7108a1eda02bc7830f52205402b8fd68f7b079c13040578032015c029830f0b1208943f781bb0032232c02c805307fe0e64994887709ba1ef23c1c7a9102a3f5c00c805900ae014c1d683ff07320c3c2c4858f0afa08940dd87ef06221ff425e87990f221e543c1843f20be1e723fec6270ea61c8c29f84d910ed1fbe301940b0c16)))) (q (q (ReplayFast.packedGroup 6 0x8147c046c38d8629ba92bc6212d4146beb75818f032626ea78fcf1f235d493e26d8d68a48f52cc12e52418a5a49e28d6d2c10eba1b743a986cb067e5d248d693989c1f2aac26e8e0ea47b135473e52198ca2212a8f9c4bd095e268a8f6d251294d47ae26c8cd4a3a307dc3c851afa35e2a828e6c4d91bd546be26e8e049e3f136c78f517d801e4c7a8bac3312a8144b6a7d8e60a23f5cc488cd31f2729445ea8c8dc2a22b0254ac74bfb97b613645fd5111808211da887c55b04bd1dc60098770a2170a8c16f8115017e0b22787c0f51e1d44264038474827f039409f47318e6211d2283d2c10eba1b741af85070ec9441e23a84732d1e52da882c4bf1b5d2a1654284d71c5943868708e45097a26aa870c4af2b7d42de26d8a8ea11b109cb0c5087ab922fda831c18b014515162a28520a0a713a4a14504f89ae26ca17dc2fb27653d761d28f5c9f8f1eec1d48f0c9eb7043c40d4f0f81c6009a53bca9309aa29da6dbca531a53135c6ad4cc1a70e47349cc4c3b89aa385a594c0f10f212c7e03580e92aed29ae26c8e1294cb13644c8497f89b237a24bdcd731f3635e249bc2a320aa24dc4bcc0bf05e9253eb32967281d7077c07549378eea4ee2484c4e12dbd22fe23687c691635f4490148699b3213745344867aa3e370a432d13b0bd520fe14090c50672219a3d4c5a92e351ce618c87a88e3f187479845038672431212ad4f31ee505be04e8f5b013a223c08f833102de194c04e8c491996378c1a38dcf10d25ef45e38dbb1096376c14690c504aa2ca4a5d822f255509562cf926311b61d0c996973100da1d54218871e823f0274447809d1eb6047c04e8bc702de19446f18d3319960d44624829d1b9e0d1c12a884b130e0c847be978510ca413a12ac16f013a378c6248ccb068e0d4408f865110960c848f1411f813a3d6c281809d813a047a0f2d063129d047e0b7811f04aa1ce441f8a3303ca0d1c3299108907f047c8774739823e21e212ac11f02de419443c90ef0e7209547e3883f11624e3c0c988bf26f21b2c88248bf829636c2458ca63271e142c80e4255a5821d9412a87530eba1b2c36e97012d0a052c693966d1b611ce6832865122111b0e26d8dc684ab329c51994811981047e08f833102de095439c88b1117e1b0c48480e91b41242625e84d312f51b0e6608dbf0d862efc84085771b811b0e07983111ee61b0a45fcc3f247a12f49588936916342dc6e3473991624b043a89251117e22f41a3873912fe5a944bc834725821d4c3658bbd2e92530c77581bb12122c7a4bcc34725821d4492896a50ea618146db852712f25d3a4bfd2c10c0a1d4c6e185272e9e25e48298bbe92f3117c07984770732433239cc34725821d449288dbf2d4a36ca361c97d0fbe368a12ac11f02de25e412a873910cd19ae76c847284ab194c4258ccd1ba219ac19c829d066237744c486532f7a2f2412a8daf1ee63c3406980e1209614841cc87471e2e571c78797851655095614e80fb10024e4436180d304a925e68438c3c9213089c2544739867219ae14690c4823f41940b78a65023e423433587391a523d2c69292b112c612f48e584e51a4d1ce661d87392562407445cd78f09ca13a46d148859146202239cc0571ee6034c079873912fa248445c850b1f691ce6b7e8bbf2722049c7da466b94ca423414e816f20ca047c30583510ca2212c39c89630fbe349495d8f731746034c335851c8e73194414e888514d6215c1908f7d2f0a1ce47b980d30a3a138441d824b1172049c490473991ba25fc484897903861ce424295a292ff0a743ef8b1d0386413a442c97f0fbe369495d8f73110a2f02846c16f20ca299408f8ca7211a33047a58cbf2562253cb9a93baa11b182c328884b129e423425b8cbf25763dcc5c880d30a3a0a5c335c2b509c219ac35a508d8ca25a443b2411f999a374469a811f1b8e423485bc4bd2e824ac44c4508da492521c3a981950d962624b8080e9029205e445483351656530c5e4411f999a19444258989023e12dc6d792bb1ee62f2406996fe823f0a7430587f7290e03ec08f8daf259e4aec5e450538d6e1b2ca5d93870df62c840dd82270b3e0cdca57504f8e72049c35c4c3ba4921d4c3ae86cb0dba1bec131939894d71944b4891ca94cb41940b78c4b188230346118a65187e5bf47a58937256230ea532c35120ca312c6068c230ca2212c42b8b7b06423df47ef904f1ee62216069851d09c222e2427c22f28951cb607d888482df05bc6dd816f2c21140e0798869109d05be0b78cbd10f243bc1a3908d0ea61b2cb8090b714d505be281816f14ca1cb48299099119a42de2d790f0a133367c26a8dbca0a7312c623905306722deca918ae30502431445f5053989649542d48c448e5b0cc46e88c4117820d1c396977328d929966618cc9181a2e44666952315ee42dc1408339218a22f20b7c50320ca05bc84687530ea21b2c3608a6520a6182c14e90990649414e84687530d96312c5bd952328da222457180d3029222a2532d08d0ea21b048328c0d1722329c305956d04ca198a281d0e110ae414c5328503068e43ba281d0ef220e219c2815109ad224072883c60b0c4e1d943a986cb2e02132404e8a60a1df29bc26b8dbc94cb438442b905320ca29948779065220e03bc5c3901d0ea61b2cb8084c914c2349cb5f897aa20f) (q (ReplayFast.packedGroup 6 0x3bc3fd807100de228c3e5882b0ff23cfa3efc4b3112a1fea0b4d5070afa05a44f746b18686494c92289f5286224520b4c62502de31ac4a986270ea61b2c0b486b1065a0c3c32a87fd148e2bac3ef96a895d7290426e8cd88fbf0d1c9bc8765099226c43ef8e32948f5144b5d95d88d6331ac313875d0dba43645758c6b0c4e1d7436e90a7196a576c580416998d6254c5238169193e3244866839b18b905a618786270ea21b040b48d1b13b6396414e88010672434ca944169861e0cb431387530d961ac40b4925d03764a4c122c5f92bc905a632a8e4d139a2d9468680fb053a08bc3fb832b0672434c1b98ab304ee05a41224a4798d6189c3ae86dd275a291c64f894b15e630dc866925d04fa0e640dd835d1e2a19ec57fc18f04fd291e313875d0dba1d443608b192e22433492e8399037619ec523897519765d246ab4a47a7223c54523818f12c1254e25984bf1356254c49d890b1342269414e8347045e16a4293884893df15f4a8395552cce2bfc9bb972708ea03cc4f74aff98d6189c3ae86dd0ea2494486c8aff1902251461896fd18352bfe57f8d6b1aa24df465a4affa14e143caed8afeaccf599c9bb972708ea03cca71566798d6189c9d69667193e5c466c3875d0dba1d4436095db1631599e92e81bb10b65d02a83d7890781436696087530e6a51442d495d90bd230621e0c57d07812bae60d966715d90f0630e92bb08ce3dcc3dd847301c65d7c1df83c115d60d4476987c701221e8403690d904660aec39350d98ee6135c3c547c7a1da1f1a575c32d061e4ddc876807893df536467789ef29c64b04b95875315d61cd486c49efaa0e182c92487512e2249444f78ab2a117538caa094e92cc2422aba5c1df009e0b3aba4c29d2cd95d06a748cef29b218b43a987510d961b044729540ae6b3c3c3ba82ce88db008c1df846cae670efcab64aeb93c6136c575551baa363202b33cc31168f09f49cc4b1996322c1c48c9783168d576e13e835d2bb6599ab98c33f28a15cae30586270ea61cd4b94c5270d93576413186c8adaf16a439f87692dae1722929d5db0b8a494a127c0fb049e20024bdcc1912f55c9e187832d0bfe11acb8dc46900f15c46677943929b1422eb8884dd145227d452b908b157d5c466a08e25166e422c62b56ff94ee4f3cb77d5df152e135453d55df89ae13746fd47a590ea456c3e195df0f495bae1d29487873e3c3c7ff48e5a7225ea419d948702ca27acbbb88e4adbf1fac239847908d23c3aa52c09506ae5292b5ed69301824e52af1d64b2bc55a9607488a8ad4358cc7cd55cdaa2e53fa532ca651371572eae595cc93df136c7468e9313de3e6ab42c9b909b623e267dca3d09b633ea1cac3952a3959be4e3896b2b0a2732b36c6c101f62004b32c27105b159862d49252a9f72f545d79585180950ee31d863d04b10e561d2943b24d2032c1ca81890a3507ae079867b08ee07aca7d565d92e2578c6a956518b62494aa1ad43517a9592e08b96e108d611d2aeec7df1c69046e0a295dd023558a65158abb13ee29648218a4294ef29dc9f3c4dd27cd29d62698a74a81f503c5e85625865e0a0439c562381a641d2b08c5a91d4d57760a380bf028952361d6948c8eff074c1d2839f03b21dfaae4d5c10f21571e1d6948d01ee009c1cf8002a91b523423a55c1873e1e6aa46d775100d44b6a46912ca1c7438c35f875d0c5651ce30586071911438e9c394b9182d339626890e298230cdc042947295c300440e696bc85c32b841704afb99ca2beca5d8c10972b2f545d38b9515a2410c5bf551f8c0e547aa2ed66f09ca51729d6d3ad192156fe958955eab730e941cf8786ab4703a40a35597967613645ae558f9a0a136466f555f8c3a0ef4233955eaaef266c6f9978319bd11b6236960eaadb17fc153960eaad3062c0c384a28523025404b835705215506a259540aac732a4b1b8d40aabf5d7c7b95541943a1364511551f8c12182c632551989aa136473152bfa57e23eaa87ca2709ba3152a84c4db18fd53f62c1809ca48f491c12c54fb83ae0eb2a79c6fb2a191b6e07991db10b611d423586da9edb0c647b654c38c164e2ca8454bf9ee65a3c7e354b58c4a027245bd48702c222daa57cd4309aa3582a53d4a714fa135454c54a789ba135c6fe548989ba265ca458e289a13350c26e8a5896c33aa46468b611a124e446ba451fab9e147aa42c3572189520e62c84dd145552065eb84dd142151f61d082a51e1d3db619892b101d205fcba98178905b20b49b38f6d02b951d64038f72a8d759d47bc5457940a1354504544f89ba135c627544b89b6512a2cec4bf097216744c7544b89ba3142a16c61d08ce3dcca0fcfc7077e5d7a588cb111af132c662984d518e12c465888d732c6e32c2a0bcc2d18fa32444a096fd182d5026a0488f8a81f13545f5540ba3d633eaa04c4dd13214fee51284dd18a54f8e1a195db281e3e6a9eec5b524a54eee1a88c1923c54eb66bc8ead16ca34349c8c22f0fc94e3e05f9426a6730e843c84049809201340bf52ef874e0e8496bc77d27b6119c92b879c9c6337ac26a8e30a59f37ac26e8a88a57f13744c952618caa4982955c1e10a9149fe14088caa4f71684945527983c607440135109875a4422932c3750a3a1cbc29047bd8b421ef2931cf0f0fe9497e26b84dd1bf13e0623392a6840b) (ReplayFast.packedGroup 6 0x50fc6b34a3b873228c61c983c694472ab44e38d732d7e341a50ed76b1a812856bb589948a5714ac92044518ca211423c1c32f2c4d185e304861683d71e0c45181ea8db7228c36d4a1189e6146a4fbc64f1fd927d631c86372835245618f81428d370f5c34d47f5a75e1fd22bac60b2c8d04be09785748fef033c9f547e789664352309d3af0fcd002e309800a848b15f412246c98c5a1d443608fcd122a2c522f5c90320862472122c57704890ac66458fcd15d909162b8862502de09143fb86c9056217ac6468c630c12314c02985a9192117ae12287f70d92182c312816f056218b42f5896b13de35322f5c62502de0ac4316860b0ea249442f589ef2cde27224f7c751126f0a5cb3645eb9c96598472642b18c5a1d4c35b87230ea2149c9e790672c06216c1cc82b12a5e17ac3048c4c8d931fdc312816f048a18b43a986b720ea0ad42f38937191a18b43a987350d92324249bc62d0ea63ebc83a87232c06303a3fbc62502de09143fb809d10851fde31687530e460914b01809d101209162b8809d17aa18b43a886c1048a35cc7248c8b138e0a5c1a08800848b0274122862502de24dc5ea862d0ea21b047e68f8f05621fdc4f78915922a2bb45a1978316011fde31687510d8251ecb058c312cca1fda4f7c0d3066e36824a9c4d51d0524ee26a89b0926f2f5431687530d6e1c8c83a82b51916179c9e58c569203294c47c8195153d09162be824491d3288c0ca88e8919310f4922489597ae3c54567485d970a580c5be485b8c5a1d4c35b87230a4e23249e747cb94022844b308a148f8f56ec9e742458aee216c3e3885b0ae2189408f885d18321f2ca2882448f8f02743e38894913f03645458a572f0629023e3c62d0ea21c343e3485b813a15c4312811f10b62f5244ad49b17a921de1cc87d890bb149c31687530e461adcb0193cf073254bc7b0944f1439216eaac86270ea61c8c5068825ac062092421cc01170a2ffcb308bac8f8f1f1c06c84d713612096502882389ae2f32404cbd7174a2df4b308bda8f07228c3c14793897e1e4a0b4c4bf0966269204ec09d02d21f8618a833303b23faa3e3cabf11fa28a4545848f152d1e960c793be8ecb265426e88fc82d302740b4857d06570a0418783330fc24e94abd90b085ff276c55f8c9f1b0e5afc68d4169813a1e947d193a70ae215f4b7880f502d20a9c2f985f90bfe11ccab68f4f0f8d05a604e96f118d61e940ec82ff0ae215f4312857702de0cac3f0827702d25f0425f84b30eca24ec4b393e313491f867d181d9044a4ffcbce93a886570274b7887a5274e076417f857d2f464e9410494a9216218ec19585212aa90cae290832a8f4b15c42be871f0f491f6673293cf2b991ec6aef8a7a8f4b02740ec820d0ae215dcb78857d0c4a05bc63586290ea61c8c42d87b10fb211cc98a96ff14ee1e942fd83ad07361f8425f84b313151f860dc8227294e169463586290ea21b043a987350e465bfc53b839b0fc2567cabb8d4682d331ac31385a50eba1b740b483c11a1257648538cb48fc3389466c90a718ad1ec61cc871f18d618a43a987232dfd1e963d2887522b60e6c3d847d98bfe0aec23b409d8ae202723bac5ff08d611a43ba82ca8f8b5bac23947b59a82137452b47658eca43ba3c9c4b312cd1d9625f84b3135516969fd97af0ebe13742d28c248ebf287c5148a1d073643522d2c4dd12723134bb48c0e82d30d8c0b4835c8a1f0f0456f827f09ba558a1e0d7ab14b50d3e30e84671ee6557ca0f432ba9c65504a74947f214e143c51d8956813b15dc04e416995fe24d204ec09d06221f7c04e8311013a05a418a87fb00e6210c40688250fb20d3c19d91b2813b05a404e861f054607e417e82f506560cb49dc875f0546187c17e81f905e20bd40c3832d221621dc3e287e086571f7c04e42459aea2724a188aae813b0f043b281692bfa027431387530d96169412280d301e61e4c26e8cdb2906413c26b95dd16e6397468f8ec302660a74117816582ca0caa122c30f048a3da22d2d3772e4e169426d92b50f27290c55d8a2b13ee58dc561409d8c4a5f042be809c8ecb05a4afe86250c521d4c39183c10afa05bcbe08b610eca228c079880908ee0e649e7879319351d96afe86290ea61b2cb1487651866251c60e8ca30f2f0cfca1847939d86429c68b4765a91234222d2cb591d32320c74e96371a0115a6451867b2b723d5a17fc3352c9d05a60b482ff06221f7a17fc1690546187c17e81f905e20bd40c383390afa1ed43ef832d2772442c3af8f530f264b84a2887650b4a0bfc03a889f098e3b7217fc2ff05fa07e430f89370fb60efc2b44793a77206ec151861f05fa07e417882f5030e0cb4885860506721f8442e84bf0f2e3fc43c947e1a772073c17f90550fc2208a42ec8631fe22172411c2ff0c3e0bf40fc89370fb60efc9e285d329391ed6151861f05fa07e417882f5030e1f7c196910b0f6a208c9dc81bb08ce21dc2398399279a5c74033886d89ae5eda411c4bf257624023dad3b91ea637744368b2b199a1ed4117821b14611f7e151861f05fa07e417882f5030e0d4a3e5c9cd1af250c455947b58546187c17e81f905ea043cada877482d315f4312816f2a0e05a418887cb0f6a43641a880ef0ff601c403788a310461fe479f87c28f6b12cc3fd88a30f691f2e18887df06a2))) (q (ReplayFast.packedGroup 6 0x1c4c0e088fd125a2744489907509db05b478a41c18382189a249cad100162b62231c92d10b627120e0c75d0dba1d4c35b912f031e22520decbd50aea1d9206ac133026e0914a8f86270ea21c342d285e70a5217945248a0113ca2934476939720ea53340e081bd075e5344230846301f6035432e84930b621c64a7384ec8bcb0914a8f86270ea204cc36085e51406297c47780fb1eea43ba2f3ca0f151224dc47d45e58bca0914a8f86270ea2169409b87590b0619942f3885d294d179e32189f28bcb0914a8f86270ea204cc2d286c10f4516962f38a688267091409985a50bca1d7ea8f86270eb21c4cb5384dd1872313462a800b0b06520a2f2c5a5048a287c5138a29143614a4bc885b1145d16960998137048a547c31385e50ebe3efc2d288e50b06217a2d2c2452a3e1d7c7df86270ea21c342d2875f0bca04cc09b82452a3e189c3ac891d10ba160c552475f8bca04cc09b82452a3e189c3af87f51e120914a8f88e58b06189c3ac871309ba342469f800b1a6d1fd63ac866509ba160c3fa885f16361cdc6cd485f8ea613743a886c10eb21c4c36588e510be1fd247ec98b0016265a42fccdb0016333a3fac993031e1fd23afc5e5026e0914a8f86270ea61b2c3af8a4913ce410c51945e58266078429b82452a3e189c3ae86dd0bca26f42c1845310be53a478a8aa48bcb24cc28085e511fa34ba499ca6914f6179426c8aa28feb1d7436e8e1b1e2a2cd23afc5e5048a547c3af8a55149a14a43fa475f826e04cc2f282452a3e189c48e85830c4e1d7c3ac491d8ea61b2c4f99043147d190e55b88c914f11796122951f0c4e1d4438686c111d224746a8896f2c160ebc127849309221794a6886431b0d2476122951f0c4e1d442f3850111fb0914a8f86270eba1b743a986cb09ba135c0a88cd891d3393c4e78d7b10fb5e0c68745e78e1a1b0452b88fd156a2a2c1d7824f06862afa099c245026609b4a2594b5143e289c5128a1911d214541d78a3b22bd09b6a5a813304da53a22d2ca51149a23b494e8a4e84db04cc2f38137048a547c313875d0dba1d4c391891d10fa24048a7835f041a450416990d70b4a09b243ec7c709b6034c26b8e2d10fa26b248ed51f29ca189c3a987232c0622de53a8a728bcf04dc122951f0c4e1d7436e89bd229e087c10691452282098c8a185a521ae582c1af82d32a3516967658116826704cc2d294b4898b28ac50f800b144d0596bb58c56826704dc12285e7296a22dc2628d292a3e189c3a987232c06259431387530e464f3c1cc96030a4e1b2c654974f08be11dc069829d161634dc1178165026522dea8f86270ea61d4436084c509ba1b2c4728951113f0d04a1847f5a9a216c452d44c5aa3e189c3a9889f296a189c3a98723098a23e4b0188f0898b189c3a8870d0d821d4c39184c52ed61fd2262c5290a0229c41d780fb2f22124c24885b1098a13b438b84de913f1c8c5338aab2c0629e23afc75f10bb199438985a7001656044f5475f8c4e1d4c36596288bcf0914a8f86270ea61c8c2f38d2f1af628746b945e7aa3e189c2f387530e461d7ca8f86270ea21c3431296bf031e05bc6878d0719d214541d780fb02660e6424880d308be11da3afc9cf130628544e345e78ea61c8c5348ab5155a5dac53d45999d6a09f45b341378bce160c2cc82452a3e189c3a987230c4a05bc09b875f113e217426e88b7126625048408942916f547cb568c0e913f27f45138a252102285a3afcbd514522514b568c1a826f18942f3816f0b320c84122951f0c4e1d44360875f0f4604dc0dd925d21c62e6c5f08bad2f0624aa09bc6270ea61b2c09b90750aea216c4ac88b712d504de31384dd050a1d6c33387590e26227c29489a503de089402d93ff04ae089c5d287e5123a063ca1882d3026d26962ab83af1795227e5d7892d2d7e2e723d1c7a310b61fd647c8a8714a65e0c51e47a3940e2804473978313fd1d7e31387510d821d4c35b872317aa291c83a8a41113e28522ccc5e7050a0914a8f86270ea61cd40ec93670666089c67187f5105a16643af9509148626923afca250ebe286a2ccc5e7105a076419993c3022e0914a8f862726ce089c1428ce30fea16643d14a438a5255bcb7345998c4e1d4c39a85290b3216c4a7147a38ea24944521924f235e1e8c9f64a4395422ae4544951514a920b62cf81d9050a0ccc13086511ef20d440ae882d26651fd62cf826127fe1fd44de89a5a28a09948a047f58b3e3de44ad83510d31179e31287f50642290c0ee82452a3e189c3ac87130bce2694a8785290fc6311c6198a2b18d2251ca6882752861269631387530d6e269454f8aaf225e413a557ca5927ba2b0a54fcbb327ba30224d2c1dd0c4e1d4492887590e261f8ca7d92cf126e4afa3f1c5291fde169c3f182270aaa09dc12b81ef2dc9179ea8f86270eb21c4c5ea89a5188a28a46498c9b128a319c1d796ab193e179c80949a5a0ea034c4d28a41286e0e6454f8aaf13ae15d455d4aaf8eb21bd4b208868953f26542ba8a7a8feb290c12286250fe9217e89e9161229e083411191411ffa56841ee83d722ba57b48af47f583ba4ebc19986230c260e841d385410fea1e1c23882c70c02088c65b461386664f0c30980f510bd291e55689c7225e2f52521c625048a164a520cab501b2273a4d2ca8b01b22692480c901293e) (q (ReplayFast.packedGroup 6 0x26845f0812125510d8e239847908d2034c20792a923fe2f2c2018bdc826f2f5495480d308f204dc1cc83fb0a2a3f0c4e340d58112162406a42d9949a137469b42a191ee1364478429f853e137426b898c853f23d426a88f084db281c26b8bdc849f059426e84d71bc905967798a8281fb2f84543912f1341035612280d502ca03f20f5c8e709ba248a0b2d51f0c4e1d643898132826b255426b88ea826714a42d988b28233338426b8a3681fb288c06a8525048a547c31387530a2a0e64239845f2e9e2baa06ac089048a547c31387510d8223a406a8e0f0c4e1d4c39190670a4e4f3c01e8399079a189c3a9847308f2117c06981f505420a7c95f86270eb6199c3a8870d01f6124409a837f250903566a78a89113e268a044c0d5048a547c31387590cca1c4c312808901fa308c6218c45296a1b6c190811915c61cdc2c18c46823307742c187e3188d03f604482452a3e189c3ac8713023203f40b28133184e002c2c18c328267022408c80fd0a520914a8f86270eb21c4c312866501aa0b641908165026609b457387370b0631a2099d51f03ba160c3f1880d18d204cc1d795ed23ed0596a8f86270a521d4c136872318c6580c62640fd8232022406a82452a3e189c3ac86650dea30c463380fd02ca2bb40f58583193507aeac085ab193d059640581330b060e6464d964118ad03f6a8f80fd0c4d046604482452a3e189c3a987230232324ca8f86270eb219942c18c9518aa4e842d48c98826716840ee963b286e55942968b288233324c644960318a903f63a9872302ca322a044c0d5048a547c31387530e6a022408c885701fa2e8c6978b091a5a216c69585831a625cb465340fd848a0354044811910ae547c31383e901fa52d42c185290eb219943a986b70ea2054c5668737178903f6a8f86270ea21b046d4898317aa03ec07e411981120354122951f0c4e1d44099811910ae093c0f581190a52547ca688bb10a52547c3138751299a117ca6141eb8ea61cd43658b0d06c6353465585832e5a354a099c5750b060b6409981eb0a520224122951f0c4e1d443a986b709265e440a987590e26002ca1a44938a52547c31387590ea61adc3a881530cca1c4c5f28737092515d616c813303d614a404482452a3e189c13687530d961adc1b18b3f17c2410c57d44c589aa38ba1b1c85b17290b6642b80d483d704cc04480d5048a547c42b81eb0b06189c3ac86650ea20b641b1893713a2244c922843d13250d8e3ac866518062b5c922843d17a50b663ac866516823944922843d1bd507ae31387510d821d4c365836303d6216c2f59783173907ae4e2893717f904ce04480d5048a547c313862510ae0c845ea90750d92034c09981eb0b061d4436089c71c925e0c68341eb8eb219942c991db078e07ac1d791f683d72d0c72a88c91bd904ce75085830b323ad4b908e1881130354122951f0c4e1d4436087590e26189419b8089026634bc696960d10ae0c845d1829705b207ac2cf82850b0634ac139957083d752d469881dd0fc504ce04480d5048a547c31387510c4a04cca7e87510d821d64389951f0c4a52d40ee81eb06420fa43f189851b562f1407d8f751bc10fa65e1898113de369a099c6c11b52260c07d885717aa03f67ba8ddc81130354122951f0c4e1d4c391875101fa046442b81330b060fa429484c5075e534404485b112e913166a696031a6d0fa6a8f86270ea2093e1278bae82671894122951f0c4e035407e811910ae0c843ac871303820a5c1f480ff0266002c2308d60826704cc6a943e9848a547c31387590e26035407e811910ae07043a8824f92da24dc6a74119aa3e189c3a8870d2c1635446bd83af092211846af40fd81aa0914a8f86270ea21d4c39180fd10ae04642c183e90a52131423183af2f2216c449880898e1a1b0407d8491049e118404444c58ea61adc0a9875088c72f84b018bca87d3160c23185832a3e189c1b189ef27ba30121b1cbe310b6391a0a9c8e12551046608c8625048a035407e88570642547c0a9852904db16ccbc841bda7fa0f1a0a9c13327ba3972099c5290c4e1d6433287130b4e59143f1855300a606ec0ee83cf265237a208cc24501fa04644e8966113a9046608c82450c4a547c31380d501fa215c19089ef18062f4ca8f86270ea61c8cb0183370eb21994b30843d0b9609dc75381dd0b42041208cc24501fa3944b308e5281fb035419b82452a3e189c3a986b70c4a03f42cf828510ae0c845ea94b90376041612c826119c65b9207ec0d5066e057c122951f0c4e1d4436092510eb21bd43a986b70c4a04cc1908bd529724aa40698039026e06f41d7811901f603f406d899513ae041421e86730d260fa208cc7510e1a1d4c35b84912a5e57b487e811702a604620dece552022396209bce4f139e03ec7ba8eb882671d4436087590dea091444280f303b211dc0f58399026614547088e492c823aa2099ce4f10fa273a06ac2452a3e189c3ac8713026e04cc06a81bd09ba30941228133026e0354a8f86270eb21c4c0de875f04da25044828fcd123509b6a8f86270eba1b740c7943104ce0d8a0dec9e313fa28a450d84c51f9a160c51240d58266035426e81bd174a15d44b241c1974e2ebc0058bb2837b04cc06a8625037a135c46041bd84da035409b8133048a547c0de85830c4e13743ae86dd0eb2) (ReplayFast.packedGroup 6 0x4c9c0df81f5016e0e0c76a92a08cb3182c314875d0dba1d4c36586b70e461964349c92709aa248a32cc33729724aa40dd80d308f20e649e791b50b423f742f5c95109aa25522d2c60b0c521d44360829d06760b5c0938f58889b022425f84b70c16124c31487510d821d4c35b844d0b4a41947ac812d024e4aa416b829d172116967bf93810b4a034c95487e88b4b0e8c7bf847301e217ec3cd81d52c75113604484bf096e182c31487530d6e1c8c31285a502de11342628f731e1a557c069839925524f3c600946121e22e6a262c4c50bcf2f2c26a8bdc898b182c14b8255098a37a22d2c4bd0c1618a43a986b70e4616942338f7308e6034c1cc92a9279e2fda2d2c4bd096e182c31487530d6e1c8c4928e3b2552034c3e344938112124c4a686250642182c2d285e712e250e44ba45e79fbe0d4449a8f7c8b4b25a425c84af12c6259c9c08f0d29ee25aa249c089097e182c24985830c52182c3a892510b1234c48328f9b1a69124e2f38089097e182c312816f0926113431482550ea249442d245e7852e179a2d2c97b1ae911367ef844d06a210340ae4493811212f425b860b175632bcbe38d4b07d33dcc17fc0d32599095631487530a4e4c9c89d81f4826753dc78640d581e203843ce408982660354618862d0ea2494412a8c9b011215c46498c9f2c56306a158c57103ba16842c48104811304cc06a862d0ea61c8c0448c8b05622f5404e8c93224e3ec2158c62d0ea61adc3918f0d1ee60e640698f8c84ab160c09980d50112322c12a82b117aa027464991270a29095609980d51862251412a8a2912b650c212ac13301aa09541f440d582660d8c04492bb01a909563288fdf050a167c1a8967a81ab04cc12a84930c4a0c8404482ff0c5a1d642b886650b72482c2d280d509aa31dc2d38c728b4b52ac61b450faaa254aa249c089026618b43a987231e1a160c1cc8577279e3224648946518e10956044813304aa156c312832105fe07742d085710b1204142dc84158412594a17fc62d0ea61c8c7868399279e4eea12ac55b0c4a0c842cf84930aee18942c1862d0ea61c8c2ad85a50376419ca0b413382660bfc20a850f04aa182c313875d0dba1d6433285eb0d622dbc55f8fd713b517ae4eb8abb29163b0a12ac25503b20274044855b0a1e105409982ff0c16189c3ae86dd0ea249443a986cb1e1a0e6432c85a11fba17aa32cc60b0c4e1d7436e86670ea2494428a86588ccf2ad44e787a51d7119667548ea120223ab22f5cd1b1a2e4044687457586fe1a6a17fc1330a1e105430586270ea249442ba86510a3a1384a1582fe8aeb04cca6c850f81124aec12a441582661ed412a8133013a35ec36d8be70783575c6b942558c1604cc31387530d6e022412a8bd48267105430585eb0c4e1d643328133013a199c1e094a72cc221b436443c18bd6105430586270ea61b2c3338d090782143ca284415882a168409987b90112156c30585eb0c4e1d7436e875124a21d4c36581e1013a199c3128613074e0e849e1878700f2087c1118cb72d5e1ef485886571e8e089c28d84e10aea3f74a1597b48aeb182c31387530e6a52bcaae86588267199c20a8089026617ac2b8860b0c4e1d4492887530d6e15d4b308f7301a64aa4afc45758d6e1a4c2ba84dd255229f406c89968ccf105436d86668d932d5439b8e7c8ccf199c2f58415011215c42dc86250642182c313875124a21d4c35b8f732416034c95486930b4e53ea349d43528e23022333c4150db604ca32ec4412c8904ce20a80890c16189c3ac87130ea61adc09946599b020b84a2841338c163dcc0698571255204cc5d746438b72482a2f5c5830829179e14e8b8e8b4b0c842c78244882b105404492490ea61c8c2d285e59e1a0e649e78a768b97538cb288f1e8b4b4aec04445759586594455b4489a65a057220ac489011215d430586270ea61b2c35b841504aa2b548218b9a8aeb182c31387530d6e105412a8bac8913022424484150c4a0c84a1686250aea164a2ccc4411c0515d62ad859f048a06ec84d8bd109b22fdc249cf851ef1105630584150c4d1226044858f091112469a193ce8913182c31387530d6e1c8c7b98f0d01a60e6495493cf108510563a98723224e4f3a122c2850b3e041209bcce30449035662c8ae50e6e315205dc73716590226044858901aa04dc05d8945048a28a40c78c9f2ece306a122c0d50176322c1228c930112189420a83210b1e326c2dc8c9f0b56482a20ad5d717cd0fa664084d918ad02ee05d80d506c7513cb7940bb90ae189419080d501120914a8f86270ea6592c880858f0176189c3ac86650ea61cd46448c53191a06962d393c1082a171a05dc3cd0e46419c29393cf007a0e64239845f08d2103c0fa91ff034a02ec1c086590dc210641ce413781aa0224122951f185e30c497b86270ea61c8c61693cf0eb2199439a8c2f184a511c2c78c3281ab02242c480d482432e6426c8b9281ab035404482452a3e189c3ac86650ea61cd4391862510ae592c19091010b1e0484b05965d06c6578c4b6896b026e25921b1cd4f1a9a34dc09bc52916450486b25862510ae0c84a8f86270ea21b043a986b70e4604dcb2591010242578c1b1839907da4f3c8fb89c51256122429494cc86c711cc23c846901a6103c95491ff1246100c493412186c60e641fd93cf2062)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5c3a886c10d964e4419d97a90fca0b5c05c81a303961aa406d400983820224231861308ca0e5453b80890382118c3098465072a182c31487530e461d4408e80090bce0a742c0465f89ba208a1cac60b0c521d6433280e9072a19ec23c94b5073212cc9938e4b167e56042d48e4c88cb047432f860b08c9184e333861308c6070434d966127591a6e30586290ea249447258e712afa3ac2309c6670c26022453b867b81d20e540b246678112118c30581c10c521d4c35b8527219a199c1cc847901d2529cb3095f88c27184cae6458193fe135c5cb44638112160433d8a770c1618a43a98723023a00242c796050966118a33dca770c1618a43a9872310b6163c41296048ccf4aa44358f608cbf197c00494de8cbf500c26e8e03095e37a22c0c60b0b011966a05939113e1184e42d8bce8b03022490c84658c521d4c39188772a39070623285810cb207022f2c5a92741070623285810b12184c2b8860b0c521d4c3ac8f390e26070416c82970966197c26e85e51a7e117c7e5465f94b2002c52a4659811203bc0f387ab0ff5184e2c185808bcb1adc23a85e501a613749548a008bcb11d406992a9174916062f28465011203bc23c860b0b01179623285e48bcf149c43285388bcb182c26280d308f216061cc93271b6d131630586290ea61adc9548a0109ae2ea20f3d3af03ce184c7c591db074e1e1a232cd3b0783022407ec0fd03d718f44254165866e05fc04293d5255d03f6074817924d2406a06bc1bb073219ea044c08901ae03f44a284b7097e319c6228f0d2abe4e041cc8c930a2a322a07ec0d701fa24ec4ca40fd82ca03f404484bf01ae182c0f586290eba1b741e08a690f4a37721e0cf0d0732182c314875d0dba557c9c086670a2a2ab43d28eac83d7035c697955f1e1a35ec9c083c082cb03f406b860b08ce215c23a8bd50267034c88e40fd811212fc25b80d70c1618946a88da92c9618a43a9875d0d6e1b7407e8a8b031e4efc72c40fd90ae0c845ea92a901a611e41fd8fc281af03f406b893909aa24f207ec0fd011212fc06b816502664e0443c416581fa022425f80d702663c341cc81651882221c62541659e1a0e64aaf9567264e4fea099c4b7116903f604480d7096e12fc42b813301fa4e047b98b7b1896034ca368c0c8267022442b80d702663dcc0698f0d073205945c28c9128da305a0b2d32721e618145c64133896e03f662684d518bd035e07e829f026603f406b860b01121b6c0b286290ea61d6435b866503d611347b980d30b064aa4497890312462324490444dae7612cc4c584d5133907ae36d8f7f01a64aa434941658db6182c48f829702ca258c1f4879282cb0bfc7bf413381fa0a7c07e808910ae46d4004869281fb182c04484bf01fa04cc2d286290ea61adc0b28f732702034c9548a5d2702215c5c841658112035c25b84bf01fa04cc30586290eba1b743a986b702ca2c740f58255a112297a0f5c8571776160c9548dab025a3c520b2c08901ae12dc07e81330c1618a43ae86dd0ea61adc7bf80d3255216040f5825502ca063c26e8f151bdd095659e84d713d507ae42b85e6826703f404484bf096e035c305813327022c2469a86290ea61b2cb1b8ca68267182c6928f7f01a6352431487530d6e4aa45d3885709ae293207ec60b0c521d4c39180fd10ae179404480fd10ae12dc12740fd8c1603f4314875124a21d4c35b8723011212fc0998f0d1ee60e6406993cf25522f04600955f28e216c45fe4133811212dc26240fd811212dc06b860b0c521d4c39186cb01fa215c16c8f0d07324f3c58840fd8c1618a43a986b70e4603f47868f730732034c9e792a9175903f65d38b0d208e353206bc0fd01ae0ccc226860b026607ac2d081e7275e2084309947d058e087c31487bd04b21d4c3a894a9044e1b2c928851b126a13843248975248625820f5c0fd03d613744c880fd0c16095414e84d712a907ae07e844d0c1623e412a829d11d504ce06b8333089a189409985a103ce4ebc30983a1074e498c3c382c7013a160c10f86570b722b84320932d012e3b4a099c0fd089a182c044813308ce53e4b4241338266136c7e7413391ee12bc47940fd83d6022425f80d70c1604cc2d286290ea2494423280fd013a20b46648ccd20223312232c60b026618a43ae86dd0ea61c8c232818f09ba4efc32c8f0d07324f3c70b465988ca04cc04485a5096e135c67044658c1604cc31487530e4602242d284b7089a179451b4133811212fc06b844d026603f479c41338c16113404484b7026618a43a9872309ba11947868399279e34f2232c089096e182c6a68255053a32aa099ca4d0266294a0f5c089097a12fc25b80d7089a07ac07e826d9b26137453141eb8c162a1409994e481fb079c1d1861281af113404480fd03d5002630586290ea61adc954909b00720a5c2939327037e1a6c0fa80d709ba135c1c1865f0012119437484b3073907ae0f5860b0c521d4c3918297259a034c7b9847907324f3ca048f7f04da1374249c98b096625da136c8f3096623ba07ec089097e12dc226860b0c4a18a43a986b701fa09b49c08a5c84db162446e912f14bd03f630586290ea61adc39180fd1e1a3dcc1cc80d3279e4aa450640fd8c1618a43a986b701fa4c9c1cc847901a64aa4136444d90ae124c22686588d3700e431487530a4e) (ReplayFast.packedGroup 6 0x21de2d3961090db4b24251486b90c6482242ed37710ba073c18780b1065a5c9c07197752e69185e30b89dc89c7517473e84e31ca52196a2e8e9690c739a4b91979709c6397a42fc4b7097a379a42ec30f25224ddc05895b92c29216ea6c8aa529da5764a714855ad72095a428cfb721f51c467478e951a022d643888e98909b3c341c68fc6909759c41e287f58fea1292421c5210a3a02bc2ee88258852115a255c4ab0046103a40bd21d07ba484a189c81706260f4c1ee9214902f484481b83d7241d08463aa907a82cf08447d583d302ce3d9c40b81632141208e2098d92902f42ac1e990ac901b18443d147f58142096a3f9d11b221a3f92058c857016110fe6ef8d9d087e3712058c30f01611fa6a90815d261e1d0ca5947cb81f641723c3c2730ee309948ec42cd8bfe11a478782cc862740e41e7903a81630c4419680b10f560244b93847501c60c4c01282a500f10c4e188832d01621eac04a828b0122091c032836f06ae0cb418880b10f560a2c1bd80912e4e0c4c23983a10c6a579c15187710b251d36ba5807507160dba358c4f50656401c91c45d58a2e1fd2195c80d137e10f44c740b1865a0cac2ea80b127724a4416793770bf20a948dc86b128fa1fa42d146a98d522af2358c0b10d61075e3f9900c8163579c196874d00a24ddc0eb832b0baa1d34028832d0f4a4c442d191b90dd602c4483474d88e64ddcb93467b935226d427489e08bab0cb433d92910bf21d3487c86530baa0dea3a6c32d0cf64a4416793770e9a51f4bac87cb29d91d36358867babce1d3433d81e10b251d3604e963480af1d3402b477f9d924b8c2b141d783ae0e841b7432b86220caa34dc77f0d350dbe3c3836e901b10ec22089968e9b55543a64129a32204a4872480ba96a261a404cdd71b4e13a46da47f5a3ee403c81846758cea4d8a3f9d18b07ae463a189c32d06265b1a3f4c28d0aee40823e8c863109a205c3e887af01be2152120d16720f209048bf47e3a02a46841eb91a485a7479488182d323251f8683888ee8f97189404e8592880b101428e45638ac63ca494196188f7b22e4bc797b11b8d1dfe8ea877e8f73245c25a8b448f6b10a428e47aba65e01b407a82ce8f4b1954b9e46179352278430b87a38b5243723c4c9dd1cb62dc465080fb1e0d1b7ea1186df245240ba3a6c74d097612b44d4474d938212d472145178a2e40bc1ea902a8a2f0f6428b467b86220c4c327867b0c651c6638c874c8f03139c8fc436f9e1e0b220e0c1c1122227144ac836f2e591dfe6ea8de08ebf10ec713475b88a6480a3a6ce411d3a13a4b344719ab4a5a0cb3446dfa32e0f3c81446c983160d5a321cebb0c8519ee2f6867a8d63585494846a989ae3a0234dcdd91bb919ee189864f0c6617c4bac84731ee2151c19585a28ccf1e743be93da8cbf21443c484b30f01172ea698628880f29740f385cb0b02197420394cb09ae2a0232ecde509ae29c232ccf2d0116573c28d4613aa3237e42698e048b97135426e8a9d1506532c54a4581a4be29e2262c1a3093322dc26d84d71be9119632e800b1bcd101e7008d91299637e21e0c5290b62535c2408552872b12fc25989a084bf097c26e849884bf27a426b8b2e8397097c26e81ca84bf334426b8a3483cf182403384d71de5059607481648383272400589c481ff1824ad8806681fb137c36f840681135e7c9a582288013002404480ff06c64ac407e415183763e3a07fc0090a1d039e1a394448013002407396ee81f3135454b40e78112039c95883c081cf002473240d780e601bc12f400980120224bc4800901ce035c07c80fe81cf0024073865101fe182c314875124a21d4c35b8f730a3a034c27092a9285657e207fc00901ae3dcc06984c481f3182c314875124a21d4c35b8f7301a64aa4a5395852bf1039e00480892f12182c31487530d6e035c00484670fe6537a06bc0892562002606b80f90112002407380ff01de3dfc52e84b3049d03fe004860b02a20222073c0e7066a05fc07f817882a303bcb0d815081f3022400480f901de079a07cc0090666182c04480ef104205440dd932a81b757ac1378f4881af00240e0808901ae182c077847907324c9c0a881e701fa036c30586290ea21b0414e833b05ae03e480d40db81b6137426b8cd081b7072c06d415194ee03bc4518335110205fc0bc877f01ff1a24b0940db946a4e444f440d78112182c314800901ae1b6c07781e70eba1b742c1908b1549035e0e08009011203bc06b80db0fc233ec9c8874d16ad036e30586290ea6149c866839908ee33bc22f974e81af182c0e0800901ae196404490f70011035e86680d724b9002607f80db001202240a880fd08c505460a888912a5a537a0a8c4b909662f7a07fc00901b6054430586290ea61adc95480d3052e11d422f80ff1efe29742598571259d068e26e84d509b22a420a8c1c1011203f430586290ea61d4436086cb2362490c13596c081b7022406d815101fa068c1ca44638cbe515a1cac7cb09ba20220d1c583001105465e780db801214dc30581c10c521d7436e87530d96022408e81a30a0203f42c194a701b6137426b815119a1036eb3080db1502072e26a8a38834707040d181cb154a5984a7141cb83460704004856b0b95068e00481c10112047429b815f2362036e84d860b0c521d4c35b92a90072)) (q (ReplayFast.packedGroup 6 0x188caca4361823e15441a8901f04b64be41b0455185c24ba449a8c191f62559c25f94f48a33038c786811702ce019428c830f0c7e023c2c780f506a218f400492e90aa24be4af94551a0fe0884a34806c86273c3402b41678aee023a0a3c06b01de051a047c167061e023c2c883128a6300245ba80091d8a34846c690431949059e2be808e82b703d43cd408f861e0d44047815b20ca059a196c531103a22520adc15b03c20194162808f0c7a164c0e0d37f08e9056e3fc815b065a023c2a88587061e0194199940d2bda0e641a8863d01de0a9c319964b0c061ac497c81c10e22148428e843909c21b7a0e0c1c1138d1c469e78fb1139d1ac61708773126a185e1d785bd896a47da2a8c32d00ca18f438880650a320cb2298d20f206e0f64909451facbe4d2228cc63d0c7e1544239432d811e0c3c189c3510d61023e187857b011e15c408f408f811e0194162830f066615ec3758009013616f20c9c0ad08ad023e032857102b615ec187808f2a42064c3fc82a78c7a03bc3e2419380124ba41a883131ee60b2c0a382a7022e064a189c53101de0cb2047c06502b615ec31e830f1e1a0c4c28c80f501de023c28f806c8a331464165408f9e1a0024974833306a20cd407a80ef2dc2023c21c92f90c2d023e004808f11010c4e7868065061e15ec00492e906660d4419a80751d921fec18987890eea11da3c4cf0d2dd24cec00492e906a203d483f806d24de4fdc05591bf0f110c4e78683130872185cb2592f88c2f185c4ec481d87be0f4481c46eb8eea11d21b8ce1515623abc5b18d771396063c13e971e86570cac1a3834319510cae607833f1849059e2dc86ea82b70c3c032833506660cac0f082c5039e077c40e815b1e9e3ffa0add4bd08a611dc001846908d6119c0ad809b0fa20dc410d8166903b0c3c00483352c690cae032863d0a660cac388d75505950cae299857b0b720c3c1a8882b0dd620ac0328333103a0c3c31e85330af616e42c3845306a218fc2a884f508e645541cc95ed0e220cac11091be90570194187833504fd207603285330c7a3b4213fc27f29d2538c26d8c148ff344941654533861e0194150c335054114c600482bd066618e441b80f501c614cc3ed8531250616f23f0c7e102fd168e1a885a28f571eac28fd07f0a3d1f2e61a8973162e1f2c6aa47e1a63e025496e47c5a0fe14823c7c9d912be272c4f0884f122d16f62de807306a2235c3ee882911c6237c97491bc8f1734146b8833b190d1e1604b85be80cb215c03247738ee633b23bdc6110c8e5e043b54773ae4a0d1cb218caa89c7138c1ea83e12091138e82683d9246110fe271886486cb430c12c42c99a163abc6bb8eb32c563a92152d23b087d019603280ef11a109164ee89d306ca272a082c3ad0f8901960328105039e077c12282c9055e005415242bfa25a5382152d5c11e1d09162ff82bf08e9041603282c7278617fc2f982a5048a041423987c50132026c85e851d0a4213fc1f5960e848b0b1c15285ff00ca0c3c08284730f8a02447bb857d07f62242082c065058e58543f595b880cb041412287ab015a146c04b8065012a024410d82c7278617fc2f9847321da583c27f46eb8d36479a36fc7210e46494439f864912ea246492289de848b091418783510f4201c411989350ef61dcc82c878a8d67115c36f4595a43646ec2ca9224838326840e089c88d6316e400485a3a5d23aec8f34245820a09140ec85a30c9a5d5a2d1c30f048a4e9c7d185ff0be603d423990ed2ebe592c119836086df10f486e4245848a2342196c00906a2047caf992e923c612d4af491de8657145c167d21d207a0f5c90b4245820a038c195847301ea0cb418782452c9608cc167858d06c10b3e04782cf06c2168ca3b4361801257ca196d47d1ea90cae2ff971a848b038c082830f281a091411980090659091612d8f17203e146c328970483272144af94105861e0414048907d0f561e8404d809909f6064c97c88af0ff220749bd882a83271e143c7410583263e8c2fc81d90bfe17cc45a8245054a4e9c07a8f0f06c20cac2bd86330c76041485c941a8657114c2c986b10be65cca0c9c30f0326163415042cf86a21a6435989070dd6058c13f4193859e086c0c942a1801253b20c9c2cf039e077c1b78023075a0c3c0c982c908ee17cc04782a107123f0cb0781168327008c0e781df075a07841878351057e22cc11989350656064c30c87e109ea401c229889e9167008c08b81130142561c45f85930c323ca445942cf861e0d4416782c7278617fc2fc85f3054a5cd4867832b11821eac9ff80ad0156025404b926f08e60e2427d960f1172419456f9077096a12ec67696431a95230646e823286c317fca3e8472865724d41a887e108e60e24229832b2c1e13d44604193926a00244ec891711fe27744f089c112e616a40c9836091bb5b8412d975f012a0efc44848c1a00e487a45cd1bf0e32479240bc817207909160ec8577048922d63d593ff01562152459c6192ebd202e4e5949513711ac6011811700ae08cc358880a913f0cac90f4805812a0a4a150c93506a2056c40282a082cf0d440b3827f0625225681e83d3242d22461499020910f38ac26e8ac4910b21f40ae48819b9a217653f84d71bfd0cb647f84dd13310c3e187885d065a2342435c4f510d521f62dc82152659) (q (ReplayFast.packedGroup 6 0x38946f68a7b2ed2336215ec06102ce03bc7b781bb2766189c3a98723057a1fea129c06103ee059c151809d1ede0b2c2c7865e831f163c1d4411982320cfc525409d813a0184151818f0c4a059c0dc81cf04a6007c03a8535110a4f6a129c46708ea0b140e780e30c420a8c786874d110a1eca0dcc46705460c3c2a4863927b611cc1c7853503ee06e42c983fb0449063e12980610546059c18782c9031e006c04c907d04061cca0c7c2c903be073c0c7825300c2059c9d983ad08ea11cc13f82cf94ba12fc22642c9861e094c03081670c4a0a8c7b7854901c618f418a82cf0132026c27f82c8862b07dc0dc96730b2608942f89334859f18940b380611ede056c13f8592859b47cc5508d691c7a33f4bb489ba8597038c07a8027071a056a164c51d0fd5094e030816727660a8c18780ef059606ec23c847507321dd43df853f0e46094c39f8a4b22b6529c12f87370f850b06b6596c91f510a6e19f95728373201497883530bde06e20c7c09d02ce018414d830f03764ecc0c78a7685430a84a7442bd8f7e4614129429b80c2059c9d9830f0546152431e863905350a8695e86270ea24944a7194d919de50a4b9887188537189414d862127b6529c525825f04fa216c7868f81071a14d41a981f705e10a6e31292bd0c4e1d64a538a4b04be199413e92452c3a216a001c77500060db494f82bc84a71f0426b889c83b3097ca5395811495063e0c7862724ba1d4c3ae87230dba461475c8eb51a1e2d9c5a38d7a831f178478d41358b56560208cc119096e04d20b3c2fd00c1023e02587e080c301842c1830f011e019418b811f80124ba2047c08f061e01844168167061e019418b811f1a423acc5ba85311d8a38ac36787150b363a2208fc85700ca0c5c0b38a2d04a60764032831702ce018404786510542063c55e811f13f1063e0c796910495094e0b38065062a0c5c4a4861113b216d43c741d9811e0184187882d061e019418b81671aee2c5c61a8cb9053a36340308d850a4e08bc42485b10aee35fa0b3c30f0011047e117827904a5023e187816700c2023c9b3822700ca0c5c18781d9023e3a7c6818c851ade184492186cd0da21b143b796c104e651c208fc1d900c2023c9b3822700ca0c3c18a829b023e34144e18c870c160b3c3f2411f861e019418a831700c2023c9b3822703b20a6c16082c9023e0b32167d243053a1b3436586c50dae0b5c093835e859b181449f933124850b260308065062a0c5c1878957023f12fc2c7811e85834b84960875d0dba0aee134835c853735c46578c2b0c0a4cc437d41d980ca0c5c0ec808f00c24d9c1138065062e0c3c18a829b0972047c2c78060853734ec283950326061f940ca896082cf059c116c78b182a437a0b3c16709b20caa0ecc4d909a637fa047c857011d02e605c84ea839356bc6ac408f80ca0c5c1878061062a163c2bb94ed2ace023c31487530eba53a40e595410c26097c36586dd1142533a047c901011e3064a0b93031b6d07167558e151d4a3accb468e7283434fd4228408f9fea12fc405406180ca0c5418b830f00c20784004808f1d8227746c48ca11d8e184468e85711d7651c414d87690ede063c36586dd158258dc19a889316e1023e030858900c21b6c1878065062e0024443830f06a2019418b800925d206842dc8ebb011e087c13d91c8811f002461a8d330c22023a0d0c57100c102f66ed8d9d080636ea047d0dd087a3512030c2bb061e002403283171d760d4497485b9011e02f40ec917b04760f34157820d04464664820802f0cea018205ec009079a0abc05e81a110ae2b020d0c4d71d0902f697481a11a423afc7598b751b1a3294292827d2b3a1854129835d045a1b5c39186cb2e9e46147d897010706071420f80bd2535068697482cd05820b24167860d0b56511429296cb0ed21dac3b690dd0e461c743328fb10aaa154cac0803d083e068427b81c90d561b9a167cc9716d20a7413e939928261b5c3658327099239ea164cd13160a16aca22845d2b010b061648d0b05822d8a166cd7f1aee30d458b8cb90b565114b65829d0ed21db436586652a660c92160c7cf0edd0aee2be808e8543291426e8cdc84ff0e7c787408f80ca0c5c2c980650446215c0474147ab6639ca047c0650432087c1878317062a023c08f8f73104211e4b25833307323b649de8009046e1aa41b887cb279e1c841b181cb200a097a047c065011e0c5418b830f06a2047ca16800925d2051c0128ed9065a3b941e184330a35051e187835100ca0c5c18a8219041a0aec160821f00124ba434c86a9278650b408b811f01ea158c196839908e21e541508559028e52a413f8239275109fe11b85951f661ee20a3c27f028d0a864ec89dd139627844a4867b2af109fe271827f096a396c72f85a91cad09fe4ec89dd0b522782047c065062e164c032822300ca0c5c18782a100ca086410f830f062e0c5442b808e82cf563c26c8d47067631720a3c7870fc5023e9e1845306a2047c0478ed91e9e0b3438f805704fe11d439882cf05761dfa047c11f06a2114c189827f102d0196047814700c9023e047806501de160c1b080ef08f10196047858f02ce0194047858306c33d3c37542bd8f660b2a0b3c47900cb023c2c7808f0b1a019429982a700ca18f404781670a32160c29982bd0c720c3c027839906c2) (ReplayFast.packedGroup 6 0xccc1b081af059e15c419d4361866606bcb68837306c2068a18ac315095e12e46d74315862a371a1b9c571071d0cce199828106e615c431687530e6a54347328613236216c429488bb0599138e078817e86e70dcc2c18333035e09fc181828b21a6124e1f4834d08cb4c0418bd17d062d0fa6198911e876f412c7d380af10490dce19987cd04ee189442d828d066715c40d783e906620ccc2d0825904c24e94181822527fe5b4407483b702f10cce1f481af06560ccc1b9863b0fd61194b4c854a88cb0e841d3877d08ca1a24978916b01c2009c244c1f72aa511961d383a123a208921b9c33307d206bc195833106e60ce422ece652a1a516c30943e987d206bc001833b03bf4af42c181df294d113632a852108960b121f4c583035e0d641c790e7257a189c3ac87510e2619949288aa529b23efca7197cb0b5211946f594d51c090e3eb6890e706e3412c1b6cf6b1f4d0d862338621021a564219dcf730f76119cb47925701ed0cce18181ae865b0c0c112432b8606232a18bd6bd1771068e0d182a0862b12cc722430f89ea48248fb920320620f5c3de42b1892612fc46241e1866e0a0415895992d4906be0f081af0a1d0c065be84d9170507860d781e10012528c113860b0c521d4c36594f3236107860d781e100120cc4001860b179e18a488e87531cca46c406986cb059a56ac7f942cdab4e2cc20d7c1e10b060b342d0800925160a1c8258fa70bea10a40d7963a85fb431c99c42cd83c200247d382cd0c6e195419885830b12210cb8294848267182c09942f185024cb2176c9531c490ba62b88c0485c358ec06a9436859b49842fa90af0a960574b3b87431e590b2e0558260858b195428e9449048d0af62d08260854f2f2421e8bda84ff0a042b885a1251642bc2dc848883c3160c00181e10b1209fc23183630542182c14b83e884ff118c1b184dd09aa182c14b83e904fd03e626e80f8854319742598a5c84ff29842598a8283c3529c2b8858900060782129c1a514cd0786ab381df1ee60d8cb11846283bf29740ef87b10b0255ac32e41df89ba13540298a950b4e2a5a0ecc59d1f7d073ebe08dab096e26120e2c77320ca0ebc17041b9ac3a49120d0c6210c02129c16f815c82cf08e41b2415b9676351c70f87371c49023604693f501c5046669c953b1a6d041608a823281eb0e34075401f803a007c29a40eba5023caa071c84525b6177a047c11106a501860bf808f02f1000e030830f0fbe000a06fc201034201b203cd39d02f50196048806c8007215c0014015887a1662001c1670006005403c859121223c342c4806508ce11d42c896f104fe073c2c781b880f3000c233816700ca0a8c03c85871da218d439893db2e2a3c3203cc16700ca000c18796f10546005406f80790b26094ca76407988ce4aac166863927b1000e0b3806500f2186c00182a301c603bcb39820302ce019403c85490c7a0c0203cc01502ce0194b7880df000603d407581cf020a0c3c00a80eb03c2000c077816700ca5bc4af98f53058a06ec3a482bd29da046432887ab04be297403c84b50ca232dc32085210bae45c208cc1c505421c8c39f8ebb03b103ae0ef858f002a000c0ef858301de0c3c15382bd01d6218c27a8313245503ae00a816700ca5bc406f800303be0a9c07581f702b503ae00180ef01ea059c03285490c7e03ac036863d0232148215ec1c514ba0e6c42e42a7802a53b40b380650a9218e400a96f101be000c0ef85831db20a8c07782cb046e57cc31e830f054e148408c82ed05d24be415e825f039601e452e822f096a46da15ecec51b0a0cfc68c41df82ce019400180f501de038c00a96f101be0a8c18781df0b260c5408241df80ca152431e80150b120af2001c16700ca0a8c18792c71ede18e40e781e103be0bf430d820305e241f400142fd82ce019400a96f101be1baa0e2c2fd03890af615e94ec85fb345475942cd83c214b42978f0f1edd037e46b87c910521f7444180df114d0b2642e84dd14250a8629e93170a4a3ada14fd4a90a4101e66f884d51c6d005600a96f100c1005603c857100f201840f082fd1ede03bc03c81e100c20bf4955863f002a55942a585890b063dbc1518f270a5a03d4071829e802b01e40f0806105fa3dbc077807903c2018417e8f6f009e4aac31c863d05463c9c18782af01c60e8c00a858327b60af4aaa82a0857b1474ae788250a410a7e787953d250602443e8806d0d65005600a879c851f00bcad4409d8ee246aa03cc09d0aee01e20d0cedb05e104662ed822481d70a3c0d0407980c20a8c04e81670c4a0c3c075862108ce5e24129811908ea038c14f8859057a01e4786838907160e349e2965502b90af631c82cb1db20c4a14fc58f0139094e3108f0d1f02163ca90884d031f0d4c0ae4119af124ecc187858f29c65394a6c94e91f7e1814866839b19de0a7c3cb88b681d70af40b3809d00c203ac9d981191eee0b3a08cc09d00c20af407595550232073c0ef96df0fd6521a08cc30f02ce027403082bd01d64ecc87082cd2b964af40c785f108e60e647d894d90e4204648f6418f80c2152431c81671ede038c04e82bd01d60a8c129967281d703ac077847508d2063c23c42bd861e059c03092bd057a189c3ac87130ea61c8c9d9809d0b1e29dc203876510d20c5c1648d40862f1374bb58ab48593)))) (q (q (ReplayFast.packedGroup 6 0x43143d3829107d2060c0b442cd8a4a5e42150cfcd16dd09fe7e68af2826f0c640358281065e09642be81368417000c1054253868655ca105c1e508c5079e76c96da83cb05440ecc11903b229da0b3c1672835076600181d903ca2a0426b8e0083cb076402a8b870eba1b743a986cb0d6e1d4430281e709ae07920f3ca7b140a28d42938fd883cb292c231808919a10766001846309aa072c0ec96ef00ce4c9a0ecc39905323c340f382ff08f1015602a83592f9612620d7c5252a4d04260a2810906e1015608c8a7700aa0c0c32a8fa503b206bc7e68b3b09ba27ea0d7c055277206ba0ecc0552772118a0e7c3032841015602a8119039e0c647d3904b08525ac4b81851f01a63c341cc8a772c4a077c8eb825e839f076408c81df069e31ac0e741df8006118a0ecc0030232559c23181cf8c521d4c3a8872314ee0d8cb7782970bcd06be5c3875304be41cc23140f98caa062c2908fc508920eca02ac57700aa59f432a80f90b9a148207cc32f0b3e0a34a2184512622004c07c932d1ef103e6225832f0b3e51aa071d29502ba062cb2a83690bf21d2c2f6865b06ad0156001811903ca01542e68fa680ab046402a800303c9015602a8339051a194c001811901f20c6439c863f269e038c228851d089a13840c5901d0de63dcc78680d30732118c0d78ead16ca406468641af839e475c395943d160d03e62c795670006046407c86270ea61c8c35b94b5035e07640ef907316d65dac59d41df8006077c60241af84be29dca91846281f352fc167405584160a340d780550ca6163c07c851d09e60b3a07cc58f023252d4ab380030c4e1d4c39186b7203e097c07c81d9039e41cc1cd8bda835f0a3402a81af0417000c08c81e5a9c6539412f952329bd077e0018bdb2ed653020ecc9cd156630048978c90839f4f3c7d88eb8835f0a342c78653000604641bb863f0bbe112c0d794bf09fd06be329851c834b16a45f441a3a26a50920b4c46507d104662b880798b1204640ef81a3035e18942c186570b7205a42d0833706aa035c85785f50bf2057417082fd265a01e49d5848882d305a431281af034604642c185b9034a5554189885908ce18841d092ef1f2a05749968edb052506960d181192362117469d833f2a1905a631281a303be04642c18657256203a495e86290eb21c4c33281a502d248fc20382cd0a661cdc30941a58b420cdc1aa90af02ba21841a941698232068c0ef92b1257a18a43ac87130b0639942998d3b2a1a5cc48d841198b1204620add4270a3904660d781df0b0612340d1815b0b420cdc06b82e10732069495e86290ea61d643a887350dea1c4c33292510e1a073c08c81d902d20dcc28c41699cb2377475c96411c49046600181a3257a18a43ac87130ea2494438681cf0cca077c2d0833701ae0b841d381af07421df408c82b104a61e440fb9553044e05a47cd85e5067e07920b4cbd502d251bc0f24119a57a18a43a892510eb219940ef83370b42068c10595452bb216a413b8259044e3d4440493a102320e3c6f5420b8c521d4438687590cca082a0e7d2bd039e0f04aff82a104fe13546dc8e79299638d213fce551cfe414c6c141a587420e9c23386211f023e5492b852e82b7077c2c1848d034614040af80030a624af431487530eb21d4439a87130cca494413f853302b64af431487510e1a1d6433287130ea61cd41058ff90b52069419985e5101106960d285292712154c1c280fd898e03f20adc2ed02b60dce0d2923c8417581c1b993a109aa082a299d601078213546dc8e351cf2532c73f427fa57a09fc0e7961704a61a6cac04531835e077c2c1848d034618847868f811ee61eec1d0952101c214bc00e809127f20d4c036829325ea0574298854127b514c616d82e5044914be1d0818f0ccd1236a9692b101d24abc2358479074e14bc32c848d2d4914beb9f916b2e0a1482283c65902fd123696e9705030a146a1e0cdef1c5238846cd94cb1c3503960728d94854333ac6888cc9091a33d213fc4bf0f2612cc13f42618f6a1482129d61f04c2349469783c11a59059e023816683bf13140d18583035e000c29892bd0c521d64332852f0b06077c00181af0a620a8495e86290eb2199438987530e6a14cc26e82532c4243bc547800b1571094e28385e504a514ce43484dd09662a2a298d38106c1077e2c481de8a5f0e8c23985fb2c76152c31d825f294e06e452545199be6387c0058d9e83bf000c0d7836103bd141e55d8f93151a532c55b44079c7e445a1c7ccd720a637e207cd2bd0c4e1d4438687590e2603e4203837314b903e620380f886e738646fd848d1bd90d86873833a84c312cc1304333966a335c5e991ad1a7d09fe4d3890b1192262a130cd531a9e5a1c69b41d983b212dc259898883b344144d540d58bf6035423b41a38b120984140833304c2068c3128583076e06bc978837310b20c4c1d383a10efa1e44104955283470ccc1ac827f03460762195c3a70742199a0d1c33304fe06bc2b881a308ce32cc79196392ce109fe3e68261866606bc1b083310b060cac2d0825904c201cc04282e107421e441c7827f2aaa119c310937325e50e3eb6880e90fee22a2195c331066606bc312837306562164aaa83131ee60e9c1d080e10cce18dc31a90af25c60574036834d26aa5cf21b9c30501d2423c8ba43618006) (q (ReplayFast.packedGroup 6 0x1afc36880888baf18a45c385d68bbf378c699833f1995175e3038dd68b9b5a6c5d141e983d2075401345b5aea22bc22ccc0bf071a203a030c47508f211ac0304581830e00622b0c7ff08ed151607c80088a83461c13991e6892b125439345318352000c0f6438f871e518a28bc3191f4911960e1846489330d440ae417f81d207ac0bf446580062e2a22ed44d0e550ef61de861d2ebd114621092750ec51126209939e880b4c6c983848b22da3c2a1d2d09d20c20e94b3c812d1fa50e968308fb91f790d9ebd0879e85e7499c161851a84230f241e3809728bd045624c83c6818f26244ea83af13550306060857b022903060638211022a031c2c6845d0c3618cc31e844908e60bbc070967301824ffc2ca817b012a4a5a060c45301821662177d68f01ee1df44bc4211822a117423a41058f7a1012063c0c72aaa083c0fc81f704220bbc07880e10f3657b427a810485df11e423a84f52bda11ac082d209061e401cac681048423080c0ec40c7818e163408ac05710d5031e0fc859303ee031c1d684c501e2186c17981790c7a18ca063c1f9098a114c0fb820f0b3211d4078879b018357b428b830e811b0c0c02a808d02b24b7c1818055018202340ac857100f2151c239408d80aa162402a81f9011a030602a830301821504232853100a903062c3830300ae160c152875a811b080c03c40558606030432a808d0ffa031c02a81590e6203dc05f811505dd0156060808d0caa015408ac34d0a89015618187fd018e195446981f706c6164402a82c8818f11d423c85f108d60e9418095c681830c0c04680c1018e056499a40c7841e0306046857d022a0234108830302b211d4063834d01821312063c30305160a0417780c7017e0d9c19880f12b8510168c9827324190d9e2c894ed01ee013402a4211841204560468591060604542c7822503765b341a6833902b211d4069801909ea08448e292bd0c5242ec49441598be2114208ac1f7011a056408a84c4848b3f345fd421189ea218c457824482b35b341819325069a0564198817905e611d20acc30306b205642c0411581e25722046c1150ac2023432a84050a41064621b86ee822b0c0c0c8808d0caa15841a6811506ce499208ac3030caa3e9430f830103f208940f69707001e013408a41918ac20234961834d0606064432a836b0b264a941084115822a4d3423b459d83b20b222b0c08d0caa4b0c1818247051a148428e856103125dbc2c94191851a164a046d2c30606015c04681910b3a164a0c8c33106063d8a046d2c300ae0c0c2da85930ca60a348e1914f1f4a0dac978808d04ca45c48c88191040601522dac3030b3b187c0fc83010b3a46dc11b82812cad167618181f904d646422cdc27123c5166627a85b90d361ef4906459580da173c888458189ea3f0c803903322a244cc33890c08ac711cc1d088068aa717ec86383ac897b12f48e745519e460ee4403454983b6095a2a0c5a103ba528c9d290d08a7b44241d696388a6b138494c444ba016028a108c0a308960844a2c45338c365de2298c587059114bea9b850528c5146625e90e68a0f37442728db289f710ec70944e38b563ab217fc1eb05fd0bce92c80ce8133493404d809909f60bca263c5270b522a9a25ec4672a22205224cd68f27f9124e21e976c891b52c48c24017802e4a7c08a419196b6245c0c889f886d718ec31f837a81830cc4140828b06d6033c98080c11eba556a0bec0f102fa11da1b5c28105164f1c1b5437586620d341ba4489aa8e3a6a232c65521a65dfc249445d8c3611462fd85ff129d113ea298fb0889b1cc4ae44449801e1cc42ff9672878310f47b243b78a4a0ada1d9cb2b03862f221c7d3451f610a961528e9b0ebe377a1b2c1b706c90dceaa48e9e86e307ac40c4363809a07b21aac2a92e5d0d3eba687408667409427b4085810a138a18ec1f9021a592492d92a706a50c5e2e990a2862701ccb26430180420aa40fb967285ff547407492b1074a141a176c76905431adc365812081fb0e0407e40f9800603e20b4d04b1f4e10a422783e9030a05a415042e18ca65e12167c6fd2bd50a86423837684ff0cc418c837a824308a4bb9888881f303e4a86820b0a6e048413f84bd097252d458f84d9124624e4150895084ff09fc09084d909a6313c1508cd084ff048426c8b7d172609fc8e542a1970e1d4436087530d960bb2090c0f9170e1d4436087530d960b3c0908c5105da334a090c12101f20b3c17082a1170e1d4436087530d96320467f82ed868e42d477542e1aa9a3822167c0f917062e1c3a886c10ea61b2c3028b99068e0a7485242a1970e1d6433287530e6a1814b69427f89ca13645e640f9841619541508281218a09fc07c851c8543082c150828b07d20a440c2904a854309fc1058655218a14747d3818b089e05a213fc121076e09fa148c3e9062e4b7213fc20b024243143648655063a0d5a090c20b0ca60a34090859f2f0a10c4167815c82430a44090827f0c162fec1508fcd1fb62c1a13fc27f171904862c78537052252d409082e10aee43c45c387530d96181417695231fb642045b342ed97aa58dc98e42e1970e1d4c35b830105c24e1a090cb870ea61c8c09095231602580c57c42e18a6e0c0489484d92a462b92148c20b051a194c86282912f0a0b3e996934f0aee1702148c20b051a) (ReplayFast.packedGroup 6 0x10248c48005076b105c1da40058152463c89f80a520f2464437580951e0a1c0c3809337268e4f5c8598445000a0ec423d848721ca04e400c4445814a41e417c913e881344fc05290790dd602a48c78421006e3c1438186e509ed0ed6ab0918c85f302549eb86cf00f90a3e23d90ea8353029c8c180a5201a02a48c7918b0dd6025c0188f3b00be153433b86d30352170c2e285bb232906a6054918f014e460c3758f4d088a46341348263232a0be48bf407f8152463c8c9807f0a12464203fd1930352462c1479079227e0ed4054918f0dd6102480680ab2306098c8bf84510e061c0499b868b268e01fc8c68385082e43ac96c848b0ce244aa03fc0a9231e13bc03f930b22cd13be210943307164622228c6eb0152463c04b8443082e4cf48c644098152463c37584090e06108c221440980561bac9ac8564876b02a48c786eb232a09a48c180ab227e4034228918d070a105c22187030e020ed4345840888a3465413491830156403489f86eb0152463c04a8451276a1c0c37f9359076a1c5cb8485b709de0474bad812b08f6196a228c0a9231e1bac04b85ad08a24fcc8c443b58dd6025499b9359076a5154b84847b21ca0474095865a851f06a48c580a72306195c368918d014a4034054918f0dd61bf414791888dfb00c4a00428f814e460c14786fb84c645fa377c3b1088f12048c8428f80964634052900d0152463c223828f0a6309342a38530851f40341479166888f02a48c786eb0cda19dc98386d32566111c2a685c30f09195e04b933c8353464c33086eb0dde1c0c38093590d164d1c0d49183014e02ac83c913f201a00ac2b2d4ef232106a637580a9231e3d34133826904c6461c8ca917f0df641e420b807f22ce06a437e918900a25e5480685650cae44fa37ed06d1dd213440af8ee72255159604b809107120fbc01383c525121594b1846fb814a40348ca80a9231e4fbcae291888ddf1bac054918f0886105c20990792312029c373455f8dd602a48c784472f9e170c2af91948dd702a48c7919107c20f6c1ea900d2312462c05586e7a7de1b7e8c186d184d24652367c6b321651ab620b86608cf705ac789967e85f35e74a0e855927e902a605480ad20f2403433d82f90d591b26298917e8d530f7c1ec918927de462a17cc66f268e02b4806913f015241e4057918305f242cc0b58fe10d523cf217cc66f268e02b480680a920f200ac89f80af23060254359807b05f21aa6347823b0d511ace0af81630d633e7c89546ab82aa44aa354d1671ea645fa2afc55f0f0919ee056900d227e19d609891908ce34e0c8724661a52a463232ec2692305196e00c90b28caf4f5c8594627a27e4034bad812b04b642ca2fdc615068616aca084325845e16a419288490da217843b78f9a8bdf15ec2c689f70b720bc217bc77d05ed174e0ee941a882b087c20a41d381e6074a2d9c3031f4914be73d84d51c39144630785a92a610d9e1b3882e89d7000c5ea44df8e8e03a47a344598852418a1e3c2d1023a03ec108911304465b8c822915f0256432a108c3cd042257b41e382c30046045c3f942078b3e20ca0cfcbd909b22fe209fc01113d901d603a828109d501d609f8319051a01d41e685d50852067c86997be80eb0c64145828d00ea10a40cf90d308b1067e3d3872e80eb01d426f831904423fda03ac4df063201d4110902b027f1e9c09f407589be0c6414685d300ea088481a854f0412403203ac28d063201d42e984df023a057c1ac970b0de21a940cf85110a2640c428982072ca514468179207040e09cc8c7413f86320a041458433027e211a03ac4df00ea0c64140902d09d71a248ba44df823a018c33986a506b2057c0cb831900ea452c08e831909be018c337934702be13ac97385110a5e10dc423806f20dd14be18c91528a230c641398209227d13ae18c914c881316cc20444df80b60c64140828b027f06140c4813f223101d61988281051601d42178847030a447a266c0270efa57ba254c0b509a213aa20fce1d1c4e518c715438383161bca16ac0fb2d2220ea12ac61105aa58cc95c423d852e0d0c95b41a588ce186478684750742212cbaf4089811217ba0b7c5e5213502260b78da50b0605bc6d2858704aa36ac6d78dad034a369c5c3875124a21d6433285ab24aa0ce444d80891a4a4c242978277218a368a044c0891b5d089e0ee8118811332fc0d2889b02de369414c833f0706425c32381bb0ed21dbc36586dd011258f49cc8a5f044e09dc11e8b1d0b4220ca1c1c1a51b4e16c46d4416f834a369c6d7889b197e05bc1c184a91b550e0e19f82990a4a511439d976d0ed21dbc28887230d6e1b2c0fa80890a7208a4bcf80b70706107c266866109bd12a66d78cbf02de0d242c68dac86930cfca37826f24a905be65f8299034a14dc6d7889b1b4e34942fd8dad02de18a4b1695230ea606ec58e83030d960cbc1a48dab29925bdc25443498b560d2492a45fb8c4e16346d5831b0bf636a2313ccbf034a369c1978b1d0c47070c9c386bb0e1646122fdc1a51b4e36bc327889b2dae5f346c74093a0e6024a2f7c003177517960dd8118834b15ec6d681a50bca15c46d245e59b52149ca208dae834b15ec6d68da9037604646d285271b5e18145c387530eb24c9c39a86650aee36ac0d28d8e80cb1844b5082d4801b003403240898dba))) (q (ReplayFast.packedGroup 6 0x464a0cec129231e06d48c8412b8252463c8c88159019a462c077913f0a2606748c4812b0722208c8c6419d82b203348c583890257088481186de81df0f6c1f09189201a0884373402f82b24644094918f000200bc1ed83e12312403423881390b2900be8c88129231e0564066918b251a464c284802912fa03a409c80ef201a00bc76440efa31a464c6d88f3525a500be8c88129231e0f84066918b005211ec24d91930a12130c384802e819b4644094918f019a06d40ce40cd8256119c8c88129231e0f541d581590002439425184a709c21884066900d008201b489f80ef0a262efc6e38c3f06960a5c12a40cd819a44fa0cec12b08f64644094918f07aa0564014897d098604e43849407201904ae8c88129231e0f540ac8089025603a489f851304d905668c88129231e05640ce9189046e462c1ff81a904f3121c095813921c908de01483f5201a5ad433b86d3036a112433041a9833a46241e691910252463c01481a923160fd480696b5046e19ca0d4c19d23120f348c88129231e00a478182370de106760ac83cd232204a48c78029000211c41cf83fb07da40348c580ab20f2159c89f92af0a2604ac4cf40ab80525c2433b86d3033a12048c9913f1e0a105c055419d805206a20acc3cd232204a48c78029000211ec2338159231606749578f0d0b9e4034a0382378e12130c0dac513227d06760948159231611ec1e69191231e00a4000856720f206748c4839f07f640340d4d40701521c248c684c30a1249f48c9419d9e0600dc210833282b30fb4786412b8902121c8c9938f21c904a60008129231204ac8c6838102b23b7cb2d9193231600a48c8819b87a25cdc89f415982524624095918d070200a400083cd2322056407780e90ace41e401b841b073a1b8437493070cee5c2480683f3251e462cbe190e482b304a4786802909ea401c8c9412b884a04a41cb847282530fdc000845308aa10ac8ca85db0cb9045e09c874681530f6405440c99fa244aa054c6952e1100a6014913e814f03dc048c0c508e50206806807f87c24642014c02905f100ae2108680805300a4859812d232100a608e8675201a00042e780bf023a3c342c08323022d00162398f0d02b25622000c091012a00142f9913f005641e4052900d0052057c000811d0256189c85982a3008e0bba000c02b20f2029480680a7230600048c9913f0152463c28686eb00c619cc33b86a50da6067413d93b4805300ac83c80a72306029480686eb01021a8c9ac826322fe01fc94380c300be46248b380290a6101fe002802b20f2029480680a7230644fc131917f036a01fc0648095023a04ac31390b30546011c11b808301ed0206015907900fe029c8c180a50002464c89f80a9231e14340028095033606641ad811d230e0b8c313402b8002464c89f80a9231e143437583b508861c0438293470d4a04a40cd807d006a00ac8b3900d0426460c13c8080825304a4859913f012a1aca094c0a9231e00048c9913f0a1a1bac019816b025246240d4939300f906a6054918f012e105c9f9918c82531084204407f8152463c0009193227e1434052975b03321a8c9ac807e80030004ae740cd890e1aba000c0050152463c23d8001231204a40d4900d2d6a19b4339930726361a94781918b093646448728fd12256033489f85130d0a057c0aa41a9825200048c4847b0dd602a48c780a5035241e489f918b0936464487285130cf642cc1a0867d0df2130a1a0c0a9231e3ba40af8163233644aa094c129227e06a48c5849b05f3464409390e4835300048c480a520f200dc054918f084211ec78186ed268e1112094c47b00024624054918f201a04a48c580310ae904a624d812880ff403437580628003464403f81a9201a0004098913e835300142f985ff012201140d484a707121df43a141a9800a0b8c3a1400180fe11ec37580a9231e403489f85130002439424d918b280e040e38484c280031bac97f8000805f19cc0314001a27e11ec37580a9231e040c34e82d100020d441ac802e80ff01fc89f40aba4fa463203fd18700fe40340558267230501fe03f907908f61bac054918f005646442898131005e53bc336867326361a941a090030d0a4d84895815f1e6a439203fc0a9231e0294053900d230644fc1ad8679232100be289813126a653ba002c45105f241e48c88005201a44fc09880a9231e144c053918300fe3d3401791730b8617148ca8ef908ce1562017c45108f606a48c4913f000a403403f80a9231e02447a68001005a00bc8599167092a462c35790e5093a125c2cc449588a211ec002900d232201fc375849b2b064392228d191000a403489f81310dd6018c054918f05f241e48c88005201a44fc0988513014e460c03f86730d4a11449b8918688a3025c04a95d10a4219541a941a9a322001480682f920f244fc09880a9231e144c053918300fe1bac0d492870cee1b4c2af42f985f244fa1dac0a90846463a17cc005201a00ac8c8807f0dd602a48c794ef0cde4d1c2289189076a0be2228c005201a464401586eb29de19bc9a380a9231e02542108ee927ae1b3a002c095014a41e489f800502be05ac0b186b12165001605290790152463c00291890842464489f85130dd610269c98ee8800b00148c5807f012e3d341c483ef092a0f0a002c0a520f2464403f80a9231e) (q (ReplayFast.packedGroup 6 0x5c4003405f8442460a02ed191231a0014859900d005a00a402e918f07c2017c3368673260e1c2404893f301010246284918d005210b48c584810985017600290b3201a00b40148001084a017422a83cd00be19b498383f7232202068c49793008d01762809191000a42cc806802d005201743368673260e1c24205918907be5e4c261918b08f656b203bc005216600b40148425084e46348c583d909021a5402f40339db23ffa015d1670486460c03b9195000e001400083f70bb608ec46682932d2629a42d48a6e800f02448c18033201a00ac00380510052151c04093a3047608fc3644091842a001a019c21b000f001c8b380052166463c01980290442460c1219191227e144c77d4007800e40340148fe2800f024480680052166030c05990e5016a44ac0c08007231e00cc03b802900020904379805d0cda19bc983934725ce4634054842d085e462c37791928187463c2118005216600cc014874480ff0f5403f918a8057463c8c4802b01570f6c8c8402ba31e4624014800521663ba433e86872542001c01540a9879a000403f81d70bb6416a048d00d22ce00a4afd918280ff0f347648073800a3dca031c005216659fc3469347083a4f5a023d295231500debc992fb254100d698d9183000a42cc014800104d2098c8ca917f00e61d548c980351dfa43940598f0a806b08ac0008035231a01cc3aa9193000a42cc01b8f431dce41e489584d127e100de0008035231a01cc3aa9193000a42cc0af8037225602d4989403780e61d547bd939c806b0e2ca194031800a42cc0148185227e44ac0b08198805f057c1bc4019ad6a3bb42244005805e006401b918b000a439401884730a3606248ce4031806e462c2138019006200d478683c2806b00dc8c58019072500c601b83f12315001600280190121001601b918b003246248c8800507b6463c786847308d23b92002c03723160064002802f1e9a011c8958031201a010400180f71e1a11cc2f885ff1d9a146c219806b2c3100c689f801923124644002802f0a0200a400080350061011e02391932322121401b918b003246240178501005244fc28d8063201a00c4081867280c70fcc7868088808f0064002815708e500c601894ee806f00648c49191000a00bc280802907a211cc062803721ca121cb87870f263610147e886ab232500de017801908e60314786918906fe46441e880050a0200a40008f35227e44acb9b9193284e04e4806803100be00d633986a52006033200cd191000a00bc2808029008e462c00c918f1e8e41e401b918d006a018c8069709015219cc24084870d4a464c8728189227e400c3584063806a011c8c580050032463c7a39079232200bc280802907f2045c872913f090e04040448163094613cc3584035808e462c0028019231e3d1c83c9191005e140401483d9201a086c110913f22ce460c01a824304ce3bec8c381632256060c7cf40378032102c8c74019808e462c8c883d5000a00bc280800100320e2c8c68f4320f2105c01b8443201a1c0c03f9337051d00668c5806300fe40348c883d5003202ac83c407fa31646441ea827900fb0fec0444063a31646441ea8439005e1404014847b09861c3c98390eb231a49f428d4047809e4644002802f0a0200a40008389008e40341f7806d027243940d48063231e03bc26180890e1e284498d8f9f0191011e023918f00c70fac27c8427009e000498c856b08ad011e00c90790d5a00de014919107c25c2433b86d3005e140422140198002159c002d191005e00a400c9189000a463c89f850102be066435193592d6a403435386d3266e0f6c01b918b1e0611ec13c4037a52a110c209918c800b00648c4800520f244fc0ba802f02be140401480011e9a00dc806803103321a8c9ac805f079a4edc2ec933e806f001483c8047005e00047a68037084e0fcc98f8fdf08ad00de8c58019231246440029079227e011c0af802f00023d3498f8fdf0a0200a400081990d464cdcbc9919308520ff422b4019800a41e489f804702be00bc0008019025200dc26f900c806f462c280802903321a8c9ac803722ce030c1ec9190806f57dc128824d0df6460a00cd13f02be00bc280802903321a8c9ac8037003240340eb80628033463c01b918b227e00bc280802902be066435186f92322146c1ea810121ca04e40c4801908f6130a01bc00520f2011c000803700fa403201bd13f005e1404014815f03321a8c9ac806300fe463a002c02f02be140401b900d227e00148c7807f005204aa002d13f006e40340029189009e00bc8c8815f0a0200a4000812923160f64095cef12e1104a61f5842708ae13e42b59318810302048c74037a27e00dc8c7802f000a4624000919102be1404014812923160f5408090e50272173a080c199090e040434f4129809e01f61f780e900d900de002918901d21d1a002d19107323d3401b90e500fa04a48068139000904a6895802f0a0200a41ef97090ce61a94801913e80fb00dc87280bf03024b7201bc03702be00bc28080290252121c8c5913f03321a849a3812b00f904a601b815f02521bc433f940500fa462c095c41b0cc104a60af802f0a0200a43528199227d0406983931b0762001c08040cd8ace41e2017c0290252463c8c88159019a462c01780ef025606740a2897c835311ec24283c30866) (ReplayFast.packedGroup 6 0x60e45181d282ef14bc0a38fb10e42494420f84d51d0a0e3c7444175a0e61b5c39f95bc8183186c31285910616161c06086350c6505c6001832082db182c9f0416b80fa419a0b1c39b078105862f78fa082b702aca2240b78b520d0cac282970c221da43b786b70e6a07d436e92a90b2e0e1c05b835f02da3b5a0acc58d1199055e2d4953504ce49520aac5851e1a04e40d24019801e0062042c337010902661868098828b0c241aa40df8086037a0a1c04b0cb104e61d192ee825f02fc0ad412b8c6a1462094c4af011103be04f80cd0b0e040446c81290b06089c077412991b204a408c81bb2c5a32f2094c583044e04ac2b88583119a04a42eb412b844e23341988655060603bc2b8869b2d9d04a63a986b7022e33346538af704fa02042b88cc4822f17949c341018202223a081c5e52c5904062c1822701de15c45c387590cca1d4c39a88cd0d3650bc2e38505236237046e1972d164103be4668ccd165637742b8822f1fde375a066c09f1896161c6248583119a15c462185ab24aa099c04040c9860e427a05ac0b51a560b44a5a8dcf0c9e032427085070a3a36fa064d7c5016a34ac0588bc11ba20cc4661834705da5e6a062c4292d6102d66618dd1067e233405a8dcf018716bc92a40b59ba20cfc6e580030af62f046e482990c1a58ac29492eb0ed61a5c2658db2816731fc74b83431ad102ae29285ab0ed21dac3b687230e3a19947d89013079e171a054c6150b560d0cae940a7868e0c92048c467089900d623381191ee611cc06e8034810316aca9c407fa03e112a01fc03f15e101f60dd81d880f706ec2b44077adea52da039c5ab035e55fc2e3404d87463dfc02680a680c7233c47185b111ad017e3a986b70572118a02ec60d2821011e296854a808b2cdc2d88b34807f1194647403b80062e2201bd32717a900d61d09278806316a48d1402f8c0e172c2aa4013804a004c0f6402d867e4952015c3ed2bd900a62ad82bc8033006c0108f5a800f4ba48a34001800244fa002c4370b8100060148001006200ac8c780070a1a41e400c91891e86057c0cc86a3005e00c4015918f0a1a00a40039079003246240008f4302be0664351932100964c7c016800521660e241d488a927064394b3f847b0ae257b2017c02b231e462c01783d5232100be01b918d070a00d200cc02b000e41e4018918f0a1a00dc8c680290826006480680ab08861c14352802f033100b6018802b231e143401b918d000a42cc1e6802d231200ec1c084130dc500b601f918b079a00ac00390790062463c2868005216600041f79191201a0244016403f879a00ac00390790062463c01b918d005200041c2803f2312464424083b10de21a940488ee0807f00dc8c68385006200ac8c7850d0826110c3818035806a4cdc1d84035888e00c2015c05d008a439400290b3006200d4b3f93210d4600fc01481990a0200ac1e68037231a000403190792bee114c22a828508561b7a01ac47b091600d2022c045201a011c895807103024644018800100ee028a023d00d000a42cc01b918d19ca00c2022c03f006e46340188005216646442858045008e12a4895404780e20004110918304ce461c1348efd2329011623d8481006b5c348c5402ba32200fc01880290a1606647a686a1268e00ac00290b3006200fc285802d201a0fe4022936d0d3e1d1c11085d923065ac42298267084e461c01a918a805700148598031007e142c016900d0e8e050c83c804702ee01c40c0821b000a42cc79e803f22ce00ac7f087ad2305011e1fc8045000a1ebc019821b0b0e0464536402d805a53bc9ad8684807f0014859815f02d63d1c83c4031a322464c03d919500621aa48068047231e001c01f9078808f01ec8ca919100621aa48068047230e464c002800100e646243a38143031220f4a48403180f6465402391872322464c00290b30002017c806802d29de19bc339826729224d1c3529183107a01f4018818520f2144c8958249231e058409795f72311017e023918704ce017a03ec005216600a40b580071e7a1a440cb823b23060d642e8407b808e09d48c34073800a56ea02ec00508f1011e8c9804700ba40340c5800108521bcc8bf822104c6460a02ed1930316000402384290de645fc8c8805d0d5209bc8ca405d800a42cc01691930316000402384290de645fc8c894ef0cde4d1c02e907902d601ec3478241042a460a02ec00100de1162023d191232600dc8c68005216600a4000918f000e144c83c806f0eaa4654023900d005a00648b991890b8a012c8c1935d04de45fa023c221000e41e48c9800100de1d5436f403fa32200141e683db07aa4ffc8c4918b1e5e050a003c005216605ac0034037a52a020483c805d007e000498880a9232646448c5848100ba00148598047225602d4014815f006e4624039840b231e01fc03e405d8152464c200805c8153507400284748123057c7a14047810241e400080912326011c0af8155001e4c42023d1910122464c21793f32312001485980292706439405992a10d064c1c8d48046812302a48c79191080200a428480c5227e030c0cc86a30df201fc0488410818b020483c8401005e0172061c50b00520df41c583912312462c1e8906881533b3c8c98425232200a49f99295082246248c5837d033502060028081081611e2040c0052166))))) (q (q (q (ReplayFast.packedGroup 6 0x68e9ff82cb00d90626013881901ed008e011810f0c420fb423740238046000c19d85712df5008e010801b0046201a094d1c123ba0d6c8a441058c3a11b207fceef0af23c82072c1a32975033618d805e816b02d40ce40c5a26a3ec205ad68f078a59c423387f480bf163400180b52586033402f80c5016a4b0c0668b8d01fe193c7688b7f179e16445bd83af00e604a4b6240cd816a033434980b5020903362c880cd016a2f3c29b811d0c9e18cc2f881d6819b164408e80b501fe0394327857b1da24b0c2c38be1019a027a08dc11d019b03ec0c440c58006046c06680b501fe03942bd864f1da24b0c5c4869301f603140c4c3af096a084488996e12195046e05a8311020b06245e740cd816a193c768800317c902d605a81d2818b164446640b58b1a031405a80ff0c9e15ec76885910b0e57b404f8e4b075e16f44e480cd03123a3cb4a9233222a49dc27d922c819b193c7688e4b095a062474740c5873202d407292c3018a163406691d715dd03363278fa4818b0a5c07f85250732039481f82b4816b03fc07281d30732033405a845d1f6102d63278ed10236161c05a82bf1c5e1ff426b8a86816b193c76881d3020a046c2c88587019a170c05a857b2bda031407f84e9075e16f44d7411b823603fc06294630eda199406685ab0b86193c76885910b0e02d49d08de8823703fc06280cd0b56074c2e1864f0af63b442c885872bda02d41d791fb1df247e2066c591018a074c1cc80ff023603341c7812920bd03363278ed10af6074caf6810501fe4b0c06685871282185c631411b8b0e03140e9839901fe193c2bd8ed12586046a082c105018a074c1cc85c301fe193c2bd8ed1258616442c381890237046c2928fb1071e417c390870720261414be4411b81de318ca928c7c820b03fc06285ab0c9e18cc30181d30732161c0828221048e0ce432387690e463ec413f85c303125392082c5870b2203140e981050c9e3b440d7857b2bda03fc2d582770732170c22985c90e7e17543918fb10169041632781d30b0e16440d780ff018a16ac1cc86330c06091c19c86470ed21c8cbb68fb1002a027a062c591018a074c07f80e50af6193c76892c32bda07ac082811b0382391430b89c283834b0c3278ed10af603942e180c503a657b40f58105023603fc22081c1135612ec3ad41c1875e12b48fb411b81125cec6e380fb09624404b7090be820b07ac0828f990d8504163278105044207ac062829701fe039431985ed02360dac7d08b5d0b0e07ba08dc1c10c9e18cc2f88ed1095a4abc85b410583d6074c2e1864f1da215ecaf692c30a3e046c9a4824701425e9c2df82090baa04120e0c1eb0c9e3b442bd81d32bda170c96181c126925e9c18741c1844207ac2bd85c325860704123934f0e86116c45841ef9d26070c24641af8c9e3b44961851f035d07ae2e181890c9e18cc2f882af0b0e075e3fe9106818b161c3278ed1258631b40e9839901fe324429285390e521bdc2c88c4b018a321c25683e2818b03fc9618c910a4a074c1cc864f0a721c8438386330c063b44636859118960ebc2ab81ef0b861ca437b81d701fe193c76892c318da0ebc02d80c507ce12d44a541d7a58632440eb81bb038608941408af283af4b0c07f8c910a4a039415b8c2083a7193c9ef41c1848e4d3c2df40c59f4e03140d740ff81fe15ec30940ff8b1a03fc0c4c1890c9e3e9c3f682612d6103fe32786330be21ff407f82af0b22161c88340ff800603fa0c4c64f0c6617c423a8ed125863bfc0c481ae81ff15ec0c8858d1806301432786330c0603fc5ea41b580062f8a0d7c64f0a3905ae25692088253138421c8f7a81cb034c32781c080bf161c5c2405780be18b2025c00317dd00ce02b8129009613540b58537035e54740f5837101d20e640728515006606d430493270afa38620dac1d31bd906be0b5804b09aa04a40d784b71bda06d41cc81d3a64e18146f941b588f22f9c0698bcb199e51b46f941af932a262c3048629264e1d4c1cc86b708f22f9c0698693045217aa0b5c04b09aa04a402b816b056254740bf81eb06e24abc07480e5075a00cc08c81d5028505ae02584d5025205ac08c86db2a5a3dfc0dd80d3035e0ae435f875d170e18a43048df2835f06bc5e5416b8096135402b81291bd2384425b8609132218a490c87511c2649442888e16809705ac02b812900ce012c0da93270c521d4c39a81d3096e036c6f241d38e6a263406dc41901b506d671984b71361012e29b80672a3a05fc1b880e90732012c0198515264e15f473b416b80ae04a40b5951d02fe0dc4957846908d606d408c81e9028506d602b812902d6486403386290ea249443ac86651cde39c473a85a92a8a24242e3416b82d638bc25b89ae82d7019c31487530d6e046436d81bb02d63dfc06982b917ba06be25b869282d7046432f81d103c64ce43cd41298252093c30486290ea61c8c0b596ee8253093c2598a5d0b1229da07fc6551f4e10e429a851c80af131402b812901fe552c25b8e2d09aa217a07fd52d2a3a399407f8399264e53fa0d4c229236104a626c84d3095e379202bc4c50c4a015c203831501d211e40d484b9025106a63028399264e53fc08c86db034b06ec5e7962d236106460018bce8137026c3ed8190833b119cbaf419ba002459486d4199a70e46c20cbd06717a9) (q (ReplayFast.packedGroup 6 0xa444582dd106e0ab40d581b7221e168444c4029800a013c011959900120d4401492e91ef900a60388f7301e203843ed861d01e605cc0028467106e0ab40d5971880473c3401180190b2600a47b9804f0046038407892b1000a5a0403880190ab616841d081e903460464119852f13ba27844cc82812e7624d424940299ee6008c0b992b1000a5a0403880190b2614ac01481d505f9013e958800502e23dcc0b982810ab6236c1bb863b0432471a011c2851ee6167c0b9855b2619007e5358e8e8037156c00c91632f0d0066002801b2abe16440028019003e03e40118e0a803f007c011c0191f923c3200cc55b0032008c7d68591003600140b88f0d0a020f3423d80090c863aec2dc84c10e1e4c1ca90920121d60fb48fd400786a2001a011c0050012007c2c880031e1a0e64002852f033e3ec43958f730d7e034c11492a9183d007e2c88f0d0746000c00284671d22421c00f84d928e631f414b938b2599007e629938b233d006e78692b1098a006c958801f1ee64ac400d84670032156c064863b1f89007e0ec86190591006e00280190036119cbbd801f2502523200fd2b1003e041c06e80d12f5a128c1f78140803f001400c801b073e076a00dc39f07460e64233801d00361e843eb801f00464ddc004401f88ce007a011c61900c6220c46188a70246235a00fc0eb00060ab200cc0050c6e42a4786839f2a4205741a88019256251d409b952102ba1fa40d3835710e60fbcab44019800a3c34a90815d06a24d3c2338475077a1704178400588ce0264002804f00323c34028839f003e11d4207815d0afa000c0e680230122204c43e401f8032026c04c80051e1a1884233857d01e9006604c808f003201fc00f808305c2164a041c6350b65007e0028219000a026423394dd0c42026c027806f2502006407a93db003e1e6a03fc01900060d82037c0df05b9006604c8467013606c4002804f00de119c3108f0d25ea006410d816680df119c1df847308ce0014a6e80990751013e04c8f23009e439c1df8fc6809f32cc79184332562043400280990136188423387d7077203ac31a80e32cea11d4964829f261d001604c809b0c42119c002810d1e1a01bc3eb8f73009e05142a8406f800a026476c8f4f1029001604c809b0c42119c0e08005009f0074037801f13ea1802002c04f01463c341cf84671eba3dcc070802703ee119c0278f0d03a6013c786862108ce00141f684a6800b013c0518f0d08ce3d741cf800502220d4c17b821f08ce013c00280a30222026c04780991ee64aec786839f03823d7407080270c4255840c781b701a64f6c29184e107321524103943b010601fc0bb81890c261454a8b40a39ee6119c2398731035d00167b98005009e026c0e0809927b6007c9dc9557012206cc78683fb05020cb2002c1c12772013c04d86210ab6119c31b86350bea035c23a84730e625484011815d050e0d34051844b0776564425081a105ce0014102932c838315f4027410f847250ea027cf73021e013c04c8467013618dc0d8d2731f8d043e04c804f011e167c2c9404f8f76013c78680990c42119c3a784a6809f156c04c809b0c42119c0878f0d009e068c0b39594835f000c0114167835e0e2c98240c98192059a0d7c2dd26be057209cc1b7221d02662c487bb0136119c04c94f127b614b42ad85a103ba035c96b4099a70217d4863809b08ce11cc1d095210ae2057423390e701320b74972806c813305742fa8138811f026c2338f0d011e0e841d180990c6a17d4768856d2a42057409cc1a105be1c9204cc08f0b423c3404d855b08ce4f6ca78854301ae04e2047c0cd01361884233808f021a5d1c04c830d05ea18d40d88814811f3c3404d808f0c6a17d4768862108ce3cc4a9083ed0341023e185808e83132f3c8d882290d761ad438592510a723a2c74994d71d19023e04d86211e1a0e349ed8f7308ce1cc42ad8003004603840668189103206cc17b808f0f19008e01180f6819300441b2409b9e1a0aac15485fd0bf218842ad84670f76075c037802706560e241cf809b019216cc14083030c76194c123979d1dee096418b8ffa813707ac3dd82a90556075c0378027073e0e2479193ff0bf20cac1cc82a3052a1884233809b0b1a0a140d780d30942129c798915702220b942ea822526d6027cb9d81bb2ca60704a4790f3179d06be3dd82a90556075c03780270712156c23381af02f207ac262409b83d613143dd82a90556075c03780270712026c088881a8137057c0f587bb05520aac0eb806f004e0e7c22983891e464ffc2fc832b07320a8c31084670942129c79882e50412175414188cd013610dc8ea841522a6481c77a903483d71eec15482ab03ae01bc013839f07123c8c2fc832b0546188423392a70942441c278877683af1eec15582a308ce075c9538f7327d203dcb12922706120c741b041d78c42119c3dd82a9055607bc0138389094e0b6c17281d705460e7c0f583990bf207d4104821b10a9082622985d5044a027c0dd888d23a622f20fac62108ce1eec15482ab03de009c1c484a705b60b8c172811109420004141843704e215020f7c1eb05460aac3dd855b1e9e489c40c90e883d70aa42ad85a10ba5075e2ad859f0bf2188423382852d7209720e9c3ed2789070669985df178e37140ca86b8835f0aacb2c8f8725b9) (ReplayFast.packedGroup 6 0x9f47298cc119cd03762c680791c8e2d0429780031f9a2f8a03cc58700f1035e06681b50a5e01e472380f9017a1d4c8e68e3d20e62d041819625257a49fc67389a300665ab454440798a5e000c5f1816f18ca02f43a986b700f24e1c6734079837601e2040c60d0b56149438982650aa900be2d58525005e099404040478742011a068c5ff052a3f02064c27d2a6a2f5205ec0bd006618b205ecf0d07323dcc06980050c52178c2f08b87017a03245b285390e561afc0018005056a2b72064cb87017a006c00195f91f9a30ea05ecb872702006c05e84d51b3d02f63168b87097e135c26a8a812562266a052c09f00262caa021c583060a5b743fe81d90402010cb8b92d5035607b2051caf70006332c04f8ccd2a462e42037c5f900de3d0204ec09b119a3f3418180a302a20272051cb2702ae2caa04ed27f03b1026e2bb85d70ea249443a987230006026c5e48bd517864f3ca6b83991e1a02242748bbc8137026c04e8651023a070c0ec80a3164a420457b40a38b3e5e1419b82851822068c21882dd02ba0c0c363409b9f1e000c5e48b8701361d4a04ec003037615dc04d87530bad026e39186b7032e419c9c38cc681331d5c3bc40978aa6158c23a4091961e562c5a4408f8af62fb203fc4b51fca411407d83af18e5014e5f88b511f9a39c2028ca3909ba334201aca9309ba37da014cbcd09ba282200dc0291d12006c2c88dbc805301fc0148b55006a3f3473a4035803636f41d1871b0bca006c6de82b90d7e1d7431486070ade39f2014c051003636f400c97990c521d4c39a8e011d0600cc06d90cc8037014c744801b0b0e39d200dc0531d1215ec01480531d12006c63d924d1cd6000c5fa80910732547404c40299cfa006c0298e89063e000c01a808f012e38e4bc680292191026626d8a9c812f0f3423d83af23ee020e0158a3080a7014c743971300a63a1c01a862d0ea61c8c2c18e752ed63802029c01b01060b440018bf500a615c473a809107363802029c0350c5a1d6433280531aca025c5aa9245087a380204bc2270b8618941e685928107000c5fa8625003631ec041909b0bca39d2029c01b006a000c5fa862d0ea61adc02981bb023239d40e18b552c4a5432029c00300a62fd2028c2271ce9006e00d8e89000600d4033862b0ea61adc5fa80511cea04640dd8053a70e33e2028c01b1d1200d4033862b0ea61c8c700976b1cfa15dc743843d00a609a49ba401b812e006c2bd95f51c7239f41d789b7006a31ec07d80508037000c5fa80350b0e39d404c864d281a5e942bd822318f639f465b82970a76006c5aa4099936e39ac0668d65032a16347438441031a09f45aa800729c5025ea858e6a806b025c73a8035136e12fc04c4035812e39d401a80998b0e3a2201ac0971cea22ac25980351c71025e1e68537012e26dc25f84bb096a3a2473580411c71025e04c809718f50266455830901323a24926861b1cd618cc2568635097a38e204cc8ab096638e40a28814812f000c5fa808300062fd42bd8e7d0a4a025c7d8839908e611e422f80d30ecd025e73e87210e561afc0a9408f97ea020c5aa81c329761aec3859185011d020e1e685371d12082c7e68082812331ec0488e891f9a2d540028e390fce3a0a048c3cd1156492c926830d0c9604ac7358e871c721104256875a811f15ec73e408382ca2d5203fc00317e9018e001806280e3034c030406d8336049c0988fe880c7001402a405f8c9a103497640418c9a5e1a00bc64d0371004e00182450006548c5e7400d801a15dc2c1828d0ca604747b18fa5048e0cc4009813f06c608940fd823280270b7408e8fc3030e010417382e305d6089400b801308ce03aa020c18702260084007932503e1003602f811d0b1e086c2bb800d00824ffcb49859c801b00347f3806d012a025c2e0879880a3592c1089112809f06a45e74027800e001400482c880470e24a5b400788ce11d4031855b00324ac4011846702fa01440148005004e05c4004835125d2409c8f180072e7627644ee89e112920f84406400786a24ba48f190270262001a013c06308ce11cc00c804f01e600a400280272dea0e8430e8592804f00149bb802308ce11cc02780f301c2156c0be8019004e01c40db94a300ed01c6027801900e249ec7e3407180c618742dc84670ab6008c0be80e1000a4ddc013847300324ac4028802900e2127c12d97a72a423b640ea81190502078475d82a5041a48dc826809d24620f6405e407180320014038934f251221b2038c0630c3a16e4233855b004605f4070800526ee009c2398019005201fc936807080ff018c2dc84670ab6008c0be80e1000a4ddc013878308e60064014927700e33b640ea811903c23aec152820d244209c48d3406388ce156c00c92b1004605f4028804f01e6034c014800505c23eb40b8800900c60d4497491e3204e0f842ec91e080c75cec6998de31b8a312411e8bc680a301b4052817a809f4ac400c800508ce42a42f6975f095605743a187612d661294071875526a100a6958800508ce18647b980cd2ebe00a41a896b680533c349588f73000a186495d80190036448403b856d02a9008e958800508ce01c4b408f7301e203840b980230c323c3425396770712006c013880f0c7604e2011cf7301e605cc07080f100e24ac400c800508ce013c011861d0fb6))) (q (ReplayFast.packedGroup 6 0xd65f98d6304fa3302014c04d059200d404f924d0052288426e8c4e8053027c01a864d005204ac00d93e52552034c23a831f0be25de201ac03511ea13744c6404d8416000c2318067009a2a4c08c858303762a6431487530eb21adc37a82b901a63dcc7bf8479150615c400b839909662a54b208a72809b4f9c02681d903aa137401a898d10e2025a026c58300a207640dd804d017a1d4c3ae86b70dba0ae407784dd04be13b469c404d82de513a01ac003023a01f400b807f03b2013401a40b58386531a055cc710afe31da03fc2c901ce01f603f82c90156077c06c8067097e01f4a4c40ab815601fc54d8003141215c40f28a92815701fc54d84bf01562a0c54d8a95075e019c31587590e2602d454982cd04e6424a05ac5831532002c54b40ab80fe2a6c0338003097e18ac3a986b714120f3408e8f730676034c9548a2080ff027c028807f149e15ec54a80b5281a161c549801b0b1a0c2c54c80ab144102d603f8a83096a027c1e6857b05e62a541d791f7078e5b5203fc123013e04ac05a864d08ea17c43198f73079a04742bd830b037a562403f40b58256027c091864d079a000c08e857b016a04bc08a807fabea193403f801b28ce317c63984b5075e18bc8fb407f81b218cc2c682230b0e046c00d946718be31cc63b807f106a0f74039411b98e238bc08d8e6c816b1864bd280b4825701445254123824657d404f41238b1a000c5c0805117522fc42c3857b17d62fb400d80ab81564042090c5271fa9044e2c389ae81df13746fe40e78b22005a05bccf5014b160c678405180520334164801b03b206ecb16805081472d3ca918e6e8053000c014409f98265bb201ac20b006902762c18bea813738bc2bf8e348127082c53b408d87b6005a043c0870b62169c75840899d4221dc751408789c63aa201ec60f068e2cca00bc03d002e2352040c003011900f62bd803c80cb16e42fb85ed27923e240ae8f9d1f2e0c6c18f84ab0389005e84c808900ca005c01e8003159a163404388cd013e05845d185cd0101022601e858d0112024c46680e70ed21c8c35b822901a600f423c858707323ec404f409380ca2bdc0448cbd012623342d582d10a9a22f419b8017007a51dc2dc85ef20ca3e5a044c08901262332044c065007a0224571975d00ca022457b833f010203ba044c5ab0b86153400b803d0112026c19b86410b723e5c7c4830b007a17bc832409b90f24f4c01e4089807a19347df803d0c9e193431e88bd01462292040c5ab2682566c040876c80cb022404988cd00ca00f4077853b03860a5414c8c0d0c360c2c16040898006024c46685ab00ca183401e8b7b172202249618ba2811309f4b5140658112021c04f8003007a564c03240938b1a00f2044c03d01520562043c587007901960668ba2802f005c043863f0c6e00f40448f91119a000c5d18b9117922f540498b7b00ca5312049c09b0079019619f829d04ca0192044c017007a000c5c88acd17921634043801700062e8c19f803d119a09f41ae86d524a258ac2bd8bc2802f021c0448d35002e03bc31f803d0c6e005c04f953f119a021c0448d2f0c76458c5848297014e329a044c63f0c6e005c04f863b22c65824044863f0c6e005c04f803d2a7e233413e80ef0bf653142bd8dd2811318fc01e8637002e027ca9f88cd0c76458c5958ddd04fa02248358ccc811303bc00bc03d02b202240498b2b010e34d401e817520e6371c39f80168127021c04e8d23007a056404e808901262c6a051c33f05da58aa049c093013a16ac01e857b1b2d027601e8159013a1364044803d01460c2c2bd80a5016e04062d58092816f00f42998dc0814b00f42998b2081470224b04827d038633047718c0c813b0224043863b007a2c240e1857b27a634b483296ca8113022404e8d9309a6364204ec08909b213546d8409b8c3618ec9e84089811257d401e40898c7e00f431b8f91119a021c0448c391b3e366469182970b52149cac28343255a026c3b4876f038e06fc35b86dd065202da04dd5852c663dd2044c5370112059452e40898112135400d40898a6e135461e8297007a18ecbc380892e76021c693863b06860b52043c0cd007b23640018087014a027c2a280bd0ea61c8c04e819717922f540dd93cf007a02f43a98723279e0e643a892510eb2199439a8f0d0112044c466809b2e7648640ec409d91b2029404f8545017a1d4492887590cca1d4c39a86cb0d6e1c8c0438f8f038e04040f280a3000e0cdc0b280892e76026c04e88cd022634bc0888cc682274f3c2d495750a220b3a051c8d9014a027c08086050a8a3f3405e87530e461d4459393cf0a4e0e6423f80a28203027c7c781bb03b2027c2a280bd0ea61c8c6ee93cf0732149c0018f8f07661adc3a880072a5e022430488391999029646c80a50a6e05bc07740a58b0623340018bd502ae2f22043c0870202027a043c8d90a8a000c433888d014a23342bb8087210222f2052c8d9017a1d4c39193cf0732149c001888d0eb219943a885370026029400280890c1211fc45e40a5814a2c843d48b1a82230cfc090410d9d5e2fbc68e8c07076d041e8d897771c7503ee1989365272903d603e938681d73dcc1ca40e381f2539203ac07504fd037e14b883a81bb06645e740d7a48e2b8411c4079836a01e47238b410386035c6a780dd1ca2) (q (ReplayFast.packedGroup 6 0x13d471a871902d50166020805300a200d4186924d003600a4958951d09ea0e642c8857b002e019402c905f106a141471640659c62398ca2e816a80a70144020803500a6163463b4053806a014c2bd8c7280a7014c637801b0052016427392b118bd016644b838e80a700d400d926b212a16342bd843909c231dc9178c7280a300a401a8041012e014431e974480a300a401a80e9256205e49348914808300d42bd804100ca014c02881950036070cb4f8059009a33d202cc051008205d4029c06500a20654020823b003600d40298297068608f49df872d01a61b547b9925100f2511404d405380ca025c02881950082006c01a80ab18e616ac02c40518082006c01a8051012e024403d8c6f015619342b68c7300a61cf4928969128c5024602880410476006c0328035052e0d0c04e80910c9a4f9416a92a901a63dcc03c80a90135024601a8e611cc615fc0548e6680a700d4055813518e50146048804d0036010401a864d00a601442bd8041003631dc0808c72812301040e1801b009a399c13e8cc1236101ee04b8c70808301ec014800700820abc014807b066e206401a80c100820244716801b00ca0d6463781c9052e200433486c50ede1b6415d94708123006c03280912a860654273824b2aa1024602082af005201ec19b8819018200d203dc04100360abc1ac80350faa2d24048807b043a092c0608ae880f701041ac809100363dcc0698fb515f9010603d8041169600d400d809d169a01345a880e70b5614945538b2e813b15ec01a404180f60144020805f8b2200d2020c01700be00d42c68017003601041a18c77189e131c63a4041802e006c020809d18ee313c63a8c5f087a183c3d1409d806a193400d8065052e027416a8e34813b0a5c00d8065006a056c32682d50af638c2020c0410069017e00d8e6f18e237dc308834300be167c73885a906dd017e01a8029066e0d64a3b805f0931019604e8065121a070c4c68035009a26cc13e816301cd0276089803480cb08ec4c6890d006a163401489b1003600d44d985a909b226b404e8097135e1614420856d00c902764d889b30b5200d42938aa701cd025e02895cd00f7161c01a4051abea00d2026c58d006b006c0288035009a0022029d3e52975013601a804d00a6548c04e405380a6160c026807b012e08bc01a80511ab6000ca378bea812f0294029404d80a6170c02680b7009a00a404b8337006a02f43a986cb0d6e014404e9387037604640888d5a813b0134001809d00a50136001807b006a02f43a9872300a6027c051804d1799028e03d8035017a1d4c39193cf0732149c3a8860508fd027e03d8035017a1d4c391805319a20136b01804c812f2bf40288b0f006a02f43ae86dd00fb4e64134802c80f701f403d8035014613aa03ec58300a501ee03e8e6f006a014c2bb80bd0ea61c8c03d8dfb1cee5dac7bb801680f7025c0148007006a02f43a98723013e00d402980290aee37d48d88e6306925daca678bcf00f6005a04fc0bd0ea2494426c8cd12e86379204bc0511abd01f6113803480a700d4029822700fa025c0018bea812f00d400d860500a201f400480bd0eb219943a98735012e000c5f896d31799025e275807d806a014400480bd0ea61cd4391807d1cfe39c49e780db1bf901f603e8cf300fa33c401a801b2a6a014400480bd0ea61cd4131959e80fb00d400d860500a200a40298337001202f43ac86650ea61cd436586b70222356c6af96d31a71014e01a805100a6027c03e8097161e2d3c00d85a9005a2bf204bc03500a23f346ad80971cdd01f6053801b00a600d40288009017a1d4c35b809f270e33cca9a803500a2002405e87530d6e027c9c382af00a62bf413e807c814f179401a409f80a600d4028800317522f54569809784fa54d400d405380a6000c5f84053806a0abc02985e500a200d400480bd0ea61adc9c38cf480fb01445d493871959014602880972b9a01f41408051012e33c40018beb006a006c0148331218a0ce404f407d80a2025c678800317d600d400d8029066201f45a5409f85425b6203ec07d1cdd025e01a8029066203e418180970caa49fc3d283750521025e0018bcf236200d407c8051006a02f43a987230ea2006c3028e6502421f6203fd6c300c5014602880350052089c29b800300360cc42c18bf116a239fc05b807d970e1d4c365946d2ee63fca028c0350036000c02881a50231014601a801b0052000c198865529422f540818cf2809b163c00b4035803600a401a80071c6e183c0018bf319ee0a640268e731d02149c02886b50452034c9c5847900cf117c1cc8aa880a30134739803500523a0429380071c6e183c0018bf319ee0a6441c845f271608a435d870b0bcd00d60018bf319ee0a646ff84d91c160134739802902be2d4c0e18067002e006c17f95f305661ad492886c126ae014401a8c7880a318441a3979b007a4de405c82d6806b019c00d8e0b002e00a417f800317e601347398b53038633dc45380510732163c78684731d0a17dc02a803480a3000c5f9804d00a239ca033cdff009a39cc1cd800317e601465a981c323a633da026ce81009a160c742404d809a15c429780291bfe001c2c4801b1c6e005c005957f2d0d01360148b530b063a1467b801b1d02000c5f98299064a029c19c833f18f2358c18190d31c15) (ReplayFast.packedGroup 6 0x2f43a98723002a17fc14a82a3005e12445ea402f817a1d4c35b938c802b011401780bd006e000c28087530e6a1c8c006833702be18940138033002a4f3c2d48ff901fa57aa01bc75124a21d4c39a800d0c4a009c01780332e5200dc6a04045808a003419b80030029011605e87530e46419c0dd8f5717b602f43a98723279e0e6466f80bd0ea61adc45640318ac21802017c031001a082c003802f0aee00f46a38d371a7e2e1c3a892511a82006c2748644807b0194170402f801a082c00380310a6e21fc6a18e2901f20194030802f06720a0403f4031807a00c466f403d806200f471485772102387a01ec03100062f6a018c359170e1d4492887530e4618940068027006200dc29393cf20ce0e640dd81d9030646c4302847f179d00de6f68e072e863362018cb870eba1b74018807d19b100c65c3875124a21d4c36586b70e4600349e79067073206ec0ec818300623f7c2bb801b0bee11dca3280d319ae08a45e9403199b600b45f7402f9bde3d2c7044015817a1d4c36586b719b22f546a081111c49004e66b938717a5003600a80f9005e00340098003060602f43a986b72d3a2f5407a8b008027000c006801501f202f43a9907317a9003600a80f9017a1d4c391906703764ee40178303001a00c400981d92b6e243a018c02f002a0a3407c8303017a1d4c39190670376232c0ec402f802a00bc07c80bd0ea61c8c3a8800300622fbc5b98605006e149c9e7839908fe2c0a01bc02f16da00c6018801501f200bc05e87530d6e1c8c022822901a600dc3e38b6e806f00c400a80f9017a1d4c01783030d9614dc01e8037009900f605e87530e6a00f2022c01501f200bc05e87530e6a2c1c580803dab3e098ca9a403783f2000413582711dd500c600a8003005e2b745648bd501f202f43a987350462567a017c01501f202f43a99073005e00c4001830317aa16a42d38c0503f209cc0004031802a03e405e875320e6012a017c01501f202f43a990730096005400180f9017a1d6433285c90ea641cc39a85e917a900b6bcf94290992006a00ac031002a00b4017801280633f34016c02d006a2c2a016c015005a00bc00a8545017a1d7436e8031160e2dcc13d833c8063181401883450cc500c600a802d0416151405e87530d6e1b2c3a89251006209ec5814031822250a431e9690805b000cacb91b106922f3a00ac577002a00b400d4015802a41cc018402d89aa00dc59d8af9008a00b200ac5370ea602f42c78014806f00c47e68af50aee42045894031800615dcafc80570062163c3028017073600da018cb9317a60cfc2db9254805f082c00195f9006202f45f787590cca00bc01e801700ce015c05e875d0dba0cfcaa78035159d019e5648b8f11922e4a01ec057007a00d45c94057806a2e9201ec0bd0eba1b7419f954f0afa2b5a018c07310ae2fbc34980790c0a00c45638b7705362de2018c60517de00c45648253171d00c65c387510d820a74033803d159600c402b407997422edc56e8b8d04fa5a242d28f368063006c26a8537002a4aec78695bf073214540184073a56254740a1817e80cf0d0c00d816d0d9a1dac968970080cb019431a82231f490196032863706620a0412c93a512ba30a2032c21b05ba019434c828104ce30a2032c0fb06d207fc126936f1851018632a8281218a001c28e818b06d9017e9788f5e80b300d469b405785b208ec7e68ba7066a03cc03040538aba46c2028c5b9001205c42d1404d96ce2db45af802f16dd012602880150a8e012402881bb000611e478680d30066015a024c015044e00247b68017002a000c004804d00922f5434984bf0c5a1d643328053054e5914174405380065764a2882770a062f3a024c01502de005c02880090376014c06980490a1d014e15c92cb0d7e12fc3ae8b871295012619880490caa5a4c98f8f1129490136026800300a206ec5f795fd0c521d4c35b9387183a01340018bef02de0052028c119002901362c18014806b135400d4031966a3f345e94015802a002200fc4e90035005600a803501f2005c00f84bf01d604cc4a0401f81f2006c61d8035002a03e4960801f20ea034c00d87510e1a3dcc26a8de9091e264200fc0f91961005600a8f6d0099005602880e300a203e4a70805101f2181400a95b7292e006c31587510e1a00a463e89b9091e001c71d401580a203e400f801700a20a0407c801500a6525c0188e110062136474640538632091c19c80c280a3013441f804d006a03e400b80511d62385c07c8c910c1618a43a9832f087a053c13b90c506720a8468640519d5a3f7ca10941900364d3c99e8e170806088c64e404d806a03e40ec81bb21364fea01ac0b101f2503a014c4d3003700d42c3805100be005c0148035003610e49358d59088216346b0401b80a200a400d804d1ac1006e02880291ab6006c04e8d5c8037006c028805f002e00a4039905f224e3522028c0cd006901061d083a70ef900a60018029006a01042c38bea8083000c0148035011e00a401a858d17e2006c020815b01cd0106014833f172d00a601a80510036014c1a18611052e010401480592e8a1934957845f00ca4e142938e6480cb00a495880350af610fa02cc0510036014c3088297008200a429292af00ce5472029c0350b1a00d42c880350082014c9268059061a00a400b92b11cce)))) (q (q (ReplayFast.packedGroup 6 0x8e00680671e1a0e9c03e82c700be001405f968104b603dc04a802280fb001409d8f3304b6025400180231e31019e78683a7000a1e8405f83a10f3a019c12d8079a5620062033c5f30bf2119c04a80a1030e060408580d90047001c78e4019801a01c200ac58f0032003400284671ee6034c0119381001215f403d800f0006047c04780a30029008e2be93810006119c9a1800d001201ec7b980d3003200140438079010a113c05a807c801b3dcc2c38619000a1644006819d00463c3202bc0b12055003600285870c32204478680ed0b2218d400196f8800b00342c3800500ae03c40384057800a00341d38f82800b119c23a800501c201c2002c005001a017c00180f700ca3c347c083a100ce015c33340678c6a18e4aea939a80af019c02b405fa56201c2006c0031ee6017c786808b0122025c2c8830b0af616e4006920b08a6008c90380c923f5025e2c5864b2f0d024604885250a4e3dcc02f8f0d0732034c002857b17aa475c5b340919ee63c341cc80d3011614e439586bf009d022e792805e810300c48eb8bce80bf00147b9800901a63c341cc801b09aa01348eb804a806700cc1a180408087147413084fe806f1354021402fa9b60242010c45300de036c8fe400f801e412a00ac02f0025003e066800300be1384040830300e2003c86283390e8602940a48015002600cc7808036802b01d42ae86b5004253ac00a408180be0334465807080eb025c15a405f819a412c10f828d051601c405290d30292061402f835680c313a426a8048805f02d4017400f819a01c4825800f01a60cc40bc8149030a022c02fc65500ea01843d383031196211c21784f10102085c0fe932300bd022e32a807501a60cc40bc80612d265a0406680890d120e92007c0d3066205e432a800f051a0dec862818526a9003e069833102f20184b4994590116415c00780e30bba4c040ae40e3a8b2034cb4980610d12415c19892e30bb1036e90284d1226103663db8fba81af0d0c1b340d5abe2524c22d406d80da066c891812520a1005e1f2801681a30f3c00b40c987aa005a061c3d3002d03061eb8016817b0f6400b40bb87ba005a05cc3df002d02de1e8801681630f8400b40ab896a005a054c3af002d029e2568016814b01841f440a3a686113a04fc01d0096188c026409d81ca00b204dc39b002d025e14c82970029014e0298bce8127012c0e1804c80c710ec00b403d839e00f419782890ca6167c0318fad2cf61d0c06b4063807a018a048c57100f500260048146811f00240864089801257ca043c009033d00fe004803e810b0024244407f8012544a03ec0090b6901ee004852e80f300241b940738012301a038c009059101be00482a480d7002475d406780125a5a032c0091c15018e00494ec80af002444140558012316a026c0091671012e0048bd8809300246f8404580123512021c0091c4d01060048bb4806f00245cf403380122e2a018c00916b500be0048b74805b00246424025801238aa010c0091a4100760048cdc802b002460f40138012302a008c00915b5002e71180098016002401280488013002405e87530d6e002c0018463022e072a006c0870111002e00585830011002e00d800d001621d400a8049044e1354008883110fe00743e9400b80360024010811903c607441d681bb044e005402480bd0ea61adc00184d50a7a002c016861f005e045c0098cd928ca337a017c01100062fbc5d28acf01922f6a016c02d0c01002e08c81bb044e005402480bd0ea61adc0088003008203447868bef17aa002c5d2402d83760124008821900dd008608c8227000606b406a400b809202f43ac86650e26005c2b88021001602ea010c0bd0ea61adc0018012802b1624004c01b0022002405e875124a21d4c365800d0006135469e8cd517a200b470b4011802a0084008802f066202f43a986b7000601c4027402f803600441ac966280231954290802f002e008418187fd017a1d4c35b8015000607640dd8f530062004425f91b7040609ac000403180420c0c3fe81d9005e195400a82610062084c0c98043058900c6b6e8108805f008418187fd004b1624049402180924ddc01085890caa0054049833102d100860248589001a573200ac00d00420124113801918d6009401780612b9618ac3a892510d8229940188015006653849be9504806700344bf4031801a40240838c7c805f00341138a76804b00840248227001a589418c806b2b465392010c02f03760764140802f03760094b688227004251e4b52402f804a589405e87530d6e000c06e4025844e0014001800d006600940dd802f103e1fc4b1688c6805f0c0c00280031f0a0152012c303065e0a04001831300aa18dc2f68259060208e200ec0bd0eb21d7433286dd2b0209d4aa74015801a47aa008c5eb270e1a4a006c035001a14dc00a80f9017a1d4c39186b7005e0bec0328011003a00840dd853f20ce49c40cb839910f6187c068803080430a04032831300c6043c28b401d802200bc00a80f9017a1d4c391800d08d211ac140801d062602141d6401d8376076c833887a8023005407c802f001a14dc01b85f1004a008400e801100ca018c18184cd27065a9201bc01d002a0034017806501f214dc0318b1f0cd500be0ec81bb1f1e000c0ec81bb002a03e405e87530e46065a00ac20b0a8a) (q (ReplayFast.packedGroup 6 0x1d0c015802d269e115a000c001001a00ac016806f08a50006015802d003e02b40068825005600b400f80ad00260b0c00b81292c7e00540038021001a000c013845b0066083c016842b0586000400d4033890e029c24080a92a022f3cbe4807f01bd000671880010a9e50545058032806f5e9c065401f805600b4006801f0a3e020c01397a6803f005c003964b003d009e033851c803f58fc015802d00260b0c09480bd002a008411980c7003e121c87a8fd2803f38c482f89a0802f00ac016800d015e114c22b806704c1001e015802d001a005cbd3801f000e004c0028027019600dc64a8c69007a320a01bc02b005a0034bd3968b0076004c01b83432a02397401ec0a7015247da01dc00d23c6451c1b391e50a16390201bce3101ae3af200bc007002600340018067007e17c400b8ebd1806325414b847527ca4b1200bc067007e17c4015802d002601bc16180070042003423984750a3a09841cc80d3002e323401d8c6923ae02a457791f70156251c957851f1e8e01a410d822104ae0e0c094401780ce00fc2f8847501a601bc003800d0006005c0548be52bc2397200bc067007e17c4239802b005a004c03782c3229247dc00b811d02621d1c815401780ce00fc2f8800d0006005c34992af2901005e033803f0be211d406984730732147403780070056003495486bb27ca1bd44ef801700b6147a003c02b005a004c0068003008a0104024803700ce01bc01f82c300b217c405491f70156013428e847308ea147c1cc80d300b64aa40038016806f003401b8013008a00ac01697a7007a001401380592d1602a43c0402b800a008c01584390042004c006800300ae01c4af6805f019202c48158221238200bc0948269269e16fc8fd402f805e016202fc01300ae57b4015800d23ee02241079653000216ec9a7859a80af00ac21c801300ae47bc8a780d123ee0f249338435269e482428d966b0a1a540202bc02b0872004c04680c923d20f24933934f0a36022a015c013004601f4002802b00ae023406491e90792028402f808a80af00ac009802323de0344043402b8026008c0028057041e0004110800d0056023c06485b92ca5023e13291c080af023c044802b00ae47da047c08f011a02c4814408fa3de02ec818408b819247a421a843323e2420c2849500811303240609030810f009c8fb408580fa114a041c0312691007e00f80d48103007c0e2400981fe002203fc01f016501f6299800880f7007c1164079803e1dca03ac3cb001101ce00f893480e349ac004406fa81a0022036c573001101ae318800880cf193400440658c5e0022031c58b0011018600f8d6880b3007c02c405f803e0d4a02ac01f06a1014600f896a809b007c4b8404b803e25d2024c01f1765011e00f896c808b007c6be4043803e30ba020c01f186500fe3198008807b007c6b64037803e362a01ac01f1b0100ce72684e51c7500c618f8008805f007c0538bcf1ada359ca808c2b1ad25b1430885ab052e149423e8234805b00242c880090af6009c8fa8009240602f4817858d041e000413985b9240d009e0028082804b0c2c00440238b220022010c5870011007e0668008803b00044139415090a5f4a00cc019003a40e405c9216803b02dc061903c8033484c81b80bd241d005609480b72c7d004e2bd8008801f029c8fb400b801600362c6800880170024326926b2e0a010a004c003001a004c03f800500320a64004800b003d00260048583006e006a005c0150c1e0cfc00580091f361da43658327003613a4267802e8013005400680130036006419f801d001e0a6400480050016149c26a80490c1e11849c2401f806a012200ec00500c2006a00cc0350039005601a8024802700d402240118c1e007c324400f800601fa006c00f00c9001e37b86bc800b0034023800500420054786800303cd0016001800d002a00440038005001e01ba002c00d00be00340138f73000a00340b88f0d0042001c008843900120054233811f06a2164c8bb91e30c3a01cc058975f204e08849f791be800f003402f8007001e00340018021000e00f40088009002a0014009800d007a0084004800500aa013402582972762002a009c063002600b2003c005001a05c40108003002210e40048015023e0d448bb8051000e00fca5680930027026c0318bcf01ca00c2008c003001a019400c800d004200240028f0d001e009cafb802300260104019801100e24ac40b883512b3a42148bb85db00e5008e00680211e1a0e647b980d3002a3f1c004800500e24ac40828075018a01ea00cc003001a01e404480050032019c7b9851b01c23e9c78b802280cf019c006802100120014233806b01a611dc1cc806d09b22f3c04e803080d70084006806700120014035808109b201b602a804b01ca0132035c021001a00643f580670012005400284670732026c23c8093013e03840788f4522f201ec80b820d0c3a0ab48b481b704d645ba033c00d008d01460108015297d011e003807080433dcc78685470041008e0b8804680430034038800d002a160c011806f08a64ac40448021008e088c2b8806b0b7201b2023d0ff2406049c8a64023801e00349588583000a15c40284021804618fc023806700f218f405f8015001a0014b40825b1e2e028480f801b0822160c01040678046001400691810031) (ReplayFast.packedGroup 4 0x1400c80552e1a0054b25800d09fa0d9a00cc019001700141fb800a80370fdc001802500aa00ac1309587004201da00cc055004e002423c8023002f000400c4009800a5c344378008802301c40c8807123620154157962f0062006c01980350296053400b84e90022488c8ac921f0ed21adc06e804f007204b497e9738806b44dc89c888909d2120c24286cd2546321a019c071000a0524934805306ce034c9fe847908ea033c1f680a1078500c600284f4805f0a5c3b4876b0ede1adc36286dd056a200c7ba4001827a0002016d6e3000100ae0358000804b0194000401f843e000200ec20d0001005e2698e0c802b00c4000400f804a0002003c1f304d21dea000c023005600b40068085000a0004015802d0026003402c80172f4e5a2c0038061006a029c4294007805600b400680172f4e000402c80130586001c01080030152003c2d5801d002a02b422d842b005e48d200ec00d005600b400b8036801f005c015802d0002016400982c3001e540200bc02b005a0034b828075003a0054107802b005a02b40008013001a010c00b8457269e10a4169401d802a083c015802d015a000402c80130586003422b842b0852007200bc4e1004d00560008059000e00ac0108013269208cc0238051009602a429285ab069e171a000c00d0002))) (q (ReplayFast.packedGroup 2 0x1c005c01b002d001e00584788007000c02c91b118c23914be385b7000e0172006c071001a0066002801100062f3c8d880131c82391463080591c6258ac00a802f133d004602a8005002200640108025005a1fba012c00507e2018c9b483668043004402a8005004a008423984790bee17fc84680168043) (q (ReplayFast.packedGroup 1 0x403c80150026007c00e8073010202ac04c82652341000e0118055001a000c00c8027000e0024005400380da003400280230022015471882c30006) (ReplayFast.packedGroup 0 0x78029000a000c03d8071004e00240118007005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37572 : (runProg 6 (evenMask 217) (s37572,get4 s37572 0) p37572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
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
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h64 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s37572 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4340 u109 109),(R Z6792 u80 80),(R u1 Z5 1)⟩,⟨(R u84 Z999 84),Z4939,(R Z7758 u28 28),(R u84 Z999 84)⟩,⟨Z1871,(R Z5407 u127 127),Z1871,Z1871⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R (R Z5731 u102 102) u109 109) u127 127),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),(R Z4546 u102 102),(R Z6978 u108 108),(R (R Z271 u5 5) u8 8)⟩,⟨(R u84 Z1219 84),(R (R Z5011 u102 102) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2194,(R Z5490 u117 117),Z2194,Z2194⟩,⟨Z3380,(R (R Z5833 u109 109) u117 117),Z3380,Z3380⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z4750 u127 127),(R (R Z7253 u28 28) u108 108),(R (R Z515 u3 3) u15 15)⟩,⟨Z1424,(R (R Z5231 u93 93) u117 117),Z1424,Z1424⟩,⟨Z2454,(R Z5569 u93 93),Z2454,Z2454⟩,⟨Z3690,(R Z6176 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z742 71),Z4844,Z7572,(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5319 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2704 116),(R Z5646 u127 127),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z4004,(R Z6548 u28 28),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4402 u93 93),Z6833,(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4958 u109 109),Z7790,(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1937,(R (R Z5430 u93 93) u127 127),Z1937,Z1937⟩,⟨(R u121 Z3060 121),(R (R Z5747 u102 102) u117 117),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4638 u109 109),Z7060,(R u71 Z331 71)⟩,⟨(R u57 Z1251 57),Z5037,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2236 u108 108),Z5506,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3470,(R Z5853 u117 117),Z3470,Z3470⟩⟩,⟨⟨Z548,Z4787,(R Z7287 u108 108),Z548⟩,⟨Z1443,Z5251,Z1443,Z1443⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R Z5586 u93 93) u127 127),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3775,Z6268,Z3775,Z3775⟩⟩,⟨⟨(R u1 Z814 1),Z4870,(R Z7614 u108 108),(R u1 Z814 1)⟩,⟨(R u106 Z1746 106),(R (R Z5339 u93 93) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 Z2816 126),(R Z5672 u109 109),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4060,Z6664,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4458,Z6855,(R u65 Z63 65)⟩,⟨Z1082,(R (R Z4975 u93 93) u117 117),Z1082,Z1082⟩,⟨Z2047,Z5448,Z2047,Z2047⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z5799,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4686,(R Z7134 u28 28),(R u65 Z418 65)⟩,⟨Z1326,Z5054,Z1326,Z1326⟩,⟨(R Z2263 u42 42),(R Z5525 u93 93),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3572,(R Z5869 u117 117),Z3572,Z3572⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4807,(R (R Z7419 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u23 Z1558 23),Z5280,(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R u116 Z2589 116),(R (R Z5604 u102 102) u117 117),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3828,(R Z6364 u28 28),Z3828,Z3828⟩⟩,⟨⟨Z881,Z4887,(R Z7690 u28 28),Z881⟩,⟨Z1808,Z5357,Z1808,Z1808⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z5688,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4104,Z6737,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4498 u117 117),Z6906,(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1128,(R Z4994 u109 109),Z1128,Z1128⟩,⟨(R u57 Z2095 57),Z5474,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3327,(R Z5817 u109 109),Z3327,Z3327⟩⟩,⟨⟨(R u106 Z473 106),(R Z4730 u127 127),(R Z7205 u28 28),(R u106 Z473 106)⟩,⟨Z1374,Z5209,Z1374,Z1374⟩,⟨Z2401,(R (R Z5551 u93 93) u109 109),Z2401,Z2401⟩,⟨Z3632,Z6012,Z3632,Z3632⟩⟩,⟨⟨Z653,(R (R Z4825 u93 93) u127 127),(R (R Z7479 u80 80) u108 108),Z653⟩,⟨(R (R Z1630 u30 30) u64 64),Z5300,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2646 116),(R Z5629 u109 109),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3868,Z6460,Z3868,Z3868⟩⟩,⟨⟨(R u84 Z905 84),(R Z4903 u127 127),(R Z7736 u28 28),(R u84 Z905 84)⟩,⟨Z1836,Z5384,Z1836,Z1836⟩,⟨(R u57 Z2939 57),(R Z5706 u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4266,Z6757,Z4266,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4350,Z6806,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4944 u109 109),(R (R Z7763 u28 28) u108 108),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5416 u127 127),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u57 Z3021 57),(R Z5735 u102 102),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4594,(R Z6994 u28 28),(R Z295 u102 102)⟩,⟨Z1223,Z5024,Z1223,Z1223⟩,⟨Z2204,Z5494,Z2204,Z2204⟩,⟨Z3417,(R (R Z5837 u109 109) u127 127),Z3417,Z3417⟩⟩,⟨⟨Z525,Z4772,(R Z7261 u108 108),Z525⟩,⟨(R u84 Z1428 84),Z5235,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2459,(R Z5574 u93 93),Z2459,Z2459⟩,⟨Z3697,(R Z6196 u28 28),Z3697,Z3697⟩⟩,⟨⟨(R u71 Z749 71),(R Z4848 u127 127),(R Z7589 u28 28),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z5324,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z5650,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z4016,(R Z6568 u28 28),Z4016,Z4016⟩⟩⟩,⟨⟨⟨Z35,(R Z4416 u93 93),(R Z6840 u28 28),Z35⟩,⟨(R u23 Z1025 23),(R Z4962 u117 117),(R Z7799 u108 108),(R u23 Z1025 23)⟩,⟨(R u71 Z2012 71),(R Z5435 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5751 u102 102) u127 127),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4646 u109 109) u127 127),(R Z7073 u80 80),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),(R Z5041 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2240 u108 108),(R (R Z5510 u93 93) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3493,(R Z5857 u117 117),Z3493,Z3493⟩⟩,⟨⟨Z555,Z4792,(R Z7300 u80 80),Z555⟩,⟨(R (R Z1471 u30 30) u61 61),Z5256,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z5591,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3782,Z6292,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z843 65),Z4874,(R Z7627 u108 108),(R u65 Z843 65)⟩,⟨(R Z1761 u102 102),(R Z5344 u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2827,(R Z5676 u117 117),Z2827,Z2827⟩,⟨Z4070,Z6708,Z4070,Z4070⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4468 u127 127),Z6868,(R u65 Z67 65)⟩,⟨Z1105,Z4979,Z1105,Z1105⟩,⟨Z2061,Z5452,Z2061,Z2061⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z5803 u117 117),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4694 u117 117),Z7153,(R u65 Z427 65)⟩,⟨(R Z1337 u122 122),(R Z5194 u93 93),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u46 Z2299 46),(R Z5529 u93 93),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3589,Z5956,Z3589,Z3589⟩⟩,⟨⟨Z599,Z4811,(R (R Z7446 u28 28) u80 80),Z599⟩,⟨(R u23 Z1568 23),(R Z5285 u109 109),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2605,(R Z5617 u109 109),Z2605,Z2605⟩,⟨Z3833,Z6404,Z3833,Z3833⟩⟩,⟨⟨(R Z885 u20 20),Z4891,Z7704,(R Z885 u20 20)⟩,⟨Z1816,(R Z5362 u127 127),Z1816,Z1816⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5693,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z4116,Z6742,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4508,Z6924,(R u84 Z184 84)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R Z4998 u117 117),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5478,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3339,(R Z5821 u109 109),Z3339,Z3339⟩⟩,⟨⟨(R u106 Z479 106),Z4736,(R Z7223 u108 108),(R u106 Z479 106)⟩,⟨Z1385,(R Z5214 u109 109),Z1385,Z1385⟩,⟨Z2413,(R (R Z5555 u93 93) u117 117),Z2413,Z2413⟩,⟨Z3641,Z6052,Z3641,Z3641⟩⟩,⟨⟨(R u46 Z661 46),Z4831,Z7496,(R u46 Z661 46)⟩,⟨Z1637,Z5305,Z1637,Z1637⟩,⟨Z2665,Z5633,Z2665,Z2665⟩,⟨Z3882,Z6484,Z3882,Z3882⟩⟩,⟨⟨Z909,(R Z4926 u102 102),(R Z7741 u28 28),Z909⟩,⟨(R Z1843 u52 52),(R Z5390 u109 109),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u57 Z2947 57),(R Z5719 u102 102),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4280,Z6763,Z4280,Z4280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4368 u127 127),Z6811,(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),Z4949,Z7771,(R u84 Z1007 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5422 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3031 57),(R (R Z5739 u102 102) u117 117),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4614,(R Z7005 u108 108),(R u71 Z318 71)⟩,⟨Z1228,(R Z5029 u109 109),Z1228,Z1228⟩,⟨Z2213,(R Z5498 u127 127),Z2213,Z2213⟩,⟨Z3427,Z5841,Z3427,Z3427⟩⟩,⟨⟨Z538,Z4778,Z7273,Z538⟩,⟨Z1432,Z5241,Z1432,Z1432⟩,⟨(R u46 Z2469 46),(R Z5578 u93 93),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3727,Z6232,Z3727,Z3727⟩⟩,⟨⟨Z771,(R Z4853 u102 102),(R (R Z7593 u28 28) u108 108),Z771⟩,⟨(R u65 Z1698 65),(R Z5328 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z5655 u102 102) u109 109),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z4026,Z6584,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4428 u102 102),(R (R Z6844 u28 28) u108 108),(R u1 Z39 1)⟩,⟨(R u23 Z1038 23),(R Z4966 u93 93),Z7826,(R u23 Z1038 23)⟩,⟨(R u71 Z2019 71),(R Z5439 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z3115 116),(R Z5791 u109 109),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z387,(R Z4660 u117 117),Z7096,Z387⟩,⟨Z1296,Z5045,Z1296,Z1296⟩,⟨Z2249,(R Z5515 u93 93),Z2249,Z2249⟩,⟨Z3528,(R Z5861 u127 127),Z3528,Z3528⟩⟩,⟨⟨Z564,(R Z4798 u127 127),(R Z7357 u28 28),Z564⟩,⟨(R u126 Z1542 126),(R Z5261 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2547 121),Z5595,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3787,(R Z6316 u80 80),Z3787,Z3787⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4879 u109 109) u117 117),(R Z7639 u108 108),(R u65 Z851 65)⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5348 u117 117),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2836,(R Z5680 u109 109),Z2836,Z2836⟩,⟨(R Z4080 u102 102),(R Z6716 u80 80),(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4480,(R Z6880 u108 108),(R u65 Z71 65)⟩,⟨Z1114,Z4984,Z1114,Z1114⟩,⟨Z2076,(R Z5457 u102 102),Z2076,Z2076⟩,⟨(R u126 Z3304 126),Z5808,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z436,(R Z4706 u127 127),(R Z7191 u80 80),Z436⟩,⟨Z1341,Z5199,Z1341,Z1341⟩,⟨Z2310,(R (R (R Z5534 u93 93) u102 102) u109 109),Z2310,Z2310⟩,⟨Z3596,(R Z5972 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z4815 u93 93) u102 102),(R (R Z7450 u28 28) u80 80),(R (R Z621 u5 5) u15 15)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5289 u109 109),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2633,(R Z5621 u117 117),Z2633,Z2633⟩,⟨Z3858,Z6424,Z3858,Z3858⟩⟩,⟨⟨(R u84 Z894 84),Z4895,(R Z7714 u108 108),(R u84 Z894 84)⟩,⟨Z1820,(R Z5367 u102 102),Z1820,Z1820⟩,⟨Z2914,(R Z5697 u127 127),Z2914,Z2914⟩,⟨Z4208,Z6748,Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4524 u102 102) u109 109),(R Z6937 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R Z5003 u102 102),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u106 Z2171 106),(R Z5482 u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3353,(R Z5825 u109 109),Z3353,Z3353⟩⟩,⟨⟨(R u106 Z484 106),(R Z4740 u102 102),Z7232,(R u106 Z484 106)⟩,⟨Z1389,Z5220,Z1389,Z1389⟩,⟨Z2432,(R (R Z5560 u93 93) u109 109),Z2432,Z2432⟩,⟨Z3647,Z6068,Z3647,Z3647⟩⟩,⟨⟨(R u46 Z670 46),Z4835,(R Z7508 u108 108),(R u46 Z670 46)⟩,⟨(R Z1653 u80 80),Z5310,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5637 u127 127),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3974,Z6508,Z3974,Z3974⟩⟩,⟨⟨(R u23 Z928 23),Z4931,(R Z7745 u28 28),(R u23 Z928 23)⟩,⟨(R u116 Z1850 116),(R Z5394 u109 109),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2956 121),(R Z5723 u102 102),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4292,Z6768,Z4292,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4392 u93 93) u109 109),Z6818,(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4953,Z7779,(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u46 Z1929 46),(R Z5426 u93 93),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z3047 121),(R (R Z5743 u102 102) u117 117),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4624 u109 109),Z7046,(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),(R Z5033 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2232,(R Z5502 u127 127),Z2232,Z2232⟩,⟨Z3441,(R Z5847 u117 117),Z3441,Z3441⟩⟩,⟨⟨Z544,(R Z4783 u127 127),Z7282,Z544⟩,⟨(R u84 Z1437 84),(R Z5246 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5582 u93 93) u117 117),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3752,Z6248,Z3752,Z3752⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R Z4857 u102 102),Z7604,(R (R Z780 u8 8) u15 15)⟩,⟨Z1712,(R Z5333 u93 93),Z1712,Z1712⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5659 u102 102) u117 117),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4038,Z6632,Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4442,Z6849,(R u1 Z43 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z4971 u93 93) u109 109),(R Z7843 u108 108),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2030,(R Z5443 u102 102),Z2030,Z2030⟩,⟨(R u126 Z3199 126),(R (R Z5795 u109 109) u127 127),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4670 u127 127),Z7107,(R u1 Z398 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5050 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2259,(R Z5519 u93 93),Z2259,Z2259⟩,⟨Z3566,(R (R Z5865 u117 117) u127 127),Z3566,Z3566⟩⟩,⟨⟨Z574,(R Z4802 u102 102),Z7367,Z574⟩,⟨Z1553,(R Z5266 u102 102),Z1553,Z1553⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5600 u102 102) u109 109),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3806,(R Z6348 u80 80),Z3806,Z3806⟩⟩,⟨⟨Z859,Z4883,Z7654,Z859⟩,⟨Z1793,(R Z5352 u102 102),Z1793,Z1793⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z5684 u109 109),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R Z4092 u109 109),Z6731,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4488,Z6892,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1124,Z4988,Z1124,Z1124⟩,⟨(R Z2080 u102 102),(R Z5461 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3317,(R (R Z5813 u117 117) u127 127),Z3317,Z3317⟩⟩,⟨⟨Z452,(R (R Z4718 u117 117) u127 127),(R Z7199 u80 80),Z452⟩,⟨(R Z1365 u28 28),Z5205,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3616,Z5988,Z3616,Z3616⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4820 u93 93),(R Z7458 u80 80),(R (R Z649 u93 93) u109 109)⟩,⟨Z1606,Z5295,Z1606,Z1606⟩,⟨(R u116 Z2640 116),(R Z5625 u109 109),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3862,Z6440,Z3862,Z3862⟩⟩,⟨⟨(R u84 Z901 84),(R Z4899 u117 117),(R Z7729 u108 108),(R u84 Z901 84)⟩,⟨Z1827,(R Z5371 u102 102),Z1827,Z1827⟩,⟨(R u116 Z2921 116),(R Z5702 u117 117),(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨Z4244,Z6752,Z4244,Z4244⟩⟩⟩,⟨⟨⟨Z267,(R Z4532 u102 102),(R Z6961 u28 28),Z267⟩,⟨(R u23 Z1184 23),(R Z5007 u102 102),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z5486 u109 109),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3372,(R Z5829 u109 109),Z3372,Z3372⟩⟩,⟨⟨Z493,Z4745,(R Z7244 u108 108),Z493⟩,⟨Z1393,(R (R Z5224 u93 93) u102 102),Z1393,Z1393⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3661,Z6120,Z3661,Z3661⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4840,(R Z7526 u28 28),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1657 u80 80),Z5314,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u116 Z2700 116),(R Z5642 u127 127),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3990,Z6524,Z3990,Z3990⟩⟩,⟨⟨(R u84 Z952 84),Z4935,(R Z7751 u28 28),(R u84 Z952 84)⟩,⟨Z1857,Z5401,Z1857,Z1857⟩,⟨(R u121 Z2960 121),(R (R Z5727 u102 102) u109 109),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4320,(R Z6786 u80 80),Z4320,Z4320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4342,Z6794,(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4940,(R (R Z7759 u28 28) u108 108),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1879,Z5409,Z1879,Z1879⟩,⟨Z3018,(R Z5732 u102 102),Z3018,Z3018⟩⟩,⟨⟨Z287,(R Z4548 u102 102),(R Z6988 u108 108),Z287⟩,⟨(R u84 Z1220 84),(R Z5021 u109 109),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2195,Z5491,Z2195,Z2195⟩,⟨Z3412,(R (R (R Z5834 u109 109) u117 117) u127 127),Z3412,Z3412⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z4768,(R Z7254 u28 28),(R (R Z518 u3 3) u15 15)⟩,⟨(R u84 Z1425 84),(R Z5232 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u46 Z2455 46),(R Z5570 u93 93),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3691,Z6184,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z745 71),(R Z4845 u117 117),(R Z7578 u28 28),(R u71 Z745 71)⟩,⟨(R u1 Z1668 1),Z5320,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5647 u117 117),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨(R Z4006 u102 102),(R Z6552 u28 28),(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4408 u93 93) u117 117),Z6834,(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4959,(R Z7791 u108 108),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u46 Z1939 46),Z5431,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z3069 u127 127),(R (R Z5748 u102 102) u117 117),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4640 u109 109),Z7061,(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 Z1265 121),(R Z5038 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2237 u108 108),(R Z5507 u127 127),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3471,Z5854,Z3471,Z3471⟩⟩,⟨⟨Z550,(R Z4788 u102 102),(R Z7289 u108 108),Z550⟩,⟨Z1461,Z5252,Z1461,Z1461⟩,⟨Z2507,(R Z5587 u102 102),Z2507,Z2507⟩,⟨Z3776,Z6272,Z3776,Z3776⟩⟩,⟨⟨(R u1 Z817 1),Z4871,Z7615,(R u1 Z817 1)⟩,⟨(R u106 Z1752 106),Z5340,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2821 u102 102) u117 117),Z5673,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z4062,Z6672,Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4460,Z6864,(R u65 Z64 65)⟩,⟨Z1088,(R Z4976 u93 93),Z1088,Z1088⟩,⟨(R (R Z2052 u8 8) u39 39),Z5449,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z3231,Z5800,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z421 65),Z4688,Z7139,(R u65 Z421 65)⟩,⟨Z1328,(R Z5055 u127 127),Z1328,Z1328⟩,⟨(R Z2264 u42 42),(R Z5526 u93 93),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3574,(R (R Z5870 u117 117) u127 127),Z3574,Z3574⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4808,(R (R Z7430 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1560,(R Z5281 u117 117),Z1560,Z1560⟩,⟨Z2596,(R Z5605 u102 102),Z2596,Z2596⟩,⟨Z3829,Z6368,Z3829,Z3829⟩⟩,⟨⟨Z882,(R Z4888 u127 127),(R (R Z7693 u28 28) u108 108),Z882⟩,⟨Z1813,Z5358,Z1813,Z1813⟩,⟨Z2878,(R Z5689 u117 117),Z2878,Z2878⟩,⟨(R Z4108 u117 117),(R Z6738 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z4500 u117 117),(R Z6907 u28 28),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u23 (R u7 Z1132 7) 23),Z4995,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u57 Z2097 57),Z5475,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3333,(R Z5818 u109 109),Z3333,Z3333⟩⟩,⟨⟨(R u106 Z476 106),(R Z4732 u127 127),(R Z7211 u108 108),(R u106 Z476 106)⟩,⟨Z1379,Z5210,Z1379,Z1379⟩,⟨Z2402,(R Z5552 u93 93),Z2402,Z2402⟩,⟨Z3633,(R Z6016 u108 108),Z3633,Z3633⟩⟩,⟨⟨Z654,Z4826,(R (R Z7483 u80 80) u108 108),Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5301,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),(R Z5630 u109 109),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3875,Z6468,Z3875,Z3875⟩⟩,⟨⟨(R u84 Z906 84),Z4922,(R (R Z7737 u28 28) u108 108),(R u84 Z906 84)⟩,⟨(R Z1839 u52 52),Z5385,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2941 57),(R Z5707 u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4270 u102 102),Z6759,(R Z4270 u102 102),(R Z4270 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4356 u117 117),Z6807,(R u65 Z19 65)⟩,⟨(R u84 Z1004 84),Z4945,(R (R Z7765 u28 28) u108 108),(R u84 Z1004 84)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5417 u127 127),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z3022 57),(R Z5736 u102 102),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4598,(R Z6995 u28 28),(R Z296 u102 102)⟩,⟨(R u84 Z1225 84),(R Z5025 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2207,(R Z5495 u117 117),Z2207,Z2207⟩,⟨Z3422,Z5838,Z3422,Z3422⟩⟩,⟨⟨Z526,Z4775,Z7262,Z526⟩,⟨(R u84 Z1429 84),(R Z5236 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2461,(R Z5575 u93 93),Z2461,Z2461⟩,⟨Z3703,Z6200,Z3703,Z3703⟩⟩,⟨⟨(R u71 Z751 71),(R Z4850 u102 102),(R Z7590 u28 28),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z5325,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2709 116),(R Z5651 u127 127),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨(R Z4020 u109 109),Z6572,(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4420 u93 93) u127 127),(R Z6841 u28 28),(R u1 Z36 1)⟩,⟨(R u23 Z1027 23),Z4963,(R Z7812 u108 108),(R u23 Z1027 23)⟩,⟨(R u71 Z2013 71),Z5436,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5752 u102 102) u127 127),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4648 u109 109) u127 127),(R Z7074 u80 80),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),Z5042,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,(R Z5512 u93 93),Z2241,Z2241⟩,⟨Z3495,(R Z5858 u117 117),Z3495,Z3495⟩⟩,⟨⟨Z557,Z4793,(R Z7322 u28 28),Z557⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5257 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z5592,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3783,(R Z6300 u80 80),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z845 65),(R Z4875 u127 127),(R Z7629 u108 108),(R u65 Z845 65)⟩,⟨Z1765,Z5345,Z1765,Z1765⟩,⟨Z2830,Z5677,Z2830,Z2830⟩,⟨Z4072,Z6713,Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4470 u102 102),(R Z6874 u108 108),(R u65 Z68 65)⟩,⟨Z1107,(R Z4980 u102 102),Z1107,Z1107⟩,⟨Z2064,(R Z5453 u127 127),Z2064,Z2064⟩,⟨(R u126 Z3301 126),Z5804,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4698,(R Z7154 u108 108),(R u65 Z428 65)⟩,⟨(R Z1338 u122 122),Z5195,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u46 Z2300 46),(R Z5530 u93 93),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3591,Z5960,Z3591,Z3591⟩⟩,⟨⟨Z609,(R Z4812 u127 127),(R (R Z7447 u28 28) u80 80),Z609⟩,⟨(R u23 Z1571 23),(R Z5286 u109 109),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R Z2611 u122 122),Z5618,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3835,Z6408,Z3835,Z3835⟩⟩,⟨⟨(R Z887 u20 20),Z4892,Z7705,(R Z887 u20 20)⟩,⟨Z1817,(R Z5364 u102 102),Z1817,Z1817⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5694 u117 117),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4120 u127 127),Z6743,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4510 u127 127),Z6925,(R u84 Z187 84)⟩,⟨(R u23 (R u7 Z1141 7) 23),Z4999,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5479,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3341,(R (R Z5822 u109 109) u127 127),Z3341,Z3341⟩⟩,⟨⟨Z480,(R Z4737 u93 93),Z7224,Z480⟩,⟨Z1386,Z5215,Z1386,Z1386⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z5556 u93 93),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3642,Z6056,Z3642,Z3642⟩⟩,⟨⟨Z663,Z4832,(R Z7502 u28 28),Z663⟩,⟨Z1641,(R Z5306 u127 127),Z1641,Z1641⟩,⟨(R u116 Z2693 116),(R Z5634 u117 117),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3883,Z6492,Z3883,Z3883⟩⟩,⟨⟨Z910,Z4928,(R Z7742 u28 28),Z910⟩,⟨Z1845,(R Z5391 u109 109),Z1845,Z1845⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5720 u102 102),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4284 u109 109),(R Z6764 u80 80),(R Z4284 u109 109),(R Z4284 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4372 u93 93),Z6813,(R u65 Z23 65)⟩,⟨(R u84 Z1008 84),Z4950,(R Z7772 u108 108),(R u84 Z1008 84)⟩,⟨Z1925,(R (R Z5423 u93 93) u109 109),Z1925,Z1925⟩,⟨(R u57 Z3032 57),(R Z5740 u102 102),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4618 u127 127),(R Z7038 u80 80),(R u71 Z319 71)⟩,⟨(R Z1232 u87 87),(R Z5030 u109 109),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2214,(R Z5499 u117 117),Z2214,Z2214⟩,⟨Z3428,(R Z5842 u127 127),Z3428,Z3428⟩⟩,⟨⟨Z540,Z4779,(R Z7274 u108 108),Z540⟩,⟨Z1433,Z5242,Z1433,Z1433⟩,⟨Z2472,(R Z5579 u93 93),Z2472,Z2472⟩,⟨Z3729,(R Z6236 u80 80),Z3729,Z3729⟩⟩,⟨⟨Z774,(R Z4854 u102 102),(R Z7594 u28 28),Z774⟩,⟨(R u65 Z1700 65),(R (R Z5329 u93 93) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2713 116),(R Z5656 u102 102),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z4028,(R Z6588 u108 108),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4434,(R Z6845 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z4967 u93 93),(R Z7827 u108 108),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u71 Z2021 71),Z5440,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z5792 u109 109) u117 117),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),Z4662,(R Z7097 u28 28),(R u1 Z389 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5046 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2250,(R Z5516 u93 93),Z2250,Z2250⟩,⟨Z3547,(R Z5862 u127 127),Z3547,Z3547⟩⟩,⟨⟨(R Z569 u28 28),(R Z4799 u93 93),(R Z7359 u28 28),(R Z569 u28 28)⟩,⟨(R u126 Z1544 126),(R Z5262 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2548 121),Z5596,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3789,(R Z6324 u80 80),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z853 65),(R Z4880 u109 109),(R Z7643 u28 28),(R u65 Z853 65)⟩,⟨(R (R Z1788 u3 3) u39 39),Z5349,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u23 Z2838 23),(R Z5681 u109 109),(R u23 Z2838 23),(R u23 Z2838 23)⟩,⟨Z4086,Z6717,Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4482 u109 109),Z6888,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1115,Z4985,Z1115,Z1115⟩,⟨(R Z2077 u102 102),(R Z5458 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 Z3305 126),(R Z5810 u127 127),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z440,(R Z4712 u117 117),(R (R Z7192 u28 28) u80 80),Z440⟩,⟨Z1358,(R Z5200 u109 109),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5535 u93 93) u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3613,Z5976,Z3613,Z3613⟩⟩,⟨⟨Z626,(R Z4817 u93 93),(R (R Z7452 u28 28) u80 80),Z626⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5290 u109 109),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2634 u52 52),Z5622,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3859,Z6428,Z3859,Z3859⟩⟩,⟨⟨Z895,Z4896,Z7715,Z895⟩,⟨Z1822,(R Z5368 u102 102),Z1822,Z1822⟩,⟨(R u116 Z2916 116),(R Z5698 u117 117),(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨(R Z4212 u102 102),(R Z6749 u80 80),(R Z4212 u102 102),(R Z4212 u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4526 u102 102),(R Z6938 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R (R Z5004 u102 102) u109 109),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z5483 u109 109),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3355,(R Z5826 u109 109),Z3355,Z3355⟩⟩,⟨⟨(R u106 Z485 106),Z4742,(R Z7234 u108 108),(R u106 Z485 106)⟩,⟨Z1390,(R Z5221 u127 127),Z1390,Z1390⟩,⟨Z2434,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2434,Z2434⟩,⟨Z3651,Z6100,Z3651,Z3651⟩⟩,⟨⟨Z683,Z4836,Z7515,Z683⟩,⟨Z1654,(R Z5311 u127 127),Z1654,Z1654⟩,⟨(R u116 Z2697 116),(R Z5639 u117 117),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3976,Z6512,Z3976,Z3976⟩⟩,⟨⟨(R u23 Z935 23),Z4932,(R Z7747 u28 28),(R u23 Z935 23)⟩,⟨Z1851,(R Z5395 u109 109),Z1851,Z1851⟩,⟨(R u121 Z2957 121),(R (R Z5724 u102 102) u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4294,(R Z6775 u108 108),Z4294,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4394 u93 93),(R Z6819 u28 28),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4954,(R Z7783 u108 108),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1931,(R (R Z5427 u93 93) u117 117),Z1931,Z1931⟩,⟨(R u121 Z3048 121),(R Z5744 u102 102),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4628 u109 109),Z7047,(R u71 Z326 71)⟩,⟨(R u57 Z1245 57),(R Z5034 u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2233,(R Z5503 u117 117),Z2233,Z2233⟩,⟨Z3443,Z5850,Z3443,Z3443⟩⟩,⟨⟨Z545,Z4784,(R Z7283 u108 108),Z545⟩,⟨(R u84 Z1438 84),(R Z5247 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3756,Z6252,Z3756,Z3756⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R (R Z4858 u102 102) u127 127),Z7605,(R (R Z782 u8 8) u15 15)⟩,⟨Z1724,(R Z5334 u93 93),Z1724,Z1724⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5660 u102 102),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4042,Z6636,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4444,Z6851,(R u1 Z44 1)⟩,⟨Z1076,(R Z4972 u93 93),Z1076,Z1076⟩,⟨Z2041,Z5445,Z2041,Z2041⟩,⟨(R u126 Z3201 126),Z5796,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4672 u127 127),Z7123,(R u1 Z401 1)⟩,⟨Z1317,(R Z5051 u117 117),Z1317,Z1317⟩,⟨Z2260,(R (R Z5520 u93 93) u127 127),Z2260,Z2260⟩,⟨Z3568,Z5866,Z3568,Z3568⟩⟩,⟨⟨Z575,Z4804,Z7369,Z575⟩,⟨Z1554,(R (R Z5267 u102 102) u127 127),Z1554,Z1554⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5601 u102 102),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3823,Z6352,Z3823,Z3823⟩⟩,⟨⟨Z864,Z4884,(R Z7656 u108 108),Z864⟩,⟨Z1796,Z5354,Z1796,Z1796⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z5685 u109 109),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z4096,Z6732,Z4096,Z4096⟩⟩⟩,⟨⟨⟨Z141,Z4490,Z6894,Z141⟩,⟨Z1125,(R Z4990 u127 127),Z1125,Z1125⟩,⟨Z2081,(R Z5462 u102 102),Z2081,Z2081⟩,⟨Z3318,Z5814,Z3318,Z3318⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4720 u117 117) u127 127),(R Z7201 u80 80),(R Z462 u42 42)⟩,⟨Z1370,Z5206,Z1370,Z1370⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5539 u93 93) u102 102),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3617,(R Z5992 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4822 u93 93) u117 117),(R Z7460 u80 80),(R (R Z650 u93 93) u109 109)⟩,⟨Z1614,Z5296,Z1614,Z1614⟩,⟨(R u116 Z2642 116),(R Z5626 u109 109),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3863,Z6448,Z3863,Z3863⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z4900 u117 117) u127 127),(R Z7733 u28 28),(R u84 Z902 84)⟩,⟨Z1829,(R (R Z5372 u102 102) u127 127),Z1829,Z1829⟩,⟨(R u116 Z2923 116),(R Z5703 u117 117),(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨Z4246,Z6753,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z4540 u102 102) u117 117),Z6964,(R (R Z268 u5 5) u8 8)⟩,⟨(R u23 Z1191 23),(R (R Z5008 u102 102) u117 117),(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨Z2189,(R (R Z5487 u109 109) u127 127),Z2189,Z2189⟩,⟨Z3373,(R Z5830 u109 109),Z3373,Z3373⟩⟩,⟨⟨Z503,Z4746,(R Z7248 u28 28),Z503⟩,⟨Z1421,(R Z5226 u93 93),Z1421,Z1421⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5566 u93 93),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3663,Z6124,Z3663,Z3663⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4841 u109 109),Z7538,(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1658 u80 80),Z5315,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5643 u117 117),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨(R Z3996 u93 93),Z6532,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩,⟨⟨(R Z969 u87 87),(R Z4936 u127 127),(R Z7753 u28 28),(R Z969 u87 87)⟩,⟨(R u116 Z1860 116),(R Z5402 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2961 121),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4322,(R Z6788 u80 80),Z4322,Z4322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4344,Z6795,(R u1 Z7 1)⟩,⟨(R u84 Z1001 84),(R Z4941 u102 102),(R Z7760 u28 28),(R u84 Z1001 84)⟩,⟨Z1888,(R Z5411 u127 127),Z1888,Z1888⟩,⟨(R u57 Z3019 57),(R Z5733 u102 102),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z290,(R (R Z4550 u102 102) u127 127),(R Z6992 u28 28),Z290⟩,⟨(R u84 Z1221 84),Z5022,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2196,Z5492,Z2196,Z2196⟩,⟨Z3413,(R Z5835 u109 109),Z3413,Z3413⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4769,(R Z7256 u28 28),(R (R Z519 u3 3) u15 15)⟩,⟨Z1426,(R Z5233 u93 93),Z1426,Z1426⟩,⟨(R u46 Z2456 46),(R (R Z5571 u93 93) u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3692,Z6188,Z3692,Z3692⟩⟩,⟨⟨(R u71 Z746 71),Z4846,Z7582,(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5321,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2706 116),(R Z5648 u117 117),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨(R Z4008 u102 102),(R (R Z6556 u28 28) u108 108),(R Z4008 u102 102),(R Z4008 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4412 u93 93),(R Z6835 u108 108),(R u65 Z33 65)⟩,⟨(R u84 Z1017 84),Z4960,(R Z7793 u108 108),(R u84 Z1017 84)⟩,⟨(R u71 Z2007 71),(R Z5432 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,(R (R (R Z5749 u102 102) u117 117) u127 127),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),(R Z4642 u109 109),(R Z7064 u108 108),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),Z5039,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2238 u108 108),(R Z5508 u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3472,Z5855,Z3472,Z3472⟩⟩,⟨⟨Z551,Z4790,(R Z7298 u80 80),Z551⟩,⟨(R (R Z1469 u30 30) u61 61),Z5253,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z5589,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3778,Z6276,Z3778,Z3778⟩⟩,⟨⟨(R u1 Z819 1),(R Z4872 u117 117),(R Z7623 u108 108),(R u1 Z819 1)⟩,⟨(R u106 Z1753 106),(R Z5341 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2825,Z5674,Z2825,Z2825⟩,⟨Z4064,Z6680,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4462,(R Z6865 u108 108),(R u65 Z65 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4977 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5450 u117 117),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z5801 u127 127),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4690 u127 127),(R Z7141 u108 108),(R u65 Z422 65)⟩,⟨Z1331,(R Z5056 u127 127),Z1331,Z1331⟩,⟨(R u46 Z2296 46),(R Z5527 u93 93),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3575,(R (R Z5871 u117 117) u127 127),Z3575,Z3575⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4809 u117 117),(R (R Z7440 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u23 Z1562 23),Z5283,(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨(R u116 Z2599 116),(R Z5606 u102 102),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3830,Z6384,Z3830,Z3830⟩⟩,⟨⟨Z883,Z4889,(R Z7694 u28 28),Z883⟩,⟨Z1814,Z5360,Z1814,Z1814⟩,⟨Z2888,Z5691,Z2888,Z2888⟩,⟨Z4112,Z6739,Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4502,Z6920,(R u84 Z179 84)⟩,⟨(R u23 (R u7 Z1135 7) 23),Z4996,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R Z2105 u42 42),Z5476,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3335,(R (R Z5819 u109 109) u117 117),Z3335,Z3335⟩⟩,⟨⟨Z477,Z4734,(R Z7217 u28 28),Z477⟩,⟨Z1381,(R Z5211 u102 102),Z1381,Z1381⟩,⟨Z2404,(R Z5553 u93 93),Z2404,Z2404⟩,⟨Z3635,Z6020,Z3635,Z3635⟩⟩,⟨⟨(R u46 Z656 46),(R Z4827 u102 102),(R (R Z7485 u80 80) u108 108),(R u46 Z656 46)⟩,⟨Z1633,(R Z5302 u127 127),Z1633,Z1633⟩,⟨Z2651,(R (R Z5631 u109 109) u127 127),Z2651,Z2651⟩,⟨Z3880,Z6472,Z3880,Z3880⟩⟩,⟨⟨Z907,Z4924,(R Z7738 u28 28),Z907⟩,⟨(R Z1841 u52 52),Z5387,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u57 Z2945 57),(R (R Z5717 u102 102) u109 109),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4272 u102 102),(R Z6760 u108 108),(R Z4272 u102 102),(R Z4272 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4360,(R Z6808 u28 28),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4946,(R Z7767 u28 28),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5419 u93 93),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3029 57),(R (R Z5737 u102 102) u127 127),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4602,(R Z6996 u28 28),(R Z297 u102 102)⟩,⟨(R u84 Z1226 84),Z5026,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2210,Z5496,Z2210,Z2210⟩,⟨Z3424,(R Z5839 u117 117),Z3424,Z3424⟩⟩,⟨⟨Z529,(R Z4776 u109 109),(R Z7268 u108 108),Z529⟩,⟨Z1430,Z5238,Z1430,Z1430⟩,⟨Z2463,(R (R Z5576 u93 93) u127 127),Z2463,Z2463⟩,⟨Z3716,Z6216,Z3716,Z3716⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4851 u102 102) u109 109),(R Z7591 u28 28),(R Z754 u80 80)⟩,⟨(R u65 Z1694 65),(R Z5326 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5652 u127 127),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z4022,Z6576,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4422,(R Z6842 u28 28),(R u1 Z37 1)⟩,⟨Z1028,Z4964,(R Z7823 u108 108),Z1028⟩,⟨(R u71 Z2016 71),Z5437,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5789 u109 109),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4650,(R Z7075 u80 80),(R u71 Z367 71)⟩,⟨(R Z1282 u93 93),(R Z5043 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2247,(R (R Z5513 u93 93) u109 109),Z2247,Z2247⟩,⟨Z3503,(R (R Z5859 u117 117) u127 127),Z3503,Z3503⟩⟩,⟨⟨Z559,Z4794,Z7334,Z559⟩,⟨(R u126 Z1539 126),(R Z5259 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2541 121),Z5593,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3784,(R Z6304 u80 80),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z847 65),(R Z4876 u109 109),(R Z7633 u28 28),(R u65 Z847 65)⟩,⟨Z1767,Z5346,Z1767,Z1767⟩,⟨(R u23 Z2832 23),Z5678,(R u23 Z2832 23),(R u23 Z2832 23)⟩,⟨Z4074,Z6714,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4472 u102 102),Z6877,(R u65 Z69 65)⟩,⟨Z1108,Z4982,Z1108,Z1108⟩,⟨Z2073,(R Z5455 u102 102),Z2073,Z2073⟩,⟨(R u126 Z3302 126),(R Z5806 u127 127),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4702,(R Z7167 u108 108),(R u65 Z430 65)⟩,⟨(R Z1339 u122 122),Z5196,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u46 Z2302 46),(R (R Z5531 u93 93) u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3593,Z5964,Z3593,Z3593⟩⟩,⟨⟨Z618,(R Z4813 u93 93),(R (R Z7448 u28 28) u80 80),Z618⟩,⟨Z1585,(R Z5287 u109 109),Z1585,Z1585⟩,⟨Z2613,Z5619,Z2613,Z2613⟩,⟨Z3837,(R Z6412 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R u84 Z891 84),(R Z4893 u127 127),(R Z7708 u108 108),(R u84 Z891 84)⟩,⟨Z1818,(R (R Z5365 u102 102) u109 109),Z1818,Z1818⟩,⟨(R u116 Z2910 116),Z5695,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R Z4200 u93 93),(R Z6744 u108 108),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨Z189,(R Z4512 u127 127),(R Z6928 u108 108),Z189⟩,⟨(R u23 (R u7 Z1143 7) 23),Z5000,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u121 Z2123 121),(R Z5480 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3351,(R Z5823 u109 109),Z3351,Z3351⟩⟩,⟨⟨(R u106 Z481 106),Z4738,Z7227,(R u106 Z481 106)⟩,⟨Z1387,(R Z5218 u117 117),Z1387,Z1387⟩,⟨(R (R Z2425 u15 15) u39 39),(R (R Z5558 u93 93) u127 127),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3644,Z6060,Z3644,Z3644⟩⟩,⟨⟨(R u46 Z665 46),Z4833,Z7505,(R u46 Z665 46)⟩,⟨Z1643,(R Z5307 u117 117),Z1643,Z1643⟩,⟨(R u116 Z2694 116),Z5635,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3884,(R Z6496 u28 28),Z3884,Z3884⟩⟩,⟨⟨Z915,(R Z4929 u109 109),(R Z7743 u28 28),Z915⟩,⟨(R u116 Z1847 116),(R Z5392 u109 109),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2954 121),(R (R Z5721 u102 102) u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4286,Z6765,Z4286,Z4286⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4374 u93 93),(R Z6814 u108 108),(R u65 Z24 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4951 u127 127),Z7777,(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u46 Z1926 46),(R Z5424 u93 93),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z3033 57),(R Z5741 u102 102),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4620 u127 127),Z7040,(R u71 Z320 71)⟩,⟨Z1235,(R Z5031 u109 109),Z1235,Z1235⟩,⟨Z2226,Z5500,Z2226,Z2226⟩,⟨Z3430,Z5844,Z3430,Z3430⟩⟩,⟨⟨Z541,(R Z4780 u117 117),Z7275,Z541⟩,⟨(R u84 Z1434 84),(R Z5243 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2479 u64 64),(R (R Z5580 u93 93) u127 127),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3742,Z6240,Z3742,Z3742⟩⟩,⟨⟨Z777,(R (R Z4855 u102 102) u117 117),(R Z7596 u28 28),Z777⟩,⟨(R u65 Z1701 65),(R Z5331 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,(R Z5657 u102 102),Z2735,Z2735⟩,⟨Z4030,Z6592,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4438 u109 109),(R Z6847 u28 28),(R u1 Z41 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z4968 u93 93) u102 102),(R Z7829 u108 108),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2022 71),Z5441,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3195 126),(R Z5793 u109 109),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4664,Z7102,(R u1 Z392 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5047 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2251,(R (R Z5517 u93 93) u117 117),Z2251,Z2251⟩,⟨Z3563,(R Z5863 u117 117),Z3563,Z3563⟩⟩,⟨⟨(R Z570 u28 28),Z4800,Z7364,(R Z570 u28 28)⟩,⟨(R u126 Z1545 126),(R Z5263 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2556 u117 117),(R Z5597 u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3803,(R Z6328 u80 80),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z854 65),(R Z4881 u109 109),(R Z7646 u28 28),(R u65 Z854 65)⟩,⟨(R (R Z1790 u3 3) u39 39),Z5350,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u23 Z2840 23),(R Z5682 u109 109),(R u23 Z2840 23),(R u23 Z2840 23)⟩,⟨Z4088,Z6719,Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4484 u109 109),Z6890,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,Z4986,Z1118,Z1118⟩,⟨(R Z2078 u102 102),(R Z5459 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3306 126),(R Z5811 u117 117),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z443,(R Z4714 u117 117),(R Z7195 u80 80),Z443⟩,⟨(R Z1363 u28 28),Z5202,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5536 u93 93) u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3614,Z5980,Z3614,Z3614⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4818 u93 93) u109 109),(R Z7456 u80 80),(R Z646 u93 93)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5291 u109 109) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2635 u52 52),Z5623,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3860,Z6432,Z3860,Z3860⟩⟩,⟨⟨Z897,(R Z4897 u127 127),(R Z7723 u108 108),Z897⟩,⟨Z1823,(R (R Z5369 u102 102) u117 117),Z1823,Z1823⟩,⟨(R u116 Z2917 116),Z5699,(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨(R Z4224 u109 109),Z6750,(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4528 u102 102),(R Z6939 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R Z5005 u102 102),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z5484 u109 109) u117 117),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3357,(R (R Z5827 u109 109) u127 127),Z3357,Z3357⟩⟩,⟨⟨(R u106 Z486 106),(R Z4743 u109 109),(R Z7238 u28 28),(R u106 Z486 106)⟩,⟨Z1391,(R Z5222 u93 93),Z1391,Z1391⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z5563 u93 93) u109 109),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3656,Z6104,Z3656,Z3656⟩⟩,⟨⟨Z695,(R Z4837 u127 127),(R Z7518 u108 108),Z695⟩,⟨(R Z1655 u80 80),(R Z5312 u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u116 Z2698 116),Z5640,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3982,Z6516,Z3982,Z3982⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z4933 u117 117),(R Z7749 u28 28),(R (R Z941 u3 3) u20 20)⟩,⟨(R u116 Z1854 116),(R (R Z5396 u109 109) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2958 121),(R (R Z5725 u102 102) u109 109),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4306,(R Z6782 u80 80),Z4306,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4396 u93 93),Z6831,(R u65 Z29 65)⟩,⟨(R u84 Z1013 84),(R Z4955 u102 102),(R Z7787 u108 108),(R u84 Z1013 84)⟩,⟨(R u46 Z1933 46),(R Z5428 u93 93),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z3058 121),(R Z5745 u102 102),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4632 u109 109),(R Z7049 u108 108),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),(R (R Z5035 u109 109) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2234,(R Z5504 u117 117),Z2234,Z2234⟩,⟨Z3445,(R Z5851 u127 127),Z3445,Z3445⟩⟩,⟨⟨Z546,(R Z4785 u93 93),Z7284,Z546⟩,⟨Z1439,Z5249,Z1439,Z1439⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z5584 u93 93),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3762,(R Z6256 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R Z4868 u109 109),(R Z7608 u108 108),(R (R Z783 u8 8) u15 15)⟩,⟨(R Z1734 u42 42),(R Z5335 u93 93),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u126 Z2809 126),(R Z5661 u102 102),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4046 u127 127),Z6652,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4450,(R Z6852 u108 108),(R u1 Z45 1)⟩,⟨Z1077,(R Z4973 u93 93),Z1077,Z1077⟩,⟨Z2042,(R Z5446 u109 109),Z2042,Z2042⟩,⟨(R u126 Z3203 126),Z5797,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4674,(R Z7128 u28 28),(R u1 Z405 1)⟩,⟨Z1320,(R Z5052 u117 117),Z1320,Z1320⟩,⟨Z2261,(R (R Z5521 u93 93) u102 102),Z2261,Z2261⟩,⟨Z3569,(R Z5867 u127 127),Z3569,Z3569⟩⟩,⟨⟨Z586,(R Z4805 u109 109),(R (R Z7407 u80 80) u108 108),Z586⟩,⟨(R u23 Z1555 23),(R Z5277 u109 109),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5602 u102 102),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3826,Z6356,Z3826,Z3826⟩⟩,⟨⟨Z869,(R Z4885 u117 117),Z7659,Z869⟩,⟨Z1799,(R Z5355 u109 109),Z1799,Z1799⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R Z5686 u109 109) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z4098,(R Z6733 u80 80),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z4492,Z6903,(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1126,(R Z4991 u102 102),Z1126,Z1126⟩,⟨(R Z2082 u102 102),(R (R Z5463 u102 102) u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3319,(R Z5815 u127 127),Z3319,Z3319⟩⟩,⟨⟨(R u106 Z470 106),Z4722,Z7203,(R u106 Z470 106)⟩,⟨Z1372,(R Z5207 u127 127),Z1372,Z1372⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5540 u93 93) u102 102),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3619,Z5996,Z3619,Z3619⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4823 u93 93),(R (R Z7464 u80 80) u108 108),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5297 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2644 116),(R Z5627 u109 109),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3864,Z6452,Z3864,Z3864⟩⟩,⟨⟨(R u84 Z903 84),Z4901,(R Z7734 u28 28),(R u84 Z903 84)⟩,⟨Z1831,(R Z5382 u109 109),Z1831,Z1831⟩,⟨Z2924,(R (R Z5704 u117 117) u127 127),Z2924,Z2924⟩,⟨Z4248,(R Z6754 u28 28),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z4542 u102 102),(R Z6972 u28 28),(R (R Z269 u5 5) u8 8)⟩,⟨Z1197,(R Z5009 u102 102),Z1197,Z1197⟩,⟨Z2190,Z5488,Z2190,Z2190⟩,⟨Z3375,(R (R Z5831 u109 109) u127 127),Z3375,Z3375⟩⟩,⟨⟨Z509,(R Z4747 u117 117),(R Z7250 u28 28),Z509⟩,⟨(R u84 Z1422 84),(R (R Z5227 u93 93) u109 109),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2452 u127 127),(R Z5567 u93 93),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3665,Z6136,Z3665,Z3665⟩⟩,⟨⟨(R Z703 u110 110),Z4842,(R Z7557 u108 108),(R Z703 u110 110)⟩,⟨Z1659,(R Z5316 u102 102),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2702 84) 116),Z5644,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3998,(R Z6536 u28 28),Z3998,Z3998⟩⟩,⟨⟨(R u84 Z997 84),Z4937,(R Z7754 u28 28),(R u84 Z997 84)⟩,⟨(R u116 Z1863 116),Z5403,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2962 121),(R (R Z5729 u102 102) u109 109),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4326 u102 102),(R (R Z6789 u80 80) u108 108),(R Z4326 u102 102),(R Z4326 u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4346,(R Z6802 u108 108),(R u1 Z16 1)⟩,⟨(R u84 Z1002 84),Z4943,(R Z7762 u28 28),(R u84 Z1002 84)⟩,⟨(R (R Z1893 u5 5) u39 39),Z5415,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u57 Z3020 57),(R (R Z5734 u102 102) u117 117),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,(R Z4590 u109 109),(R Z6993 u28 28),Z294⟩,⟨Z1222,Z5023,Z1222,Z1222⟩,⟨Z2198,(R Z5493 u127 127),Z2198,Z2198⟩,⟨Z3415,(R (R Z5836 u109 109) u127 127),Z3415,Z3415⟩⟩,⟨⟨Z523,(R Z4770 u93 93),Z7258,Z523⟩,⟨Z1427,(R (R Z5234 u93 93) u127 127),Z1427,Z1427⟩,⟨(R u46 Z2458 46),(R (R Z5573 u93 93) u117 117),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3696,Z6192,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z748 71),Z4847,(R Z7588 u28 28),(R u71 Z748 71)⟩,⟨(R u1 Z1677 1),(R Z5323 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z5649 u117 117) u127 127),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z4014,(R Z6560 u28 28),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4414 u93 93),(R Z6839 u28 28),(R u65 Z34 65)⟩,⟨Z1023,Z4961,Z7795,Z1023⟩,⟨(R u71 Z2010 71),Z5434,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5750 u102 102),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4644 u109 109),(R (R Z7072 u28 28) u80 80),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),Z5040,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2239 u108 108),(R Z5509 u93 93),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3475,(R Z5856 u127 127),Z3475,Z3475⟩⟩,⟨⟨Z553,(R Z4791 u109 109),(R Z7299 u80 80),Z553⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5254 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R Z5590 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3780,Z6284,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z840 65),Z4873,Z7626,(R u65 Z840 65)⟩,⟨(R u106 Z1758 106),Z5343,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2826,Z5675,Z2826,Z2826⟩,⟨(R Z4068 u93 93),Z6688,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4466 u127 127),Z6866,(R u65 Z66 65)⟩,⟨Z1103,(R (R Z4978 u93 93) u127 127),Z1103,Z1103⟩,⟨(R (R Z2055 u8 8) u39 39),Z5451,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R (R Z3233 u61 61) u64 64),Z5802,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4692 u127 127),Z7152,(R u65 Z424 65)⟩,⟨(R Z1336 u122 122),Z5193,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u46 Z2297 46),(R (R Z5528 u93 93) u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3579,(R Z5872 u127 127),Z3579,Z3579⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4810,(R (R Z7444 u28 28) u80 80),(R (R Z598 u80 80) u108 108)⟩,⟨Z1566,(R Z5284 u127 127),Z1566,Z1566⟩,⟨(R u116 Z2602 116),(R (R Z5607 u102 102) u127 127),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3832,Z6400,Z3832,Z3832⟩⟩,⟨⟨Z884,(R Z4890 u117 117),Z7698,Z884⟩,⟨Z1815,Z5361,Z1815,Z1815⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5692 u127 127),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z4114,Z6741,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4506,Z6923,(R u84 Z181 84)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z4997,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5477 u117 117),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3337,(R Z5820 u109 109),Z3337,Z3337⟩⟩,⟨⟨Z478,Z4735,Z7220,Z478⟩,⟨Z1384,Z5213,Z1384,Z1384⟩,⟨Z2407,(R Z5554 u93 93),Z2407,Z2407⟩,⟨Z3639,Z6028,Z3639,Z3639⟩⟩,⟨⟨Z657,Z4829,(R Z7491 u28 28),Z657⟩,⟨Z1634,(R Z5303 u117 117),Z1634,Z1634⟩,⟨Z2658,Z5632,Z2658,Z2658⟩,⟨Z3881,Z6476,Z3881,Z3881⟩⟩,⟨⟨Z908,Z4925,(R Z7740 u28 28),Z908⟩,⟨(R Z1842 u52 52),(R Z5389 u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2946 57),(R Z5718 u102 102),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4278,Z6761,Z4278,Z4278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4362,Z6810,(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4947,Z7769,(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5420 u93 93) u102 102),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3030 57),(R Z5738 u102 102),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4610,(R (R Z6997 u28 28) u108 108),(R Z298 u102 102)⟩,⟨(R u84 Z1227 84),(R Z5028 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2212,Z5497,Z2212,Z2212⟩,⟨Z3425,Z5840,Z3425,Z3425⟩⟩,⟨⟨Z535,Z4777,Z7271,Z535⟩,⟨(R u84 Z1431 84),(R Z5239 u109 109),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2467 46),(R (R Z5577 u93 93) u117 117),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3725,(R Z6220 u108 108),Z3725,Z3725⟩⟩,⟨⟨Z770,(R Z4852 u102 102),(R Z7592 u28 28),Z770⟩,⟨(R u65 Z1695 65),(R Z5327 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z5654 u102 102),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z4024,Z6580,Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4426 u102 102),(R Z6843 u28 28),(R u1 Z38 1)⟩,⟨Z1032,(R Z4965 u127 127),Z7824,Z1032⟩,⟨(R u71 Z2018 71),Z5438,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z3106 116),(R Z5790 u109 109),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4654,(R (R Z7078 u80 80) u108 108),(R u71 Z370 71)⟩,⟨Z1288,Z5044,Z1288,Z1288⟩,⟨Z2248,(R Z5514 u93 93),Z2248,Z2248⟩,⟨Z3505,Z5860,Z3505,Z3505⟩⟩,⟨⟨Z561,Z4796,(R Z7353 u28 28),Z561⟩,⟨(R u126 Z1541 126),(R (R Z5260 u102 102) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),(R Z5594 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3786,(R Z6308 u80 80),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z849 65),(R Z4877 u109 109),Z7637,(R u65 Z849 65)⟩,⟨Z1773,Z5347,Z1773,Z1773⟩,⟨(R u23 Z2834 23),(R Z5679 u127 127),(R u23 Z2834 23),(R u23 Z2834 23)⟩,⟨Z4076,Z6715,Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4478,(R Z6878 u108 108),(R u65 Z70 65)⟩,⟨Z1109,(R Z4983 u109 109),Z1109,Z1109⟩,⟨Z2074,(R (R Z5456 u102 102) u109 109),Z2074,Z2074⟩,⟨(R u126 Z3303 126),(R Z5807 u117 117),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4704,(R Z7184 u108 108),(R u65 Z431 65)⟩,⟨(R Z1340 u122 122),(R Z5197 u102 102),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u46 Z2304 46),(R (R Z5533 u93 93) u102 102),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3594,Z5968,Z3594,Z3594⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z4814 u93 93),(R (R (R Z7449 u28 28) u80 80) u108 108),(R (R Z620 u5 5) u15 15)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5288 u109 109) u117 117),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2632,Z5620,Z2632,Z2632⟩,⟨Z3854,Z6416,Z3854,Z3854⟩⟩,⟨⟨(R u84 Z892 84),(R Z4894 u117 117),Z7713,(R u84 Z892 84)⟩,⟨Z1819,(R Z5366 u102 102),Z1819,Z1819⟩,⟨(R u116 Z2911 116),Z5696,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨Z4204,Z6745,Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4518 u102 102),(R (R Z6936 u28 28) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R Z5001 u127 127),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u121 Z2125 121),(R Z5481 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3352,(R (R Z5824 u109 109) u117 117),Z3352,Z3352⟩⟩,⟨⟨(R u106 Z482 106),Z4739,(R Z7228 u28 28),(R u106 Z482 106)⟩,⟨Z1388,Z5219,Z1388,Z1388⟩,⟨(R (R Z2426 u15 15) u39 39),(R (R Z5559 u93 93) u109 109),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3645,(R Z6064 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u46 Z667 46),(R Z4834 u117 117),Z7507,(R u46 Z667 46)⟩,⟨Z1650,(R (R Z5309 u117 117) u127 127),Z1650,Z1650⟩,⟨(R u116 Z2695 116),Z5636,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3886,Z6500,Z3886,Z3886⟩⟩,⟨⟨Z917,Z4930,(R (R Z7744 u28 28) u108 108),Z917⟩,⟨Z1848,(R (R Z5393 u109 109) u117 117),Z1848,Z1848⟩,⟨(R u121 Z2955 121),(R Z5722 u102 102),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4290,Z6767,Z4290,Z4290⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4376 u93 93),Z6815,(R u65 Z25 65)⟩,⟨(R u84 Z1010 84),(R Z4952 u93 93),(R Z7778 u108 108),(R u84 Z1010 84)⟩,⟨Z1928,(R Z5425 u93 93),Z1928,Z1928⟩,⟨(R u57 Z3034 57),(R (R Z5742 u102 102) u127 127),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4622 u109 109),(R Z7043 u28 28),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R (R Z5032 u109 109) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,Z5501,Z2228,Z2228⟩,⟨Z3437,(R Z5846 u127 127),Z3437,Z3437⟩⟩,⟨⟨Z543,Z4782,Z7277,Z543⟩,⟨(R u84 Z1435 84),Z5245,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2488,(R (R Z5581 u93 93) u117 117),Z2488,Z2488⟩,⟨Z3750,Z6244,Z3750,Z3750⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z4856 u102 102),Z7602,(R (R Z779 u8 8) u15 15)⟩,⟨(R u65 Z1703 65),(R (R Z5332 u93 93) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5658 u102 102),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4036 u117 117),Z6600,(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4440 u109 109),Z6848,(R u1 Z42 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4970 u93 93),Z7836,(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),(R Z5442 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3197 126),(R Z5794 u109 109),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4666,(R Z7103 u108 108),(R u1 Z396 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5048,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2252,(R Z5518 u93 93),Z2252,Z2252⟩,⟨Z3564,(R Z5864 u117 117),Z3564,Z3564⟩⟩,⟨⟨(R Z571 u28 28),Z4801,(R Z7366 u108 108),(R Z571 u28 28)⟩,⟨(R u126 Z1546 126),(R (R Z5264 u102 102) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2560,(R Z5599 u102 102),Z2560,Z2560⟩,⟨Z3805,(R (R Z6336 u80 80) u108 108),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4882 u109 109) u127 127),(R (R Z7648 u28 28) u108 108),(R u65 Z856 65)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5351 u127 127),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u23 Z2843 23),(R (R Z5683 u109 109) u117 117),(R u23 Z2843 23),(R u23 Z2843 23)⟩,⟨(R Z4090 u109 109),Z6720,(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4486,(R Z6891 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1123,(R Z4987 u117 117),Z1123,Z1123⟩,⟨(R Z2079 u102 102),(R (R Z5460 u102 102) u117 117),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R Z3315 u127 127),(R Z5812 u117 117),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z446,(R Z4716 u117 117),(R (R Z7198 u80 80) u108 108),Z446⟩,⟨(R Z1364 u28 28),Z5203,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5537 u93 93) u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3615,Z5984,Z3615,Z3615⟩⟩,⟨⟨(R Z647 u109 109),(R Z4819 u93 93),(R (R Z7457 u80 80) u108 108),(R Z647 u109 109)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5292,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2637 u52 52),(R Z5624 u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3861,(R Z6436 u108 108),Z3861,Z3861⟩⟩,⟨⟨Z899,(R Z4898 u117 117),(R Z7727 u108 108),Z899⟩,⟨Z1825,(R Z5370 u102 102),Z1825,Z1825⟩,⟨Z2920,(R Z5701 u127 127),Z2920,Z2920⟩,⟨(R Z4240 u117 117),Z6751,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨Z247,(R Z4530 u102 102),(R Z6955 u108 108),Z247⟩,⟨Z1182,(R Z5006 u102 102),Z1182,Z1182⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5485 u109 109),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3359,(R (R Z5828 u109 109) u117 117),Z3359,Z3359⟩⟩,⟨⟨Z487,Z4744,Z7241,Z487⟩,⟨Z1392,(R Z5223 u93 93),Z1392,Z1392⟩,⟨(R Z2449 u109 109),(R (R Z5564 u93 93) u109 109),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3658,(R Z6112 u80 80),Z3658,Z3658⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4838 u102 102),(R Z7522 u28 28),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1656 u80 80),(R Z5313 u93 93),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5641,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3986,(R Z6520 u108 108),Z3986,Z3986⟩⟩,⟨⟨(R u84 Z945 84),Z4934,(R (R Z7750 u28 28) u108 108),(R u84 Z945 84)⟩,⟨(R u116 Z1856 116),Z5397,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2959 121),(R (R Z5726 u102 102) u109 109),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4312 u127 127),(R (R Z6783 u28 28) u80 80),(R Z4312 u127 127),(R Z4312 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4400 u93 93),Z6832,(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4957,Z7788,(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u46 Z1935 46),(R Z5429 u93 93),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z3059 121),(R (R Z5746 u102 102) u127 127),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4636 u109 109) u117 117),Z7059,(R u71 Z329 71)⟩,⟨(R u57 Z1250 57),Z5036,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2235,(R (R Z5505 u117 117) u127 127),Z2235,Z2235⟩,⟨Z3469,(R Z5852 u127 127),Z3469,Z3469⟩⟩,⟨⟨Z547,Z4786,Z7286,Z547⟩,⟨(R u84 Z1440 84),(R Z5250 u109 109),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z5585 u93 93) u127 127),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3763,Z6260,Z3763,Z3763⟩⟩,⟨⟨(R Z784 u8 8),Z4869,Z7613,(R Z784 u8 8)⟩,⟨(R u106 Z1740 106),(R Z5338 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u126 Z2813 126),(R (R Z5662 u102 102) u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4058,Z6656,Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4456 u117 117),Z6853,(R u65 Z62 65)⟩,⟨Z1079,(R Z4974 u93 93),Z1079,Z1079⟩,⟨Z2044,Z5447,Z2044,Z2044⟩,⟨(R u126 Z3208 126),(R Z5798 u117 117),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4682,(R (R Z7133 u28 28) u108 108),(R u65 Z415 65)⟩,⟨Z1322,(R (R Z5053 u117 117) u127 127),Z1322,Z1322⟩,⟨Z2262,(R Z5523 u93 93),Z2262,Z2262⟩,⟨Z3570,(R Z5868 u127 127),Z3570,Z3570⟩⟩,⟨⟨(R Z593 u80 80),Z4806,(R (R Z7413 u28 28) u80 80),(R Z593 u80 80)⟩,⟨Z1557,Z5279,Z1557,Z1557⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5603 u102 102),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3827,Z6360,Z3827,Z3827⟩⟩,⟨⟨Z873,Z4886,(R Z7688 u28 28),Z873⟩,⟨Z1805,Z5356,Z1805,Z1805⟩,⟨(R (R Z2876 u87 87) u127 127),Z5687,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨Z4100,Z6735,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z4494,Z6905,(R (R Z163 u3 3) u8 8)⟩,⟨Z1127,Z4993,Z1127,Z1127⟩,⟨Z2083,(R Z5473 u109 109),Z2083,Z2083⟩,⟨Z3323,(R Z5816 u127 127),Z3323,Z3323⟩⟩,⟨⟨Z472,Z4724,Z7204,Z472⟩,⟨Z1373,(R Z5208 u93 93),Z1373,Z1373⟩,⟨(R u46 (R Z2370 u42 42) 46),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3620,Z6008,Z3620,Z3620⟩⟩,⟨⟨Z652,(R Z4824 u93 93),(R (R Z7470 u80 80) u108 108),Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5299 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2645 116),(R (R Z5628 u109 109) u117 117),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3866,(R Z6456 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u84 Z904 84),(R Z4902 u127 127),(R Z7735 u28 28),(R u84 Z904 84)⟩,⟨Z1833,Z5383,Z1833,Z1833⟩,⟨Z2928,Z5705,Z2928,Z2928⟩,⟨Z4256,Z6756,Z4256,Z4256⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4544 u102 102),Z6976,(R (R Z270 u5 5) u8 8)⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5010 u102 102),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z2191,Z5489,Z2191,Z2191⟩,⟨Z3376,(R (R Z5832 u109 109) u117 117),Z3376,Z3376⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z4749,(R Z7252 u28 28),(R (R Z514 u3 3) u15 15)⟩,⟨Z1423,(R Z5228 u93 93),Z1423,Z1423⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z5568 u93 93) u117 117),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3689,Z6172,Z3689,Z3689⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z4843,(R Z7568 u28 28),(R (R Z704 u80 80) u110 110)⟩,⟨(R u1 Z1663 1),Z5318,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2703 116),Z5645,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z4002,(R Z6544 u28 28),Z4002,Z4002⟩⟩,⟨⟨(R u84 Z998 84),(R Z4938 u93 93),(R (R Z7755 u28 28) u108 108),(R u84 Z998 84)⟩,⟨(R Z1866 u108 108),Z5405,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2963 121),(R (R Z5730 u102 102) u109 109),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4334,(R Z6790 u80 80),Z4334,Z4334⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37572 ok37572)
