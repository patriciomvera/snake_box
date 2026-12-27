import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s29530 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100061195714567) (lf 90117) (lf 90117)) (node (lf 103365704237196) (lf 131953475846196) (lf 103365704237196) (lf 103365704237196)) (node (lf 5704933395) (lf 16441966600) (lf 5704933395) (lf 5704933395)) (node (lf 16577781975) (lf 882798990016725000) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887652990688889487364) (lf 1080992562489983082) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135802505322647) (lf 8265006138411358617658) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509721) (lf 1130534358286712852) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293455) (lf 7969759128750899150860) (lf 3293455) (lf 3293455))) (node (node (lf 12147925125) (lf 1116976278525345816) (lf 12147925125) (lf 12147925125)) (node (lf 21475369008) (lf 9150548936441364922432) (lf 21475369008) (lf 21475369008)) (node (lf 15772475619) (lf 138002265882662) (lf 15772475619) (lf 15772475619)) (node (lf 3506497) (lf 8191327227616722354196) (lf 3506497) (lf 3506497))) (node (node (lf 1253521) (lf 1053936877918912556) (lf 1253521) (lf 1253521)) (node (lf 15772377291) (lf 1053968763756265556) (lf 15772377291) (lf 15772377291)) (node (lf 1957999) (lf 1130534361910591562) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 111055641034790) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138823) (lf 105562176651328) (lf 1138823) (lf 1138823)) (node (lf 7449600047) (lf 8855301946572114755638) (lf 7449600047) (lf 7449600047)) (node (lf 12544182333624451366932) (lf 134704133701640) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2105595) (lf 936853181466918920) (lf 2105595) (lf 2105595))) (node (node (lf 647215) (lf 8486276976612030644248) (lf 647215) (lf 647215)) (node (lf 1581209) (lf 1080966172667183162) (lf 1581209) (lf 1581209)) (node (lf 1126021967331803290) (lf 1130525562327777302) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195163) (lf 8191327223218675843084) (lf 3195163) (lf 3195163))) (node (node (lf 963870386017198214) (lf 8486529178191163850776) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1613893) (lf 8855464081656258527296) (lf 1613893) (lf 1613893)) (node (lf 65427854647335) (lf 1130522265135022122) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342667) (lf 936831191234248726) (lf 3342667) (lf 3342667))) (node (node (lf 12013887651) (lf 119858310889516) (lf 12013887651) (lf 12013887651)) (node (lf 129756332376204) (lf 126458199326806) (lf 129756332376204) (lf 129756332376204)) (node (lf 1080995317645164718) (lf 76969035268104) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 136348502523915) (lf 972881979022753840) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1409392645) (lf 126452897726548) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 1116992771199762486) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 1130496974353940492) (lf 135804250415255) (lf 135804250415255)) (node (lf 1157561459784024256) (lf 1071967769371164680) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 3288473609) (lf 7896044216647034552344) (lf 3288473609) (lf 3288473609)) (node (lf 9224227823600260169882) (lf 123157785346106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245099727) (lf 1130522264061280282) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244331) (lf 81368558387220) (lf 3244331) (lf 3244331))) (node (node (lf 14563877015) (lf 6863008545114027376684) (lf 14563877015) (lf 14563877015)) (node (lf 56630687883331) (lf 119860189937736) (lf 56630687883331) (lf 56630687883331)) (node (lf 2040037) (lf 138004682096688) (lf 2040037) (lf 2040037)) (node (lf 3490145) (lf 882790194058133530) (lf 3490145) (lf 3490145))) (node (node (lf 10847144907794593103878) (lf 8264961099116549947444) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040730831) (lf 131956025983066) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 936830091722391560) (lf 811091) (lf 811091)) (node (lf 1035911486239457304) (lf 972881979022819390) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 40133852274697) (lf 1035947767908483083) (lf 40133852274697) (lf 40133852274697)) (node (lf 29140480991253) (lf 8634085132875273601078) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882121) (lf 1130485979774369812) (lf 66526426882121) (lf 66526426882121)) (node (lf 3547567) (lf 7674512144379207122956) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 8855301930079440338968) (lf 10403111059) (lf 10403111059)) (node (lf 96111964126363120197550110) (lf 8855337980866691924032) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17248821465) (lf 134704133701668) (lf 17248821465) (lf 17248821465)) (node (lf 3506485) (lf 1071938082557001748) (lf 3506485) (lf 3506485))) (node (node (lf 981886983751221386) (lf 8855274919476792344620) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 48933166948361) (lf 1080981565829988436) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411765419) (lf 1103512763743715396) (lf 131407411765419) (lf 131407411765419)) (node (lf 3260783) (lf 118753161953316) (lf 3260783) (lf 3260783))) (node (node (lf 129205167055019) (lf 981883680853753908) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448521) (lf 8855491124144743727206) (lf 14027448521) (lf 14027448521)) (node (lf 1859795) (lf 972862187813158920) (lf 1859795) (lf 1859795)) (node (lf 1053936877918584843) (lf 999913472794427462) (lf 1053936877918584843) (lf 1053936877918584843))))) (node (node (node (node (lf 155659) (lf 1008906381149601846) (lf 155659) (lf 155659)) (node (lf 1062952877763674252) (lf 8043618185729653817398) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14698602707) (lf 134701583253512) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 972870983906312200) (lf 2039929) (lf 2039929))) (node (node (lf 11611021453) (lf 1117024658043895920) (lf 11611021453) (lf 11611021453)) (node (lf 16711606453) (lf 8855301948771138011194) (lf 16711606453) (lf 16711606453)) (node (lf 1117015867454570648) (lf 1130496975025029142) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3227925) (lf 855760899712466956) (lf 3227925) (lf 3227925))) (node (node (lf 47830433718291) (lf 8412679151501408124952) (lf 47830433718291) (lf 47830433718291)) (node (lf 17248559295) (lf 8486484164185122619456) (lf 17248559295) (lf 17248559295)) (node (lf 15772442787) (lf 138003205521446) (lf 15772442787) (lf 15772442787)) (node (lf 3162439) (lf 7969687076654419230742) (lf 3162439) (lf 3162439))) (node (node (lf 1843345) (lf 8043744281021662281772) (lf 1843345) (lf 1843345)) (node (lf 14027415749) (lf 1117021358502264916) (lf 14027415749) (lf 14027415749)) (node (lf 61030076833839) (lf 1130525566220091472) (lf 61030076833839) (lf 61030076833839)) (node (lf 3187075) (lf 130849266253862) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 12886007872) (lf 1204363) (lf 1204363)) (node (lf 130854635823274) (lf 8412616117599299239990) (lf 130854635823274) (lf 130854635823274)) (node (lf 48934106488855) (lf 134705073340424) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105581) (lf 909834881834975240) (lf 2105581) (lf 2105581))) (node (node (lf 1433745) (lf 94568200896536) (lf 1433745) (lf 1433745)) (node (lf 1531963) (lf 8486466146488078221370) (lf 1531963) (lf 1531963)) (node (lf 794709) (lf 137999044345882) (lf 794709) (lf 794709)) (node (lf 3178789) (lf 7231799298206673846292) (lf 3178789) (lf 3178789))) (node (node (lf 48929945346069) (lf 8634112137980363456536) (lf 48929945346069) (lf 48929945346069)) (node (lf 55531042054213) (lf 128655746220096) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911075) (lf 138001460478000) (lf 16040911075) (lf 16040911075)) (node (lf 3342673) (lf 7674728322658879438870) (lf 3342673) (lf 3342673))) (node (node (lf 55528894275619) (lf 123156845821996) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436465227) (lf 8634085152666482901082) (lf 5436465227) (lf 5436465227)) (node (lf 202317723713616) (lf 936825693675814920) (lf 202317723713616) (lf 202317723713616)) (node (lf 819738704125280280) (lf 972885277557686320) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 4630683653) (lf 136348502523988) (lf 4630683653) (lf 4630683653)) (node (lf 3691405347) (lf 8412679167994082541622) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061571222) (lf 1130507969470382092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3219847) (lf 999917870841004040) (lf 3219847) (lf 3219847))) (node (node (lf 14026940557) (lf 8486340027006813945880) (lf 14026940557) (lf 14026940557)) (node (lf 1548475) (lf 8634112156672061128762) (lf 1548475) (lf 1548475)) (node (lf 123160269340878) (lf 16844636196) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391789) (lf 1071938082556919828) (lf 3391789) (lf 3391789))) (node (node (lf 1777817) (lf 8043600165833586163756) (lf 1777817) (lf 1777817)) (node (lf 98531217821732469624815622) (lf 125357748158536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974473) (lf 1103496270666399806) (lf 1974473) (lf 1974473)) (node (lf 3424613) (lf 4697931812) (lf 3424613) (lf 3424613))) (node (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (node (lf 1071978771065200842) (lf 8855491120846208843872) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2023669) (lf 82465788182536) (lf 2023669) (lf 2023669)) (node (lf 1116976279532273688) (lf 8781623061066245931070) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 9740205143287027277830) (lf 1026943869403299936) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 169328347742228) (lf 8486529194683838267446) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526963769429) (lf 137998641709076) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 675616914617319436) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 7896107267041817853976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691372719) (lf 981890277923520576) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 138003608223780) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 7453367392674450538516) (lf 3522871) (lf 3522871))) (node (node (lf 10403094669) (lf 8265006130714777223212) (lf 10403094669) (lf 10403094669)) (node (lf 14564270277) (lf 1117012562409111636) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023324234301610) (lf 134704133701702) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408241) (lf 909820588183601190) (lf 3408241) (lf 3408241))) (node (node (lf 8633913991695816810634) (lf 8265105214304626065460) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15101206729) (lf 136354877866086) (lf 15101206729) (lf 15101206729)) (node (lf 2040053) (lf 118753161674760) (lf 2040053) (lf 2040053)) (node (lf 11543830572) (lf 8191291228506517274698) (lf 11543830572) (lf 11543830572))))) (node (node (node (node (lf 548883) (lf 102260219002891) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 102266795671606) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 134702925594632) (lf 14698569875) (lf 14698569875)) (node (lf 25233924184) (lf 4698013704) (lf 25233924184) (lf 25233924184))) (node (node (lf 139275) (lf 16644137080) (lf 139275) (lf 139275)) (node (lf 1499289) (lf 8633977048683239768122) (lf 1499289) (lf 1499289)) (node (lf 1794139) (lf 1103489670912180246) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 909804095509413900) (lf 3227927) (lf 3227927))) (node (node (lf 84022336846697872777953286) (lf 117657945423896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 8412724209487914467392) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 138004682096678) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342663) (lf 972859988789985302) (lf 3342663) (lf 3342663))) (node (node (lf 1335331) (lf 8855401020266358947884) (lf 1335331) (lf 1335331)) (node (lf 13624713357) (lf 16643981396) (lf 13624713357) (lf 13624713357)) (node (lf 132507192090831) (lf 1103512765488545886) (lf 132507192090831) (lf 132507192090831)) (node (lf 83571943604235) (lf 999917870841004070) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1597587) (lf 1026930675263766600) (lf 1597587) (lf 1597587)) (node (lf 62126769446929) (lf 109963377180726) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641372183) (lf 1103463281961631756) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941693) (lf 1071964470836232200) (lf 1941693) (lf 1941693))) (node (node (lf 1433735) (lf 98966247473176) (lf 1433735) (lf 1433735)) (node (lf 1414164371814563866) (lf 8265123232001670463546) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909938719) (lf 134700509560858) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162407) (lf 7969669061156398088212) (lf 3162407) (lf 3162407))) (node (node (lf 10330573011789929414664) (lf 128653061865496) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13490495683) (lf 1008916274136907848) (lf 13490495683) (lf 13490495683)) (node (lf 1892581) (lf 138002265882672) (lf 1892581) (lf 1892581)) (node (lf 3359063) (lf 936831191234428950) (lf 3359063) (lf 3359063))) (node (node (lf 55528894275589) (lf 9150638997438796218412) (lf 55528894275589) (lf 55528894275589)) (node (lf 5302214727) (lf 8855464095949909688410) (lf 5302214727) (lf 5302214727)) (node (lf 17248952559) (lf 675621309442588680) (lf 17248952559) (lf 17248952559)) (node (lf 864774695634010123) (lf 972888576092618800) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 107762072780933) (lf 1008923973335646294) (lf 107762072780933) (lf 107762072780933)) (node (lf 12148170915) (lf 8265123229802647207990) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 137998105100300) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 666609713080860684) (lf 3285391) (lf 3285391))) (node (node (lf 1812111379) (lf 7379562404179991855128) (lf 1812111379) (lf 1812111379)) (node (lf 1548469) (lf 128655343566906) (lf 1548469) (lf 1548469)) (node (lf 1585320401457315920) (lf 16844718116) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178801) (lf 7969759133148945661972) (lf 3178801) (lf 3178801))) (node (node (lf 10404224882845061103626) (lf 8633895976193365557292) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 44535120453701) (lf 128656283091016) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 1130534361105285182) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359079) (lf 104458302767140) (lf 3359079) (lf 3359079))) (node (node (lf 90068884478223274941366282) (lf 864790090139303988) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192777) (lf 136354475212896) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007219) (lf 882787994900283400) (lf 2007219) (lf 2007219)) (node (lf 837764092583575563) (lf 7969930296323065118788) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 614411) (lf 15033491552) (lf 614411) (lf 614411)) (node (lf 30239992635415) (lf 8855473083357955145782) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865689) (lf 1130507970007253012) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195149) (lf 909804095509135372) (lf 3195149) (lf 3195149))) (node (node (lf 29138736029701) (lf 9150485864056349065240) (lf 29138736029701) (lf 29138736029701)) (node (lf 105565935583406) (lf 1053947873035190336) (lf 105565935583406) (lf 105565935583406)) (node (lf 7181492323) (lf 138000118136870) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 936830091722801172) (lf 3473723) (lf 3473723))) (node (node (lf 1548429) (lf 7896107278036934131756) (lf 1548429) (lf 1548429)) (node (lf 58829979607107) (lf 1080987063388209236) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941739) (lf 134705073340486) (lf 1941739) (lf 1941739)) (node (lf 3539313) (lf 118753161773094) (lf 3539313) (lf 3539313))) (node (node (lf 26941055131685) (lf 8634058110177997701172) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206673) (lf 134699569741832) (lf 15101206673) (lf 15101206673)) (node (lf 8121147479) (lf 107756703236104) (lf 8121147479) (lf 8121147479)) (lf 963869285364187188)))) (node (node (node (node (lf 1138821) (lf 1035930177937129530) (lf 1138821) (lf 1138821)) (node (lf 4228243499) (lf 8265006136212335362102) (lf 4228243499) (lf 4228243499)) (node (lf 5973385285) (lf 16442245128) (lf 5973385285) (lf 5973385285)) (node (lf 2040025) (lf 122052099309576) (lf 2040025) (lf 2040025))) (node (node (lf 253963) (lf 774702704428941336) (lf 253963) (lf 253963)) (node (lf 16711688373) (lf 981886979388637242) (lf 16711688373) (lf 16711688373)) (node (lf 52232909840411) (lf 1130514567211335702) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 1071933684510670860) (lf 3408153) (lf 3408153))) (node (node (lf 118209782161559) (lf 119856968712216) (lf 118209782161559) (lf 118209782161559)) (node (lf 13624713411) (lf 9150593972437638709312) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1130511270018580522) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 972859988790001686) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 8412697176895033917484) (lf 2886000675) (lf 2886000675)) (node (lf 15906513037) (lf 8486529212276024311894) (lf 15906513037) (lf 15906513037)) (node (lf 1080995317913796814) (lf 693631310173929480) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 9060384779) (lf 936842186350706730) (lf 9060384779) (lf 9060384779)))) (node (node (node (lf 872488965) (lf 13422362635) (lf 872488965) (lf 872488965)) (node (lf 91882494649641645491191824) (lf 1026920777310175286) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511432038939215151126) (lf 134699569938444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018049) (lf 122052099489800) (lf 17249018049) (lf 17249018049))) (node (node (lf 1187857) (lf 8855256894083166552088) (lf 1187857) (lf 1187857)) (node (lf 9224227824150620029098) (lf 8412724206189379584058) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12913148743045081579550) (lf 1130511268944838682) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309863) (lf 999880487445233684) (lf 3309863) (lf 3309863))) (node (node (lf 10268893333) (lf 6715425585324827770924) (lf 10268893333) (lf 10268893333)) (node (lf 1026930679425286276) (lf 8634040106774604464200) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2040039) (lf 138003205521456) (lf 2040039) (lf 2040039)) (node (lf 3277151) (lf 7969930271034297679894) (lf 3277151) (lf 3277151))) (node (node (lf 10773348927598900822020) (lf 136350985551916) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449731143) (lf 8855491117547673960538) (lf 7449731143) (lf 7449731143)) (node (lf 17248952529) (lf 81367081844744) (lf 17248952529) (lf 17248952529)) (node (lf 981868290710913048) (lf 882809985267433534) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 319495) (lf 1080981567373705302) (lf 319495) (lf 319495)) (node (lf 12282388627) (lf 9150566945342316298294) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 1130517865075179532) (lf 48934106603545) (lf 48934106603545)) (node (lf 3350935) (lf 7010429357724455305228) (lf 3350935) (lf 3350935))) (node (node (lf 3422740499) (lf 8265006119719660945432) (lf 3422740499) (lf 3422740499)) (node (lf 35738356244527) (lf 7896107289032050409536) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321425) (lf 16442245156) (lf 15101321425) (lf 15101321425)) (node (lf 3375413) (lf 909808493555744788) (lf 3375413) (lf 3375413))) (node (node (lf 12550627475) (lf 837764094328520748) (lf 12550627475) (lf 12550627475)) (node (lf 44535120453641) (lf 1008923970718318676) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407546245291) (lf 1130517868833275972) (lf 131407546245291) (lf 131407546245291)) (node (lf 3441003) (lf 936856480001851428) (lf 3441003) (lf 3441003))) (node (node (lf 129204361732267) (lf 8855301945472603127860) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396716465226540187664) (lf 128658162139236) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023603) (lf 972859988789870600) (lf 2023603) (lf 2023603)) (node (lf 963864887317676076) (lf 936859778536783942) (lf 963864887317676076) (lf 963864887317676076)))) (node (node (node (lf 1663115) (lf 1053968763756265483) (lf 1663115) (lf 1663115)) (node (lf 11437512784544503578646) (lf 131953610063926) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426767385) (lf 1130514567077117972) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 909804095509151756) (lf 3162383) (lf 3162383))) (node (node (lf 10182981059645083369476) (lf 1026904284635758616) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 175926223028272) (lf 8412679173491640680512) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 138001863180326) (lf 15504023779) (lf 15504023779)) (node (lf 3375425) (lf 7674755343157132083220) (lf 3375425) (lf 3375425))) (node (node (lf 6375596059) (lf 981879282807242796) (lf 6375596059) (lf 6375596059)) (node (lf 14698537163) (lf 1053967664244621396) (lf 14698537163) (lf 14698537163)) (node (lf 16175177901) (lf 1130517869235929162) (lf 16175177901) (lf 16175177901)) (node (lf 3252619) (lf 107756837699622) (lf 3252619) (lf 3252619))) (node (node (lf 1351106279510458404) (lf 125356405981236) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728595) (lf 134700240912392) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 118753161691144) (lf 7986667575) (lf 7986667575)) (lf 12080701492))))) (node (node (node (node (node (lf 155653) (lf 100064618512438) (lf 155653) (lf 155653)) (node (lf 129754989961386) (lf 136351522422836) (lf 129754989961386) (lf 129754989961386)) (node (lf 6107619411) (lf 16844619784) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 93463186325512) (lf 16577781943) (lf 16577781943))) (node (node (lf 1206988890464952330) (lf 15704580202) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 1107989974220161174) (lf 8412580091001303466042) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136904298930377) (lf 1130488178931875862) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326223) (lf 76970511958028) (lf 3326223) (lf 3326223))) (node (node (lf 810731505810817156) (lf 10201235480) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953575613) (lf 117660629778496) (lf 12953575613) (lf 12953575613)) (node (lf 15504007363) (lf 134704133701670) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 8781623037976501747732) (lf 3522881) (lf 3522881))) (node (node (lf 1581209) (lf 1080958476085788716) (lf 1581209) (lf 1581209)) (node (lf 129207314800843) (lf 1080990361923141716) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 1103500669920936016) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473785) (lf 114354578571302) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1204359) (lf 963875882433953856) (lf 1204359) (lf 1204359)) (node (lf 12819226795) (lf 105565330604086) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 138002668584968) (lf 1761367) (lf 1761367)) (node (lf 2056429) (lf 972881979022753800) (lf 2056429) (lf 2056429))) (node (node (lf 81605370723245044590002182) (lf 8633850929201975492632) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 2040001) (lf 1116994970223018042) (lf 2040001) (lf 2040001)) (node (lf 1126020317460381850) (lf 1103512760656707606) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244315) (lf 8781623033578455236620) (lf 3244315) (lf 3244315))) (node (node (lf 963870385950048390) (lf 8634103130781108699160) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 46734143692867) (lf 125357211287616) (lf 46734143692867) (lf 46734143692867)) (node (lf 13208400242012121219142) (lf 1130525563669954602) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178833) (lf 972859988790083606) (lf 3178833) (lf 3178833))) (node (node (lf 15235113123) (lf 8634085127377715462188) (lf 15235113123) (lf 15235113123)) (node (lf 129755929673868) (lf 128657222615126) (lf 129755929673868) (lf 129755929673868)) (node (lf 1076488969238724782) (lf 882782497342062600) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 774702707851493400) (lf 1071961172301299760) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 2483134469) (lf 128651921014868) (lf 2483134469) (lf 2483134469)) (node (lf 3959857203) (lf 12214501430) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068439) (lf 134699570036748) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162371) (lf 972891874627551240) (lf 3162371) (lf 3162371))) (node (node (lf 5435957257) (lf 8043618169236979400728) (lf 5435957257) (lf 5435957257)) (node (lf 12953559227) (lf 8486529196882861523002) (lf 12953559227) (lf 12953559227)) (node (lf 1008928926708973774) (lf 1130525562596212762) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260715) (lf 909808493555662868) (lf 3260715) (lf 3260715))) (node (node (lf 1253525) (lf 7379517379178834346028) (lf 1253525) (lf 1253525)) (node (lf 56630687948871) (lf 9150593976835685220424) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876169) (lf 134702925660222) (lf 1876169) (lf 1876169)) (node (lf 3514795) (lf 7674728324857902694426) (lf 3514795) (lf 3514795))) (node (node (lf 10847144912192639614982) (lf 8412535051706494795828) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14966972619) (lf 136354072559706) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 972858889278226440) (lf 811059) (lf 811059)) (node (lf 1053925884748972056) (lf 999903577189695550) (lf 1053925884748972056) (lf 1053925884748972056)))) (node (node (node (lf 9739988966106397196292) (lf 1035947770391609434) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 169328347856932) (lf 8855446061760190873654) (lf 169328347856932) (lf 169328347856932)) (node (lf 48934106505241) (lf 1130488178797658132) (lf 48934106505241) (lf 48934106505241)) (node (lf 3383707) (lf 7969660049559096819724) (lf 3383707) (lf 3383707))) (node (node (lf 12013723795) (lf 9150449835259330035736) (lf 12013723795) (lf 12013723795)) (node (lf 11732412989545260630046) (lf 9150485886046581620800) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 17248821457) (lf 138002668584996) (lf 17248821457) (lf 17248821457)) (node (lf 3522869) (lf 855765297758978068) (lf 3522869) (lf 3522869))) (node (node (lf 1269909) (lf 9150422824656682041388) (lf 1269909) (lf 1269909)) (node (lf 48933703852041) (lf 1117010363385823316) (lf 48933703852041) (lf 48933703852041)) (node (lf 129207851638955) (lf 1130534361507938372) (lf 129207851638955) (lf 129207851638955)) (node (lf 3285391) (lf 972891874627551268) (lf 3285391) (lf 3285391))) (node (node (lf 129205167022243) (lf 1008905279020630068) (lf 129205167022243) (lf 129205167022243)) (node (lf 15101206735) (lf 128658296356966) (lf 15101206735) (lf 15101206735)) (node (lf 1859763) (lf 999883785980035080) (lf 1859763) (lf 1859763)) (node (lf 1053936880133685292) (lf 1071971067906097222) (lf 1053936880133685292) (lf 1053936880133685292))))) (node (node (node (node (lf 286731) (lf 1035927978913873974) (lf 286731) (lf 286731)) (node (lf 129754989961356) (lf 8264979114614571089974) (lf 129754989961356) (lf 129754989961356)) (node (lf 14430134467) (lf 138000118136840) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161176) (lf 1071950177184858120) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11610988677) (lf 16107233392) (lf 11610988677) (lf 11610988677)) (node (lf 1581239) (lf 105565599039546) (lf 1581239) (lf 1581239)) (node (lf 1117012018962432152) (lf 134700241125398) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3277077) (lf 7969849200743446724620) (lf 3277077) (lf 3277077))) (node (node (lf 30238650343447) (lf 8634040080386325397528) (lf 30238650343447) (lf 30238650343447)) (node (lf 1581245) (lf 8855419045659984740416) (lf 1581245) (lf 1581245)) (node (lf 1876069) (lf 134705073340454) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 765694402843934742) (lf 3211591) (lf 3211591))) (node (node (lf 1843393) (lf 8265105209906579554348) (lf 1843393) (lf 1843393)) (node (lf 15906513099) (lf 15704342612) (lf 15906513099) (lf 15906513099)) (node (lf 110620845065368920025317422) (lf 1130534362313244752) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3219847) (lf 972888576092618790) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 12885426187) (lf 1335435) (lf 1335435)) (node (lf 62126769446959) (lf 8486403093894271664182) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641470535) (lf 138003608223752) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105533) (lf 936856480001851400) (lf 2105533) (lf 2105533))) (node (node (lf 1695889) (lf 6715425574329711493144) (lf 1695889) (lf 1695889)) (node (lf 34638576050203) (lf 8634040099078023069754) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 134700509478938) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 675621312663830548) (lf 3195173) (lf 3195173))) (node (node (lf 48929945346057) (lf 8855473066865280729112) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042021381) (lf 131954281152576) (lf 55531042021381) (lf 55531042021381)) (node (lf 16577847527) (lf 134703328297008) (lf 16577847527) (lf 16577847527)) (node (lf 3391829) (lf 7969876227838769135638) (lf 3391829) (lf 3391829))) (node (node (lf 29140078338053) (lf 8634103141776224976940) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436465223) (lf 9150593986731289870426) (lf 5436465223) (lf 5436465223)) (node (lf 202317723713584) (lf 972854491231649800) (lf 202317723713584) (lf 202317723713584)) (node (lf 837753102634795032) (lf 114354578571312) (lf 837753102634795032) (lf 837753102634795032)))) (node (node (node (lf 4630814725) (lf 1106004) (lf 4630814725) (lf 4630814725)) (node (lf 3959840803) (lf 8486466144289054965814) (lf 3959840803) (lf 3959840803)) (node (lf 1108004270019068054) (lf 1103489670241091596) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227907) (lf 1071975465952673800) (lf 3227907) (lf 3227907))) (node (node (lf 1712273) (lf 8633913979596758794264) (lf 1712273) (lf 1712273)) (node (lf 12953559213) (lf 8855473085556978401338) (lf 12953559213) (lf 12953559213)) (node (lf 122610177982670) (lf 134701583253540) (lf 122610177982670) (lf 122610177982670)) (node (lf 3440941) (lf 765693303735009300) (lf 3440941) (lf 3440941))) (node (node (lf 1269787) (lf 8264961094718503436332) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768226848774) (lf 8855473093253559795784) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2040009) (lf 1130517868430622782) (lf 2040009) (lf 2040009)) (node (lf 3457381) (lf 130849265991716) (lf 3457381) (lf 3457381))) (node (node (lf 32438747504683) (lf 7084387492795500675124) (lf 32438747504683) (lf 32438747504683)) (node (lf 1712209) (lf 9150639026026098540640) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 82465922400264) (lf 2056437) (lf 2056437)) (node (lf 10201653272) (lf 936856480001867844) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 106507) (lf 1035951068658057312) (lf 106507) (lf 106507)) (node (lf 12148170901) (lf 8634103147273783115830) (lf 12148170901) (lf 12148170901)) (node (lf 53332287332377) (lf 1130496974890811412) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293449) (lf 7674521151578461880332) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 8043681219631762702360) (lf 1220629) (lf 1220629)) (node (lf 105015911309487) (lf 1008911876090396736) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181475939) (lf 134706147213348) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 7674728321559367811092) (lf 3359035) (lf 3359035))) (node (node (lf 12684845197) (lf 8486367059599694495788) (lf 12684845197) (lf 12684845197)) (node (lf 14564335817) (lf 14630469716) (lf 14564335817) (lf 14564335817)) (node (lf 9224435015574619766954) (lf 138002668585030) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3441009) (lf 972870983906312230) (lf 3441009) (lf 3441009))) (node (node (lf 8633913990596238000266) (lf 8412679166894570913844) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16174948553) (lf 131957099724906) (lf 16174948553) (lf 16174948553)) (node (lf 2007269) (lf 130849265975304) (lf 2007269) (lf 2007269)) (node (lf 900818890580885556) (lf 8191327257303536304202) (lf 900818890580885556) (lf 900818890580885556))))) (node (node (node (node (lf 548899) (lf 963872583899070522) (lf 548899) (lf 548899)) (node (lf 4228259887) (lf 7379562420672666271798) (lf 4228259887) (lf 4228259887)) (node (lf 981902380672499858) (lf 138001460477960) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17249018073) (lf 111055640854536) (lf 17249018073) (lf 17249018073))) (node (node (lf 253969) (lf 6715389545532692463640) (lf 253969) (lf 253969)) (node (lf 2039991) (lf 8855337977568157040698) (lf 2039991) (lf 2039991)) (node (lf 6376087627) (lf 1130511268676403222) (lf 6376087627) (lf 6376087627)) (node (lf 3277079) (lf 936825693676290060) (lf 3277079) (lf 3277079))) (node (node (lf 84023517438318590189256710) (lf 8412697165899917639704) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033730115) (lf 8486511185782886891584) (lf 5033730115) (lf 5033730115)) (node (lf 195719848296484) (lf 134701583302698) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424585) (lf 882787994900414486) (lf 3424585) (lf 3424585))) (node (node (lf 2617548835) (lf 9150548925446248644652) (lf 2617548835) (lf 2617548835)) (node (lf 15906463885) (lf 9150566962934502342742) (lf 15906463885) (lf 15906463885)) (node (lf 132507192090799) (lf 1130534363252768862) (lf 132507192090799) (lf 132507192090799)) (node (lf 94567060045835) (lf 93463186374698) (lf 94567060045835) (lf 94567060045835)))) (node (node (node (lf 1597603) (lf 1080973870792310856) (lf 1597603) (lf 1597603)) (node (lf 11215908654132681342992) (lf 963870381587464246) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 65427317907479) (lf 1130484879725854732) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153058959936815292) (lf 111055641034760) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1695879) (lf 819738700702728216) (lf 1695879) (lf 1695879)) (node (lf 1414162721943142426) (lf 8412697184591615311930) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105784551419033653416149022) (lf 137999044444186) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211559) (lf 8781325800401094754324) (lf 3211559) (lf 3211559))) (node (node (lf 1261056275853262856) (lf 9150666008041444212760) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 15369543875) (lf 1117002666804412488) (lf 15369543875) (lf 15369543875)) (node (lf 16175128777) (lf 134704133701680) (lf 16175128777) (lf 16175128777)) (node (lf 3539287) (lf 972859988790263830) (lf 3539287) (lf 3539287))) (node (node (lf 10773132750418740527108) (lf 128654404042796) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6375989323) (lf 125358956118106) (lf 6375989323) (lf 6375989323)) (node (lf 16175194321) (lf 81366276538376) (lf 16175194321) (lf 16175194321)) (node (lf 900803497418096664) (lf 972891874627551280) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 1105927) (lf 1026938371845161046) (lf 1105927) (lf 1105927)) (node (lf 12148170899) (lf 8486484158687564480566) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 1103492968776024076) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293443) (lf 666609713215078412) (lf 3293443) (lf 3293443))) (node (node (lf 3422724115) (lf 864774696976515096) (lf 3422724115) (lf 3422724115)) (node (lf 1548461) (lf 131953878499386) (lf 1548461) (lf 1548461)) (node (lf 123710025179345) (lf 134702925594660) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211569) (lf 8781415872393642328084) (lf 3211569) (lf 3211569))) (node (node (lf 10404368998033136959498) (lf 8855256905078282829868) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 48933166964805) (lf 131954818023496) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098570) (lf 134703328313412) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457383) (lf 972881979022753828) (lf 3457383) (lf 3457383))) (node (node (lf 90068884532267570048622602) (lf 7896071253637961613364) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53331750363153) (lf 8634112179761805312100) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056439) (lf 82468069883912) (lf 2056439) (lf 2056439)) (node (lf 900814492534374444) (lf 8191291225207982391364) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 1155211) (lf 1080989263955099748) (lf 1155211) (lf 1155211)) (node (lf 34638307581975) (lf 126456051843126) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 1103489670777962516) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 972854491231846412) (lf 3244301) (lf 3244301))) (node (node (lf 46730922074117) (lf 109961363914776) (lf 46730922074117) (lf 46730922074117)) (node (lf 105565935550638) (lf 1080969471202066496) (lf 105565935550638) (lf 105565935550638)) (node (lf 6913024067) (lf 16442064934) (lf 6913024067) (lf 6913024067)) (node (lf 3211583) (lf 972858889278636052) (lf 3211583) (lf 3211583))) (node (node (lf 103364428988556) (lf 8633977040986658373676) (lf 103364428988556) (lf 103364428988556)) (node (lf 12175256455500754599946) (lf 1117015860944044116) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726061) (lf 138003608223814) (lf 15906726061) (lf 15906726061)) (node (lf 3359091) (lf 104458302767142) (lf 3359091) (lf 3359091))) (node (node (lf 26941055131661) (lf 9150566944242804670516) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948497) (lf 137998104625160) (lf 16174948497) (lf 16174948497)) (node (lf 8121147447) (lf 4697931784) (lf 8121147447) (lf 8121147447)) (lf 981883680853491723)))) (node (node (node (node (lf 1204357) (lf 1116994971229945914) (lf 1204357) (lf 1204357)) (node (lf 7449468971) (lf 8412580088802280210486) (lf 7449468971) (lf 7449468971)) (node (lf 5973385237) (lf 16844898312) (lf 5973385237) (lf 5973385237)) (node (lf 2056427) (lf 130849266073608) (lf 2056427) (lf 2056427))) (node (node (lf 253959) (lf 7895981166252251250712) (lf 253959) (lf 253959)) (node (lf 1482905) (lf 1008908577555513402) (lf 1482905) (lf 1482905)) (node (lf 122610245001371) (lf 1103496267982045206) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 7674755338759085572108) (lf 3490073) (lf 3490073))) (node (node (lf 819738705199775878) (lf 8855446045267516456984) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 14161584323) (lf 123158187999296) (lf 14161584323) (lf 14161584323)) (node (lf 56631493189671) (lf 138000118366250) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244363) (lf 765694404723032086) (lf 3244363) (lf 3244363))) (node (node (lf 3422871587) (lf 8634058105779951190060) (lf 3422871587) (lf 3422871587)) (node (lf 15906414733) (lf 8634103164865969160278) (lf 15906414733) (lf 15906414733)) (node (lf 1080995317913796782) (lf 76968229961736) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 117656804573195) (lf 972870983906541610) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 1409359877) (lf 117656804573268) (lf 1409359877) (lf 1409359877)) (node (lf 11216124835161333678096) (lf 1035927976699134006) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103367511405016791359471638) (lf 137998104821772) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248952545) (lf 130849266253832) (lf 17248952545) (lf 17248952545))) (node (node (lf 1140957193) (lf 100065759117336) (lf 1140957193) (lf 1140957193)) (node (lf 9224227824150620029082) (lf 8634085135074296856634) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195735) (lf 137999044624410) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326247) (lf 765693303332323348) (lf 3326247) (lf 3326247))) (node (node (lf 119307280507029) (lf 810742496564248620) (lf 119307280507029) (lf 119307280507029)) (node (lf 56629748359235) (lf 9150548940839411433544) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892553) (lf 134705073340464) (lf 1892553) (lf 1892553)) (node (lf 3318163) (lf 8191291199919214952470) (lf 3318163) (lf 3318163))) (node (node (lf 56628540137507) (lf 819754093865517108) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449862223) (lf 9150639022727563657306) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731837136) (lf 882786895388639240) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 1008889888475185176) (lf 7674728344649111994430) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 581639) (lf 1117010364392734806) (lf 581639) (lf 581639)) (node (lf 12550824099) (lf 119858981978166) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348809) (lf 1103500665357533196) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 7231790286609372577804) (lf 3449251) (lf 3449251))) (node (node (lf 5570224147) (lf 8412580072309605793816) (lf 5570224147) (lf 5570224147)) (node (lf 35738356244511) (lf 8265042170506912530496) (lf 35738356244511) (lf 35738356244511)) (node (lf 17248821471) (lf 16844898340) (lf 17248821471) (lf 17248821471)) (node (lf 3391797) (lf 936830091722620948) (lf 3391797) (lf 3391797))) (node (node (lf 14698111123) (lf 7896044227642150830124) (lf 14698111123) (lf 14698111123)) (node (lf 48933166964745) (lf 1026938369496236116) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307900137643) (lf 1103500669115629636) (lf 130307900137643) (lf 130307900137643)) (node (lf 3457387) (lf 972885277557686308) (lf 3457387) (lf 3457387))) (node (node (lf 102815948431523) (lf 105565196386356) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396716473473078771728) (lf 9150666049822886068324) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056419) (lf 999881586956746760) (lf 2056419) (lf 2056419)) (node (lf 981879282806915083) (lf 972888576092618822) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 1155085) (lf 1117019160485757030) (lf 1155085) (lf 1155085)) (node (lf 11437512780695877238806) (lf 136351656640566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103972048137830297584074776) (lf 1103496267847827476) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3211535) (lf 972854491231862796) (lf 3211535) (lf 3211535))) (node (node (lf 12147925139) (lf 1035911484024717336) (lf 12147925139) (lf 12147925139)) (node (lf 21475369022) (lf 8486466149786613104704) (lf 21475369022) (lf 21475369022)) (node (lf 15772459235) (lf 16442245158) (lf 15772459235) (lf 15772459235)) (node (lf 3408193) (lf 7969903248337021779988) (lf 3408193) (lf 3408193))) (node (node (lf 4228112407) (lf 1008900880974118956) (lf 4228112407) (lf 4228112407)) (node (lf 15772278987) (lf 1080989262411497556) (lf 15772278987) (lf 15772278987)) (node (lf 1941733) (lf 1103500669518282826) (lf 1941733) (lf 1941733)) (node (lf 3375481) (lf 936856480001851430) (lf 3375481) (lf 3375481))) (node (node (lf 1351106279510458380) (lf 126455917625396) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5839167571) (lf 137998775795720) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 122052099227656) (lf 16712130791) (lf 16712130791)) (lf 12080021515))))) (node (node (node (node (node (lf 286725) (lf 100061195714571) (lf 286725) (lf 286725)) (node (lf 129753983303820) (lf 837769591886659638) (lf 129753983303820) (lf 129753983303820)) (node (lf 5839151171) (lf 16441982984) (lf 5839151171) (lf 5839151171)) (node (lf 16577650871) (lf 909820588183601160) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940485) (lf 15704342539) (lf 9731940485) (lf 9731940485)) (node (lf 1499317) (lf 8486367067296275890234) (lf 1499317) (lf 1499317)) (node (lf 1117015867454570696) (lf 137998775910422) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3178773) (lf 936825693676109836) (lf 3178773) (lf 3178773))) (node (node (lf 1237015) (lf 8043744270026546003992) (lf 1237015) (lf 1237015)) (node (lf 12953575613) (lf 8265123235300205346880) (lf 12953575613) (lf 12953575613)) (node (lf 15504007331) (lf 138002668584998) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 693636810684973078) (lf 3547567) (lf 3547567))) (node (node (lf 1843353) (lf 1116987273641623596) (lf 1843353) (lf 1843353)) (node (lf 129207314768067) (lf 15435874388) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929871) (lf 1130522267685158992) (lf 62129856929871) (lf 62129856929871)) (node (lf 3506553) (lf 118753161953318) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335431) (lf 1053947875249963072) (lf 1335431) (lf 1335431)) (node (lf 16040452267) (lf 900819986669961270) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 134704670638088) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056381) (lf 1071961172301299720) (lf 2056381) (lf 2056381))) (node (node (lf 1187979) (lf 8855211858086892765208) (lf 1187979) (lf 1187979)) (node (lf 2039961) (lf 12482936890) (lf 2039961) (lf 2039961)) (node (lf 794715) (lf 1130534358420930582) (lf 794715) (lf 794715)) (node (lf 3277083) (lf 6272568606372032331796) (lf 3277083) (lf 3277083))) (node (node (lf 1253401) (lf 8855464059666025971736) (lf 1253401) (lf 1253401)) (node (lf 55530236715075) (lf 8634112159970596012096) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400242012121219110) (lf 1130534359763107882) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211601) (lf 855766397270605846) (lf 3211601) (lf 3211601))) (node (node (lf 124256760709283) (lf 8855446056262632734764) (lf 124256760709283) (lf 124256760709283)) (node (lf 129756332327052) (lf 9150666042126304673878) (lf 129756332327052) (lf 129756332327052)) (node (lf 1974385) (lf 76970511663112) (lf 1974385) (lf 1974385)) (node (lf 774702701744422923) (lf 107756837699632) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 4630618117) (lf 128652189450324) (lf 4630618117) (lf 4630618117)) (node (lf 3557187603) (lf 8043744286519220420662) (lf 3557187603) (lf 3557187603)) (node (lf 1108007568621101266) (lf 137998104920076) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3187075) (lf 999913472794427400) (lf 3187075) (lf 3187075))) (node (node (lf 5436219409) (lf 8264979098121896673304) (lf 5436219409) (lf 5436219409)) (node (lf 12685107381) (lf 8634103149472806371386) (lf 12685107381) (lf 12685107381)) (node (lf 123160269373654) (lf 1130534358689366042) (lf 123160269373654) (lf 123160269373654)) (node (lf 3309867) (lf 936830091722539028) (lf 3309867) (lf 3309867))) (node (node (lf 14563877013) (lf 819749695819005996) (lf 14563877013) (lf 14563877013)) (node (lf 98530627489893313900199942) (lf 123158724870216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081609) (lf 138001460543550) (lf 16712081609) (lf 16712081609)) (node (lf 3539297) (lf 972862187813519386) (lf 3539297) (lf 3539297))) (node (node (lf 10847144912193109417990) (lf 8633895980591412068404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040714443) (lf 125359358771296) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 999880487445102600) (lf 679987) (lf 679987)) (node (lf 1080947482513244184) (lf 7969903271426765963326) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 79791760533807327459983364) (lf 1117012563415990362) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 169328347856916) (lf 9150593966940080570422) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526426882073) (lf 134700106809364) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178761) (lf 8191020978444014092300) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 105563317338136) (lf 14161207443) (lf 14161207443)) (node (lf 106115691405495) (lf 109964048269376) (lf 106115691405495) (lf 106115691405495)) (node (lf 1153045214564909264) (lf 134704670638116) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359031) (lf 7674701299961603538964) (lf 3359031) (lf 3359031))) (node (node (lf 1269901) (lf 102266124582956) (lf 1269901) (lf 1269901)) (node (lf 12101460473106039095364) (lf 14362001492) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 9224444023324234498250) (lf 134703730999366) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3309935) (lf 999917870841004068) (lf 3309935) (lf 3309935))) (node (node (lf 6862972516324592599178) (lf 1053941275965423668) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16174948559) (lf 9150666050922397696102) (lf 16174948559) (lf 16174948559)) (node (lf 1728691) (lf 93461307228168) (lf 1728691) (lf 1728691)) (node (lf 1116987274648551468) (lf 999917870841004102) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 548875) (lf 1080963973643681799) (lf 548875) (lf 548875)) (node (lf 1433647) (lf 8633913996089433210934) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 16442064904) (lf 14430134419) (lf 14430134419)) (node (lf 25233924214) (lf 104457765781512) (lf 25233924214) (lf 25233924214))) (node (node (lf 1155205) (lf 16107044875) (lf 1155205) (lf 1155205)) (node (lf 12953510041) (lf 8043681238323460374586) (lf 12953510041) (lf 12953510041)) (node (lf 9150593986187843141784) (lf 137998776008726) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3162391) (lf 882782497476739084) (lf 3162391) (lf 3162391))) (node (node (lf 47830836387863) (lf 8855401009271242670104) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105537) (lf 9150566950839874437184) (lf 2105537) (lf 2105537)) (node (lf 195719848542276) (lf 138003608223782) (lf 195719848542276) (lf 195719848542276)) (node (lf 3227975) (lf 82468069998614) (lf 3227975) (lf 3227975))) (node (node (lf 12953264273) (lf 8412679162496524402732) (lf 12953264273) (lf 12953264273)) (node (lf 14027415693) (lf 1117024657037197396) (lf 14027415693) (lf 14027415693)) (node (lf 13503521126143398363182) (lf 1103512765085892696) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3416479) (lf 972891874627551270) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 963880280480464968) (lf 1597579) (lf 1597579)) (node (lf 35737416605713) (lf 8855337975369133785142) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641470487) (lf 134706147213320) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007277) (lf 972885277557686280) (lf 2007277) (lf 2007277))) (node (node (lf 1433739) (lf 810731501447970840) (lf 1433739) (lf 1433739)) (node (lf 1414164371814629418) (lf 8855401027962940342330) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690034775) (lf 137999044362266) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 7453160227091591118868) (lf 3227941) (lf 3227941))) (node (node (lf 48929945329673) (lf 126454038577176) (lf 48929945329673) (lf 48929945329673)) (node (lf 11953868501719538221060) (lf 136352327729216) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135255904018658) (lf 16442245168) (lf 135255904018658) (lf 135255904018658)) (node (lf 3490133) (lf 8781532967083465801750) (lf 3490133) (lf 3490133))) (node (node (lf 55528894341157) (lf 125355869110316) (lf 55528894341157) (lf 55528894341157)) (node (lf 6376005711) (lf 123159932829786) (lf 6376005711) (lf 6376005711)) (node (lf 202317723467824) (lf 999876089398525960) (lf 202317723467824) (lf 202317723467824)) (node (lf 837753097467133963) (lf 118753161953328) (lf 837753097467133963) (lf 837753097467133963)))) (node (node (node (lf 13221601413) (lf 688139) (lf 13221601413) (lf 13221601413)) (node (lf 3959840787) (lf 8855401025763917086774) (lf 3959840787) (lf 3959840787)) (node (lf 1108007568621101206) (lf 1130511268005314572) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3252619) (lf 5534689831825006821388) (lf 3252619) (lf 3252619))) (node (node (lf 1204243) (lf 8855274908481676066840) (lf 1204243) (lf 1204243)) (node (lf 1581245) (lf 126456320278586) (lf 1581245) (lf 1581245)) (node (lf 1843297) (lf 138000118136868) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 7231889370199221420052) (lf 3457325) (lf 3457325))) (node (node (lf 50031738740763) (lf 8412535047308448284716) (lf 50031738740763) (lf 50031738740763)) (node (lf 98531217821735768159698950) (lf 126457259802696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664420122824) (lf 1130525565012131902) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3506533) (lf 93463186325540) (lf 3506533) (lf 3506533))) (node (node (lf 58827831877675) (lf 7896044232040197341236) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750412361) (lf 128657893703776) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007267) (lf 765694402843820040) (lf 2007267) (lf 2007267)) (node (lf 10200743947) (lf 972885277557702724) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 221195) (lf 1080987064931844192) (lf 221195) (lf 221195)) (node (lf 1098981675319574676) (lf 8855464076158700388406) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526426865737) (lf 134700106907668) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 7969669056758351577100) (lf 3326217) (lf 3326217))) (node (node (lf 46730922074131) (lf 8265042148516679974936) (lf 46730922074131) (lf 46730922074131)) (node (lf 864796144299327662) (lf 1026926274868314176) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6778806339) (lf 138004682096676) (lf 6778806339) (lf 6778806339)) (node (lf 3391803) (lf 8781532965983954173972) (lf 3391803) (lf 3391803))) (node (node (lf 1220749) (lf 105564659515436) (lf 1220749) (lf 1220749)) (node (lf 118761216090308) (lf 1026943867054456916) (lf 118761216090308) (lf 118761216090308)) (node (lf 16175177963) (lf 134704670638150) (lf 16175177963) (lf 16175177963)) (node (lf 3457393) (lf 104457765781542) (lf 3457393) (lf 3457393))) (node (node (lf 8633913991695749628042) (lf 117659824472116) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027399313) (lf 136355146301546) (lf 14027399313) (lf 14027399313)) (node (lf 2007221) (lf 93461307244552) (lf 2007221) (lf 2007221)) (node (lf 98965106884660) (lf 8191327260602071187536) (lf 98965106884660) (lf 98965106884660))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981886982408585274) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449485359) (lf 864791189650931766) (lf 7449485359) (lf 7449485359)) (node (lf 5704933445) (lf 134703328296968) (lf 5704933445) (lf 5704933445)) (node (lf 2105593) (lf 114354578391048) (lf 2105593) (lf 2105593))) (node (node (lf 385041) (lf 6862963498122637312024) (lf 385041) (lf 385041)) (node (lf 16711606425) (lf 109963645616186) (lf 16711606425) (lf 16711606425)) (node (lf 6376087579) (lf 134700241305622) (lf 6376087579) (lf 6376087579)) (node (lf 3293463) (lf 972854491232124940) (lf 3293463) (lf 3293463))) (node (node (lf 84023517546404981246148614) (lf 8634058094784834912280) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5570601027) (lf 8634085138372831739968) (lf 5570601027) (lf 5570601027)) (node (lf 15906676933) (lf 138000118186026) (lf 15906676933) (lf 15906676933)) (node (lf 3457353) (lf 82468070014998) (lf 3457353) (lf 3457353))) (node (node (lf 2885984291) (lf 117659287601196) (lf 2885984291) (lf 2885984291)) (node (lf 15906513093) (lf 119861129461846) (lf 15906513093) (lf 15906513093)) (node (lf 131407411994831) (lf 666609712007053320) (lf 131407411994831) (lf 131407411994831)) (node (lf 100064618266635) (lf 972870983906361386) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 7158066364012550996100) (lf 1117002667811340360) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11216124835161333678124) (lf 981884780365381686) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 65426780905495) (lf 1103464381473275916) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018097) (lf 114354578571272) (lf 17249018097) (lf 17249018097))) (node (node (lf 1695919) (lf 7896026202248525037592) (lf 1695919) (lf 1695919)) (node (lf 105015911276699) (lf 8855419042361449857082) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913153249393756454942) (lf 1130507970409906202) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227943) (lf 81368558370836) (lf 3227943) (lf 3227943))) (node (node (lf 1261056275853246472) (lf 131951596797976) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 13490495621) (lf 13422461000) (lf 13490495621) (lf 13490495621)) (node (lf 1974503) (lf 138002668585008) (lf 1974503) (lf 1974503)) (node (lf 3342681) (lf 999881586957139990) (lf 3342681) (lf 3342681))) (node (node (lf 10773348927599370608674) (lf 9150666019036560490540) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7449731147) (lf 8855473103149164445786) (lf 7449731147) (lf 7449731147)) (node (lf 141303419363537) (lf 81366410756104) (lf 141303419363537) (lf 141303419363537)) (node (lf 83571944095768) (lf 999917870841004080) (lf 83571944095768) (lf 83571944095768)))) (node (node (node (lf 73735) (lf 1035945571099918422) (lf 73735) (lf 73735)) (node (lf 12550856883) (lf 8634058111277509328950) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603593) (lf 1130514566540247052) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 6272559594774731063308) (lf 3318163) (lf 3318163))) (node (node (lf 5570207763) (lf 7896071238244798824472) (lf 5570207763) (lf 5570207763)) (node (lf 1564735) (lf 136351925076026) (lf 1564735) (lf 1564735)) (node (lf 15101321433) (lf 138001460477988) (lf 15101321433) (lf 15101321433)) (node (lf 3244337) (lf 882786895388868628) (lf 3244337) (lf 3244337))) (node (node (lf 10404369013426501148682) (lf 100067101294636) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 40136939708425) (lf 136352864600136) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098538) (lf 138001863196740) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359083) (lf 1071961172301299748) (lf 3359083) (lf 3359083))) (node (node (lf 90068884532267569981440010) (lf 8043645206227906461748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843385361) (lf 8855473108646722584676) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023651) (lf 909809593067159560) (lf 2023651) (lf 2023651)) (node (lf 94567060373548) (lf 8191327254005001420868) (lf 94567060373548) (lf 94567060373548)))) (node (node (node (lf 1269899) (lf 1117018060974129252) (lf 1269899) (lf 1269899)) (node (lf 65424633159703) (lf 128655075131446) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287234073) (lf 134700107087892) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293453) (lf 765688905285812236) (lf 3293453) (lf 3293453))) (node (node (lf 46732801155093) (lf 963853888913047576) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015844192430) (lf 1116998268757901376) (lf 105015844192430) (lf 105015844192430)) (node (lf 6913024035) (lf 16844718118) (lf 6913024035) (lf 6913024035)) (node (lf 3277119) (lf 999880487445512212) (lf 3277119) (lf 3277119))) (node (node (lf 2080595991) (lf 109962706092076) (lf 2080595991) (lf 2080595991)) (node (lf 12175328513094792527882) (lf 15033172052) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177957) (lf 138004682096710) (lf 16175177957) (lf 16175177957)) (node (lf 3391859) (lf 972881979022753830) (lf 3391859) (lf 3391859))) (node (node (lf 24741897609229) (lf 119858847760436) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085524113) (lf 134700106678280) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798679) (lf 111055640772616) (lf 7986798679) (lf 7986798679)) (lf 1035926879402246196)))) (node (node (node (node (lf 1335429) (lf 12483354682) (lf 1335429) (lf 1335429)) (node (lf 4228243495) (lf 8486367065097252634678) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 134703730999304) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056411) (lf 882809985133166600) (lf 2056411) (lf 2056411))) (node (node (lf 385055) (lf 8264916047727113371672) (lf 385055) (lf 385055)) (node (lf 2039989) (lf 1035930175722389562) (lf 2039989) (lf 2039989)) (node (lf 1126021967331868874) (lf 1130517865746268182) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522841) (lf 8781559983183671934988) (lf 3522841) (lf 3522841))) (node (node (lf 963853893275631750) (lf 9150593950447406153752) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 15235326147) (lf 8486529200181396406336) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780391) (lf 1130514568553513002) (lf 65428391780391) (lf 65428391780391)) (node (lf 3260747) (lf 7969759134248457289750) (lf 3260747) (lf 3260747))) (node (node (lf 6644097059) (lf 8855419034664868462636) (lf 6644097059) (lf 6644097059)) (node (lf 129756332376260) (lf 8855464093750886432854) (lf 129756332376260) (lf 129756332376260)) (node (lf 8855513644349823500462) (lf 76968364179464) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 125353386082315) (lf 8781623050071129653290) (lf 125353386082315) (lf 125353386082315)))) (node (node (node (lf 2483101701) (lf 123154362794068) (lf 2483101701) (lf 2483101701)) (node (lf 11216124835161333661712) (lf 1053942375477051446) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 119311441748119) (lf 134699569954828) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248952513) (lf 936859778536783880) (lf 17248952513) (lf 17248952513))) (node (node (lf 3288473613) (lf 7379535382582227583000) (lf 3288473613) (lf 3288473613)) (node (lf 9224227824150619963546) (lf 8855446063959214129210) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025195727) (lf 1130514567479771162) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162411) (lf 81367081992212) (lf 3162411) (lf 3162411))) (node (node (lf 1253527) (lf 7896017206044386557996) (lf 1253527) (lf 1253527)) (node (lf 56630151028807) (lf 117661166649416) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175112393) (lf 138003608223792) (lf 16175112393) (lf 16175112393)) (node (lf 3342687) (lf 8191327228716233981974) (lf 3342687) (lf 3342687))) (node (node (lf 56628540203047) (lf 7896026217641687826484) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027448523) (lf 128657491050586) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 81368558239752) (lf 974947) (lf 974947)) (node (lf 1026904286984699928) (lf 7969876249829001691198) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 1237127) (lf 14362402902) (lf 1237127) (lf 1237127)) (node (lf 12550824083) (lf 8412724203990356328502) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 1130525561656688652) (lf 66526963769431) (lf 66526963769431)) (node (lf 3482023) (lf 666609715362562060) (lf 3482023) (lf 3482023))) (node (node (lf 10134659219) (lf 8486367048604578218008) (lf 10134659219) (lf 10134659219)) (node (lf 35738356211743) (lf 8486403099391829803072) (lf 35738356211743) (lf 35738356211743)) (node (lf 141302345441489) (lf 134703730999332) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424565) (lf 972858889278455828) (lf 3424565) (lf 3424565))) (node (node (lf 14698373275) (lf 8486340038001930223660) (lf 14698373275) (lf 14698373275)) (node (lf 48933703852101) (lf 1035945568885194836) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962059) (lf 1130522266879852612) (lf 131407411962059) (lf 131407411962059)) (node (lf 3162479) (lf 1071964470836232228) (lf 3162479) (lf 3162479))) (node (node (lf 129205167038635) (lf 109963242962996) (lf 129205167038635) (lf 129205167038635)) (node (lf 101553901350691461298454544) (lf 131956697071716) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056403) (lf 1071939182068416520) (lf 2056403) (lf 2056403)) (node (lf 1026915282100977708) (lf 999910174259494982) (lf 1026915282100977708) (lf 1026915282100977708)))) (node (node (node (lf 9887652990688889487364) (lf 15436144742) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388631) (lf 7379562422871689527354) (lf 12282388631) (lf 12282388631)) (node (lf 123709622509769) (lf 1130517865612050452) (lf 123709622509769) (lf 123709622509769)) (node (lf 3244303) (lf 999876089398738956) (lf 3244303) (lf 3244303))) (node (node (lf 10268876933) (lf 1053925882802634776) (lf 10268876933) (lf 10268876933)) (node (lf 175926223028272) (lf 8634040102376557953088) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 16844898342) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 7969930269934786052116) (lf 3440961) (lf 3440961))) (node (node (lf 6375596055) (lf 1026915279752036396) (lf 6375596055) (lf 6375596055)) (node (lf 14698504387) (lf 1117018059967332436) (lf 14698504387) (lf 14698504387)) (node (lf 15906676909) (lf 1130522267282505802) (lf 15906676909) (lf 15906676909)) (node (lf 3408249) (lf 972885277557686310) (lf 3408249) (lf 3408249))) (node (node (lf 1351104630041640972) (lf 128654940913716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107603027) (lf 134700509380616) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 130849265991688) (lf 16712130775) (lf 16712130775)) (lf 12080734260))))) (node (node (node (node (node (lf 548869) (lf 963870384875814966) (lf 548869) (lf 548869)) (node (lf 1062952877763674252) (lf 7896044233139708969014) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839151123) (lf 16844636168) (lf 5839151123) (lf 5839151123)) (node (lf 1117028512710705334) (lf 936842186350477320) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1187981) (lf 15704612970) (lf 1187981) (lf 1187981)) (node (lf 12282405017) (lf 8633941019886220738618) (lf 12282405017) (lf 12282405017)) (node (lf 1008925627905540248) (lf 137998775926806) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195157) (lf 972854491231944716) (lf 3195157) (lf 3195157))) (node (node (lf 30238247673875) (lf 8265105198911463276568) (lf 30238247673875) (lf 30238247673875)) (node (lf 1581247) (lf 8412697187890150195264) (lf 1581247) (lf 1581247)) (node (lf 15772442819) (lf 134704670638118) (lf 15772442819) (lf 15772442819)) (node (lf 3195205) (lf 7674539171474529533974) (lf 3195205) (lf 3195205))) (node (node (lf 1581201) (lf 11543412780) (lf 1581201) (lf 1581201)) (node (lf 8634058124478159274122) (lf 1080992560946430036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076833871) (lf 1103503968455868496) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539321) (lf 122052099489830) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597575) (lf 1116998269764829248) (lf 1597575) (lf 1597575)) (node (lf 16040583343) (lf 8265042165009354391606) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 138003205521416) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105589) (lf 107756837699592) (lf 2105589) (lf 2105589))) (node (node (lf 1187975) (lf 9150359763266782461976) (lf 1187975) (lf 1187975)) (node (lf 1116998272919437464) (lf 8412679170193105797178) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 745557) (lf 134700509462554) (lf 745557) (lf 745557)) (node (lf 3293467) (lf 675621311187435540) (lf 3293467) (lf 3293467))) (node (node (lf 13745439023113) (lf 125354526933016) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042021443) (lf 126456722931776) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400238163494748198) (lf 134702925594672) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3244369) (lf 882787995034877974) (lf 3244369) (lf 3244369))) (node (node (lf 55528357404707) (lf 9150593961442522431532) (lf 55528357404707) (lf 55528357404707)) (node (lf 1695823) (lf 131955757547606) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 909804095508938760) (lf 62129856716849) (lf 62129856716849)) (node (lf 810731504870522904) (lf 936856480001851440) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 2483200005) (lf 131950455947348) (lf 2483200005) (lf 2483200005)) (node (lf 3959873587) (lf 8265105215404137693238) (lf 3959873587) (lf 3959873587)) (node (lf 999917878962176150) (lf 1103486371706159116) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3195139) (lf 1071971067906097160) (lf 3195139) (lf 3195139))) (node (node (lf 1187981) (lf 8412553050711841521688) (lf 1187981) (lf 1187981)) (node (lf 12685107373) (lf 125356808634426) (lf 12685107373) (lf 12685107373)) (node (lf 123160269373646) (lf 16441983012) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326251) (lf 999880487445250068) (lf 3326251) (lf 3326251))) (node (node (lf 14563877013) (lf 7896026213243641315372) (lf 14563877013) (lf 14563877013)) (node (lf 98531217785703672605851654) (lf 8634103157169387765832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040049) (lf 1130514569895690302) (lf 2040049) (lf 2040049)) (node (lf 3391845) (lf 93461307244580) (lf 3391845) (lf 3391845))) (node (node (lf 88859811120685952352403462) (lf 8855256909476329340980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 126458870415456) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 1071938082556772360) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1080947480969019403) (lf 7969930293024530235454) (lf 1080947480969019403) (lf 1080947480969019403)))) (node (node (node (lf 9740205138888510980100) (lf 14630838362) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1387137825643986964) (lf 123157516910646) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287332425) (lf 134700106825748) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211529) (lf 8781316788803793485836) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 900803493995544600) (lf 12013756563) (lf 12013756563)) (node (lf 106115691405487) (lf 963875879145603136) (lf 106115691405487) (lf 106115691405487)) (node (lf 1859683) (lf 134705073340452) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 882786895523250196) (lf 3408183) (lf 3408183))) (node (node (lf 1548443) (lf 864785692092792876) (lf 1548443) (lf 1548443)) (node (lf 12101460473106039078920) (lf 1053962166686400596) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 9224444023324234498218) (lf 138002265882694) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3375473) (lf 93463186325542) (lf 3375473) (lf 3375473))) (node (node (lf 8633859947400709554314) (lf 12080283700) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573321) (lf 131956831289446) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224480056518695862450) (lf 107756703219720) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 11543085063) (lf 1071975465952673862) (lf 11543085063) (lf 11543085063))))) (node (node (node (node (lf 286739) (lf 1116992772206690358) (lf 286739) (lf 286739)) (node (lf 3288719403) (lf 8855274924974350483510) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 16844718088) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161176) (lf 107756703318024) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1417357) (lf 16643981323) (lf 1417357) (lf 1417357)) (node (lf 16711688375) (lf 8486403096093294919738) (lf 16711688375) (lf 16711688375)) (node (lf 1117015867454455960) (lf 1130507970141470742) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3211543) (lf 7969876222341210996748) (lf 3211543) (lf 3211543))) (node (node (lf 47832447000599) (lf 9150548914451132366872) (lf 47832447000599) (lf 47832447000599)) (node (lf 1597507) (lf 119859653066816) (lf 1597507) (lf 1597507)) (node (lf 195719848542244) (lf 134706147213350) (lf 195719848542244) (lf 195719848542244)) (node (lf 3293511) (lf 936831191234150422) (lf 3293511) (lf 3293511))) (node (node (lf 123158188458128) (lf 8634040091381441675308) (lf 123158188458128) (lf 123158188458128)) (node (lf 15906463941) (lf 16107044948) (lf 15906463941) (lf 15906463941)) (node (lf 13503516619794991923246) (lf 1130534362850115672) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3383707) (lf 999913472794427430) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 1008916276754251848) (lf 1335443) (lf 1335443)) (node (lf 62126769446957) (lf 9150485880549023481910) (lf 62126769446957) (lf 62126769446957)) (node (lf 65427317907527) (lf 138004682096648) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007229) (lf 999906875724562440) (lf 2007229) (lf 2007229))) (node (node (lf 1695883) (lf 7896017195049270280216) (lf 1695883) (lf 1695883)) (node (lf 1414164371814629402) (lf 117660227125306) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909938767) (lf 1130496975293464602) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309861) (lf 7674521155976508391444) (lf 3309861) (lf 3309861))) (node (node (lf 1261056275853262868) (lf 8855491081263790243864) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11953940559313576148996) (lf 963880277192114248) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504023753) (lf 16844898352) (lf 15504023753) (lf 15504023753)) (node (lf 3539285) (lf 909809593067552790) (lf 3539285) (lf 3539285))) (node (node (lf 55528357404677) (lf 126455380754476) (lf 55528357404677) (lf 55528357404677)) (node (lf 7449747535) (lf 8634103167064992415834) (lf 7449747535) (lf 7449747535)) (node (lf 16175194349) (lf 1071933684510195720) (lf 16175194349) (lf 16175194349)) (node (lf 864774700399067160) (lf 122052099489840) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 13221666949) (lf 981902375571374166) (lf 13221666949) (lf 13221666949)) (node (lf 12550840499) (lf 117659958689846) (lf 12550840499) (lf 12550840499)) (node (lf 1108007568553951382) (lf 134699570216972) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260675) (lf 5682263784414951669772) (lf 3260675) (lf 3260675))) (node (node (lf 1543675923) (lf 102264782405656) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 8855491099955487916090) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018385) (lf 16442064932) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 765693305211404308) (lf 3522861) (lf 3522861))) (node (node (lf 50031738707987) (lf 8486322023603420708908) (lf 50031738707987) (lf 50031738707987)) (node (lf 1646665) (lf 8855491107652069310536) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 1103512763341062206) (lf 1925227) (lf 1925227)) (node (lf 3539301) (lf 972870983906312228) (lf 3539301) (lf 3539301))) (node (node (lf 90067113590792198824411146) (lf 102266661453876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843434569) (lf 131956428636256) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007251) (lf 82466593488904) (lf 2007251) (lf 2007251)) (node (lf 810742494416699403) (lf 999906875724578884) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 352267) (lf 1117015861950873696) (lf 352267) (lf 352267)) (node (lf 1499191) (lf 125356540198966) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 137998641790996) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178765) (lf 76970511859724) (lf 3178765) (lf 3178765))) (node (node (lf 46732801122323) (lf 8633977029991542095896) (lf 46732801122323) (lf 46732801122323)) (node (lf 105565935583414) (lf 1035933474257272896) (lf 105565935583414) (lf 105565935583414)) (node (lf 6778806307) (lf 134701583253542) (lf 6778806307) (lf 6778806307)) (node (lf 3440955) (lf 909808493555925012) (lf 3440955) (lf 3440955))) (node (node (lf 1548437) (lf 900814489111822380) (lf 1548437) (lf 1548437)) (node (lf 1663051) (lf 1053965465221333076) (lf 1663051) (lf 1663051)) (node (lf 15906726117) (lf 138003205521478) (lf 15906726117) (lf 15906726117)) (node (lf 3482023) (lf 4698013734) (lf 3482023) (lf 3482023))) (node (node (lf 1417261) (lf 8265123228703135580212) (lf 1417261) (lf 1417261)) (node (lf 16175079633) (lf 136355548954736) (lf 16175079633) (lf 16175079633)) (node (lf 8121147495) (lf 3221536776) (lf 8121147495) (lf 8121147495)) (node (lf 98961684070411) (lf 8781623070961850581072) (lf 98961684070411) (lf 98961684070411))))) (node (node (node (node (lf 1106053) (lf 1026922976333217803) (lf 1106053) (lf 1106053)) (node (lf 3154468903) (lf 7896071254737473241142) (lf 3154468903) (lf 3154468903)) (node (lf 5704933397) (lf 138001863180296) (lf 5704933397) (lf 5704933397)) (node (lf 17249018073) (lf 118753161773064) (lf 17249018073) (lf 17249018073))) (node (node (lf 647185) (lf 7379472332187444281368) (lf 647185) (lf 647185)) (node (lf 1581237) (lf 963872580610719802) (lf 1581237) (lf 1581237)) (node (lf 6107521051) (lf 137998776188950) (lf 6107521051) (lf 6107521051)) (node (lf 3326231) (lf 999876089399001100) (lf 3326231) (lf 3326231))) (node (node (lf 84023517546408279781031942) (lf 9150566928849641881624) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033746499) (lf 8855446067257749012544) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260036) (lf 1130507971483648042) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162443) (lf 936831191234166806) (lf 3162443) (lf 3162443))) (node (node (lf 3422855203) (lf 8265123224305089069100) (lf 3422855203) (lf 3422855203)) (node (lf 14027366541) (lf 123159664394326) (lf 14027366541) (lf 14027366541)) (node (lf 131407411994799) (lf 675616911396012040) (lf 131407411994799) (lf 131407411994799)) (node (lf 109960223064075) (lf 7969849217236121141290) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 1089541) (lf 13422878792) (lf 1089541) (lf 1089541)) (node (lf 11216124826914795126800) (lf 1008906378532257846) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151174) (lf 1130488178260787212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249018081) (lf 118753161953288) (lf 17249018081) (lf 17249018081))) (node (node (lf 927837190414745734) (lf 8412535036313332006936) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 105015911211163) (lf 119859250413626) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393488019486) (lf 1103489671180615706) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260711) (lf 936830091722522644) (lf 3260711) (lf 3260711))) (node (node (lf 10268893333) (lf 136349643374616) (lf 10268893333) (lf 10268893333)) (node (lf 15369543813) (lf 8265105225299742343240) (lf 15369543813) (lf 15369543813)) (node (lf 16711999689) (lf 134704670638128) (lf 16711999689) (lf 16711999689)) (node (lf 3244383) (lf 7969903249436533407766) (lf 3244383) (lf 3244383))) (node (node (lf 10773348923200854310916) (lf 131952938975276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6375989319) (lf 126458467762266) (lf 6375989319) (lf 6375989319)) (node (lf 16175177937) (lf 765693303332175880) (lf 16175177937) (lf 16175177937)) (node (lf 963853892201398296) (lf 1071975465952673840) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 188423) (lf 1035945568885194763) (lf 188423) (lf 188423)) (node (lf 12282388643) (lf 8855419040162426601526) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 1103496267310956556) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326211) (lf 666609713886167052) (lf 3326211) (lf 3326211))) (node (node (lf 1812127763) (lf 8043645190834743672856) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244535) (lf 900825484228100160) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345490641) (lf 138001863180324) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309873) (lf 81368558469140) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957989897410068490) (lf 7379535393577343860780) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933703852103) (lf 981902372551442516) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630361895557480490) (lf 1103496271069052996) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391851) (lf 107756837699620) (lf 3391851) (lf 3391851))) (node (node (lf 102816082665643) (lf 8265006135112823734324) (lf 102816082665643) (lf 102816082665643)) (node (lf 12396644407632502259728) (lf 126459138850916) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023635) (lf 936831191234035720) (lf 2023635) (lf 2023635)) (node (lf 94563637493771) (lf 8781623064364780814404) (lf 94563637493771) (lf 94563637493771)))) (node (node (node (lf 1400971) (lf 15301640203) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578662) (lf 9150666024534118629430) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769369) (lf 137998641971220) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 76970511876108) (lf 3326221) (lf 3326221))) (node (node (lf 10182981044251920580612) (lf 1008889885857841176) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1581121) (lf 12885590080) (lf 1581121) (lf 1581121)) (node (lf 7181459523) (lf 138001460477990) (lf 7181459523) (lf 7181459523)) (node (lf 3350935) (lf 1071938082557181972) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 963864884029325356) (lf 4228112411) (lf 4228112411)) (node (lf 99740291233317385788735498) (lf 1035953265466703956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974509) (lf 1103496271471706186) (lf 1974509) (lf 1974509)) (node (lf 3424627) (lf 1071961172301299750) (lf 3424627) (lf 3424627))) (node (node (lf 26941055082509) (lf 123157382692916) (lf 26941055082509) (lf 26941055082509)) (node (lf 8855446076609906933904) (lf 137998641561608) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7986798647) (lf 114354578309128) (lf 7986798647) (lf 7986798647)) (lf 1116991672695062580)))) (node (node (node (node (lf 1597573) (lf 12482723851) (lf 1597573) (lf 1597573)) (node (lf 7449468967) (lf 8633941017687197483062) (lf 7449468967) (lf 7449468967)) (node (lf 5704818709) (lf 138002265882632) (lf 5704818709) (lf 5704818709)) (node (lf 2056379) (lf 104458302767112) (lf 2056379) (lf 2056379))) (node (node (lf 647199) (lf 8412490000317058220056) (lf 647199) (lf 647199)) (node (lf 16711590041) (lf 1053944574500307002) (lf 16711590041) (lf 16711590041)) (node (lf 1126021967331868826) (lf 1103500666028621846) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162395) (lf 7969930265536739541004) (lf 3162395) (lf 3162395))) (node (node (lf 7896026202252887867526) (lf 123155503644696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15235375299) (lf 8634103152771341254720) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 1130517867088445482) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293515) (lf 82468070096918) (lf 3293515) (lf 3293515))) (node (node (lf 3422904355) (lf 9150566939844758159404) (lf 3422904355) (lf 3422904355)) (node (lf 114362766885004) (lf 8634112172065223917654) (lf 114362766885004) (lf 114362766885004)) (node (lf 1080995317913600174) (lf 765688905285599240) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 128651921014795) (lf 104458302767152) (lf 128651921014795) (lf 128651921014795)))) (node (node (node (lf 4630585349) (lf 125351037141003) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 1080963973643927606) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 137998104838156) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248821441) (lf 972888576092618760) (lf 17248821441) (lf 17248821441))) (node (node (lf 5435957261) (lf 837753099212242968) (lf 5435957261) (lf 5435957261)) (node (lf 9224218816401005428890) (lf 9150593969139103825978) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025162959) (lf 1130517866014703642) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195179) (lf 882786895388786708) (lf 3195179) (lf 3195179))) (node (node (lf 14563877015) (lf 98967589650476) (lf 14563877015) (lf 14563877015)) (node (lf 56630687899719) (lf 9150566955237920948296) (lf 56630687899719) (lf 56630687899719)) (node (lf 1974501) (lf 134706147213360) (lf 1974501) (lf 1974501)) (node (lf 3440993) (lf 8781623039076013375510) (lf 3440993) (lf 3440993))) (node (node (lf 10846928735012479320070) (lf 8043600170231632674868) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966989007) (lf 9150666044325327929434) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 909808493555515400) (lf 974899) (lf 974899)) (node (lf 1026904284635267083) (lf 936853181466984510) (lf 1026904284635267083) (lf 1026904284635267083)))) (node (node (node (lf 40133852209157) (lf 1035947770123173978) (lf 40133852209157) (lf 40133852209157)) (node (lf 1482805) (lf 8486511180285328752694) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 1130534357749841932) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 7453151215494289850380) (lf 3514795) (lf 3514795))) (node (node (lf 10403094675) (lf 8633941001194523066392) (lf 10403094675) (lf 10403094675)) (node (lf 34638576148511) (lf 8633977051981774651456) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272273) (lf 138002265882660) (lf 15101272273) (lf 15101272273)) (node (lf 3473717) (lf 999880487445331988) (lf 3473717) (lf 3473717))) (node (node (lf 120409073868947) (lf 8633913990591875072044) (lf 120409073868947) (lf 120409073868947)) (node (lf 44535120437257) (lf 1053959967663112276) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962027) (lf 1130525565414785092) (lf 131407411962027) (lf 131407411962027)) (node (lf 3244399) (lf 114354578571300) (lf 3244399) (lf 3244399))) (node (node (lf 102816082649251) (lf 963869282075836468) (lf 102816082649251) (lf 102816082649251)) (node (lf 12396716473473078722576) (lf 136354743648356) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056371) (lf 84667093172232) (lf 2056371) (lf 2056371)) (node (lf 1053936879865249836) (lf 972891874627551302) (lf 1053936879865249836) (lf 1053936879865249836)))) (node (node (node (lf 1206973497100812292) (lf 15435874315) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12819292311) (lf 864793388674187322) (lf 12819292311) (lf 12819292311)) (node (lf 136904298930391) (lf 1103512760522489876) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260687) (lf 7674611223571009454092) (lf 3260687) (lf 3260687))) (node (node (lf 12147957909) (lf 1080947480969510936) (lf 12147957909) (lf 12147957909)) (node (lf 175926223028272) (lf 8855401031261475225664) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 134703730999334) (lf 15369789603) (lf 15369789603)) (node (lf 3473729) (lf 8191291198819703324692) (lf 3473729) (lf 3473729))) (node (node (lf 6375858207) (lf 1035922479140995116) (lf 6375858207) (lf 6375858207)) (node (lf 15772246211) (lf 15301640276) (lf 15772246211) (lf 15772246211)) (node (lf 1941677) (lf 1130525565817438282) (lf 1941677) (lf 1941677)) (node (lf 3424633) (lf 1071964470836232230) (lf 3424633) (lf 3424633))) (node (node (lf 130303739125901) (lf 9150666023434607001652) (lf 130303739125901) (lf 130303739125901)) (node (lf 5704933443) (lf 137999044263944) (lf 5704933443) (lf 5704933443)) (node (lf 16712130743) (lf 93461709930504) (lf 16712130743) (lf 16712130743)) (lf 900819990092513334))))))
set_option maxRecDepth 524288 in
private def p29530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x422c1d785a717c22ed456581cd046e1b4432286790d62028c328814d1959422e30e8d051ad619441dc86b90caa1c3c1a3834b062e108c6bc83c3099541860e0876d832207b2328c1990381024604d90612116194467a90811a2a066482b8cb30122087c02c861d181e030c69a90071a7a1db432486b321691db68558719071a42a2328d08b0126418404d8cf5043e016464690811a2a066460781650eda32cc0df80d70d6e19443498111024e05b4637508ba0c201cc67a809b2166420468a904f016a429484590aea14b066410f8059214a42d60e0851f1a5d429682b8cb32156087c02c861d0d6a1ae432686550cfa1c3c05181791a7a401c8528d34a167187c30d806d00de32cc68a904b044642c601781eca15f42ac10f8059014619f432686b50eda42b602c861f0c3606fc3a881911a2a088c0f6476d8c3e09bc3b6508b82ca422a830d061214f187c3b650618136429c69a8cf520e6417468a8199043e016413781bf0d6e194434986b50c9a19f4622806b2156418405180bb181d42ae1dc8d2ea15334c46978551062e12641bb50618c3a418482b8cb302f2401c69e50a799ea41cc82e8d150332087c02c826f037e1adc32886930d6a193433e8c4500d602fc1d780a320c2415c6598179214e34f282bc07520ad429e03583af0d72195438786b30c921c6485283c31a6234bc2a8831706e942961d780590c3a131c26584d5084634e469783570a3e0d2a830c26f19ea016430f8c8d21160a44145817d20960bc469e80cd01be41840548c6f0846063c08a84d5025234e2851c0cd01ae412c65750a180c6000c08842398472028a84fc07d04664276338909b8f161b4a80fd01f014542663bc8690a12f1a4484ac7790cf9407e33f901f022108e634082390daf195436b509382ea05e46505091800e0d1a847c06d00de32ba846c0c50182308a843d087211207c4845ccb302ea3232844ccaf02ea3222843cc8502ea32a2346c7890d19266603180a313321992842c7630d49335e66b8c0306aa336a04dc09b2107189431182032103088c827507f8422016430f80a320aa19f417b864d05de1ad413781bea0fb1d4417b826f05dd196e32d86b0a0f705d408850798466408c0df50778f121ac283ac78b0d4141ce31286230415418630f861d0996418426250718f121c22837c3ab00b605e405186790cfa191432687230e1a0f5c2568344a0db1a84833c78b0cf5413e30f830705e13fe606e811a81374174692809b1a8207c4676497d8d261d8c35b46878222018c346865b8f1219921fac78b0d0d026e30e89a1060e187c177827f0c3e417469282ef0c3626cc4b2809b0cb625f4652904f05260a141488403137224fc45485f11ff2090c1fa877b0f1e1dca82ec61f0c3601dc82e4c5f9b160e3462f504fa0ce033406b904ea0d7401c6c5501d80f24072834c16518bd419e02b861f05de0bc4137820d022e3444832c695033206fc831c6550d71418605a818b05e11d5e3c68756a0bf1ae405186550d01415e30f861d20ad417611181e8a0b7401c6c9409b813633140ba8ca520b3187c13f876d860e0bba04dc0990126058c0b28c8118be010403e86710c921b4c04e80930c3e026c17882f7046635023a8c199037d026e04e809b0c3e187405680b5044641646888d251b26066426584c70846062c177826f037e1adc32886930ea233140b080cd01c2037c6528c81022a04a426a8d8e8ea305d413f8ca48cb7187c30e865b05de1d4405680b5041a088c6888d411a4a0164037876d20b2364c0c584c6a0b3187c30e817d02f23294662905781c205823b6c2f70c3a1db46c590071b26198c82a80c1185d415611990538146414636889998f1219e23b6c0c504661b44322867901460eac6ba47518cb6187c17a4663876e35d232dc5410cb5197632e876c8cb726e432d85ef20a1196e32d853f136d196e4cc84510c161dfc32d876b0ef6198c2a185a90ea2414629889ae8ea31d444ba861b136613c42918359185d26662a089991371413e8258cc4a09b129c4cf499984fe2662825c61f0c3a412603a8160933332946c7861b0bba174c4d9899912ea14bc4d784f10bde18343bd86630ea2148c214844b132926666c7846d130d25f630e8999094e25f2374c22705e1198633086e8a06740cc375465f8cbe1e12823c087074941162f7860aa05740ac375504384864106307903f84ca40f63be86db8f1a1b6a81dc77f0cb61bf417c503985a218ca21bc5f5067e10da37cc6630df140de33186f905f540d617d82790df21b963c786e4a0671e3c36c503184820992817c10f04f11dde3bb85c6a05b043c097469b8cbe1a6a815c78f0ef51cc63c78730a053187c15d82bd04b6079a36ec7810db9409e1188300a04b15c41c0839c9d1f3a3c0fb8fa8a0471ac43c486d0857f187c16382bea043187c15f501f8ec61a4a80ec3c3070d406e30c90198292123a80bc3c7016d405626c83bf07ed404e30d861f15a140461eb900f8e1211363c48722888f11342eb8446a01b138c319500b89ae18ca804cc1f093230aa803c4d9200b0efc26350038afe17742e7900185a618ca7ffc2cd0c653ff6306850f1ff71df43a3c78d0e8d0fd627585c687cf0f9c1fa80b69ff317c4232860e9fef17cc3074ff58c1e16fc1314ff3845e16b27f8c24705ae0ab20fcc22f03f1) (ReplayFast.packedGroup 6 0x8b48518059042a064c28e8c1f05d243046b380c1038219541ac835b1af235f418386458196137c0c7451d8326026c0488235045a192428e86230c42187430d80790c8a147c2c188790b760f2c1de8c51070e01ac0fb803121a2412c86248798c4a188c82782230406346c0f889b68c8b02445f080790326174c2ed852d2146016404d82150c46187430d81c10d6219143328879183600f40318127025631dc6b7904f060e02a405a818f070e05b426f8c1786320e925f0c0c1017a42341c68bf290f3026c1dc86b10c8a1b44337809110f22f841c6838917e6305c03581f7008a02025f0c09b0122085431186210b76308c2d3823717c207bc82e8c0a90f31ac4322866f00f2187430d803d0caa0d641aa88791ab2413c18c80b5070d21e61c68389189a1d7e03581f70101192602c8215193232145fd8c97032603041dc851f038219541ac8355193a0e24649451d845a08d404d8091042a0c1c3af851d190e325c642851f03e242da28ec091046a08b4183875f00de187c177826f0136015c43c907301360244116861f060e0bbc13782350ebe015c0e4806f042a06643a886b30c921afc0e881f103e630ec66d8c0302ca0ee406090870a3921e603782151a0206643a886b30c921afc86781d08ebf41f466680570c3e0bbc137809b042a187430d85db0ba601e429690b5016a088c1c38cf11a3600c41dc851f20962c9443c81c521121ad4326867d0ebe028c118858aa16b187c178507d8c3e322411182f0999b420468e422d860e41f485c8ccd0332026c2a8805900e2024410a861f0c360bbc13787510d66192435f81d1045a2ca283ec09b199a154485a90b9076a01c404882150a3a05d483e81f103e632a40b28c3aa0fb066402c861f03a21af435f86450c921b44359907d0465428e30f82a105220bba28ec19900b2085430f861b20fe028c0f8867d0c9a1ad432887510a3a09bc13882ef05460a5c4fe8bed04c6420e81e860c999b026c048823500e20ed485c90b52106436485f905d2146016410a861f209e0c1c05a82ef04de436c0b28c4103ee333286dc0710c3a422465780a30cf619f4324864d0d421a440a981170932108c2658d22a1b341740608c0aa17f417486c90bf2111436683f8193199942fe82e904b01be31ac02c82150c3e186c183816505de3104137804100fa19bc33886450c921ac436981c5046e160c4d950b5813608d404890b52102322285ac6250c46186c0e48551190a080c85a50bd8076018a85cc09b0122420467885510c4a188c30d8203199242d60f889b2a07f40fc30642358c3e42d411a42e99a02147c6b3423585d2415c04d8091042a188c310908f217242f486282351a02429467e83b921a641cc2c190bf0b760e341c48c3f19f207cc022823721af427404050d58f1619c285fc61f0c3a2f0456981cd029a414e8298236a0e70244869809b20e642fa869c0c5017a34141c68c3ea17f026c048821521a608dc3688645217d434e0f88cc8a0e7186c2d38d05071a41cc61f81f3136508d604d905705d242f486290b9211e08d2867c1f119bd08d604d851f0332016404882150c3e359c86790d103a21af435f86450c921b44359875104de0bbc17b82350466169c05e8c519ad60e3462850d18136147c048861f0c3a161c2c190d3071a41cc62889a112ca02f486850d38122188c310861f0c3a16ec6b58bc115a60314868c14d20fd433e04d851f012207c466d50cd84de1d4285ed05705d2026c85e90c5995a147c65d50bf8d7a07440ca8cc8a17b026c85c8551092e187430d8bbca1730ba404d8cf10a3e346a85bc06f00b2066432890a983a21acc84ac78b0d7d2f8e84a86b490c7016432842e98bb6174c29682e910c6186c86481cd17c5218e854808f10c542a62e985db0a5a26ba431c091013618748618863075e0eec1dc8d6b18b3401c6b94863a0e60ba42e985db0a5a415c048809b10c642a44d781f318a231641ac8bf290c7429482b82150c3a401c862806f187e30dc62e90bd0ca10ba685285d30bb614b482b809b0122085430e90b719e232bc68d8c0b0772030485c8c41218e0d641ad83551a3e348468c83891a3a032c80382e9217e348c24c886285d3415c02e8625027e137c0c782e91ff205ca865c6790f1219ba85cd0b71816346c85c835906aa347c1cb8d18a193187c56650c78072195403381c10cca004c3228709068d43160f989aea187030405e8bf2a1830ed41dc8d66a1231c4432cc0a30cb21a0a32ac6b10d72191432a86650e1e424285cd0b7214a174c2ed852d20ae026c048821519e2346c60583b9018242e41c68d1d062e0d1c384870f0c8a195433286b900ce00140e050bfa0ae32bc847805d0c3e0bd405b826f077e071469190bd8d6a05e432690bb8cfa028a85cc6230c4216ec56550b78c3e42d61118bb584fe0bd2565d08d042a187c30e908f195e346c68f8c0b0772169c5da8acb029a42ce05186790cfa191432686650e1a42468488066a15f1de438650ab8d721cec38750a980de42942e985db0a5a085431186210b76422c85486510d621ad4322864d0da219f45f085a71ad632fc6c483b902f2028a5f0c61f0c362f8456581cd046d42a603782150c3e186c6828cad1a1a0ebc2d3817917c22b2c05181cd0d021b5c11b50a580b2016c67e508b80de085430f861d0c36)) (q (ReplayFast.packedGroup 6 0x12640a6806d00aa0edc89483cb01960f048968d1d223e01e405d8039016e01fc10690caa2530edc24c806d0c3a188c30d8cdf00f20f141c38033061e0c641d29129018e44ac05b82251a3d337e02a8d790186337a896c3c1217b186c11290bca25701b4837c0c306b241ba894c61b0c3e083410981ed1a29337e1ac8d01043a337c88bc0a3007a445a893c2ab156d44966c984311949448e2ee85d3089e18746448d2308622e52890cc5d071a3622884cd4d1a96312424c9108a23f348c6208d1f09320e3468e46838d06028a88ec7790c95446e34a8d170436354288cc0a3222f19e43c4866500cd44560938112a22715441bb469584321a52888c03f06aa019a887c3871a39443639183d886e3086415580110026055c1b881d4a167015485950c1a18235d41d88d80a21719e40515109871a351a883d0a10426345a882d0510145440e8478caf2203066482f5051a0a208ea87fc3b71a8943f687e821f044233da87ecd11043a354287dc51f0ca1417e82f81c0a1f30714811823aa1ef137c80d47758f1a1dd42e34c8399061ae287ac61d0c3e439416b8ab6a1e7187458750eb80aa43aa170c2ab05c143c65a586d4a1df015403450ed8846133426250eb807a018a874c03900f9439e28c85a2a14308641078d28987f00e401d8c3f02d231a234ac2211a491a1e02a86950e761ae40df800f000a1a1a34ac0550cd61a5485046638776198a5f1cbe30389439630e8a5a8deb1d8c37a50e39a5209cc6465067802a028c83386468d8b1cec36250dfa1be3312870c05d087e047286fc2ab1a491c4637b8710a197432c05150dd8cf6028a86dc2ab20db028c8368150889b0f5c2268678a1b334541558d28a1a7318c18050a980aa02ec03e8065206f2d2c339501380de073a376c78d0dd919de39486f70ced320e39d867498c71dfc37e46598cb21ca24e2c73b0ca5197e32f872c8dd740dc375477f8f021dfa443c68101451f8e65a9057191d1cae3c6872a8edb090c13241cb83961db43128623138a0594105476da10232d4443876d05ee1be637c90128edb420465a88870fc60a8414b876d0162186c65689fd126229d41398c83023603746314a0da00e32fa3f1c61b0c3e1f8a443ccb3210232d410981cb04de32b41428291110e0724809861b13fa24c412182b30dd61e3c36c90df04c9221e02c8caf211e066485487508edb1db465647e38df22a1a3b6c1cb0fc61db414582a1110d1f8e31286230c3601dc03982070fc5221e30d8a75210232d40e586250c46186c30f82731366220c641811b005e07b4101476d8eda404a412c08f04151db68408a0d00ba32b46598cb503961db40608bfe8edb1be413780590426186c41282db110e1db435c86b10e761e2434086d1046e169486988850145434e30d83a7016e167c0658cc5075e32fa3b6c0590c36187c3b6482580b2186c30f882504661b543bc86b50edb1d440df876d195d28366568cb50bbe174c30d861f19060a0c13986f91419271630d89b28df3186c37c82d716511be630d8a7486270be437c86ea8397072c80942b1a07a098a125c5a50b35072e84082b11a520c4c1588cb503de30dc68b81cb04961bac3c786d903e22714853c24304c50c4e158831304de429c0f78c371a2e33540fa90d2986f01d430d861f186d0c4e13782b10c3e32d486382f4856307bc30d861f21b60ac413782d7110e220c5948313195e07ac0178cad04e60a8408d8c828627186c44381ef0c3e415c1898c3783d600bc8254313991209cc67842b1a1b60b540f7861b0c3e221c86c9057195e0c4c0c881ea84970ac416a90db0566092c123831320ae4362189c1ef0c3a1884311861b0c3e32bc03b81eb03d200cc05a820d044a0e1c6548cad1966331465e81f700b206fc03883b5186e1ae439d871f06ea0c4c65c8397197e16ec2d38beaa1b7436c86e4c6398c6437e07a8b8aa1bb32a40f88cb2a1b7186c86d82d71652187430d8bbd031612945e650dba0ae0b5486cc5df0ba6186c1418a7485630abc15882470486072c4e2c9c52102304a869c1651891271630e861f138a32d403a9057191e05840b280df189231c405d812721a2015403186650f121ac43a88cf6a1a300e401d8c4902d231c24e2c61f218e0bc430d828b052e2712863c227012142fe30d8227078242f62d9859ea01340245ff50b98c3641f285ac3c1016d428e107821119e142261e384c6a10f0c5c00a4bb58c3e2ed2840c09120ff089c827507d8b4614d42cf507380ba41ca11cc61b0b36168c2d283a7047141ce13f811a99af028c83386be8d7b1e2435e4ccd89a6112a649c0770446187c30d81e903da07bc0c8907e989b314401c807e98772f8c3a84be58ef21ad25f0cc8918d6302c5eac12702212d2e3bc86688c9b016485e451d8aa2340211ac0570146425c08b422d8c3a2d2a048c09b0c3e187430d8091042a08d4116851d1a02321c869807900ae33f41dc908119e201bc18382ef04de413c05a83870062412c656817501ae028c33e864d0d22045c5a5c4230862132c6864879818a028a324c78f0dd5147602c822d046a026c04882150c4618842ed85d30a5a192428e8cdf19b6300c5f083b90a3e21e42dd8ce30b4e0d645a586550a86152c0e081c517aa2f940ce82751ff921e66018cdb00b20e341c48c3b19ae431a28ec09b0122) (ReplayFast.packedGroup 6 0x66401f835500ce19943c486430d6200543a880d101ae09bc63e8c9d0272046a0a7c61d019208a41e184c70996108c03c861b070e0c641878081043205dc0368055014619e433e87890ef21c8c386814f19fa08a403c861d0c3603241e183870632131c18784cb0846020410c806d02ee015405186790f121c8c33e87790e1a053c33784cd18ba325c21f8c4d1ade0d8c1eb414f80aa053c1a2835b06aa35742698d588453032411490371ace03241149037075241ae30e9144a06f18741d883ab227908a611491489b1f01548944c5d82ee01b462e4d7d86b60d646be84d31af136162d383d89ac7001c0334d21899a0f72114c22901020864036817700aa125c6808c5f85d24402114c081043201b40bb8055014619ec3c586bf055608a46808d310332433c0e7422981020864036817700aa028c33e87790e1a19ec3c586bf0d4219e43c4872303920b54064861d0c360dc40a78c5118be132c263822908460d141a6835b0a3216642d984d51b09317e02a861d0c36314426584c708460d141a6835b0a32168c6c584d31b1d31461df83c71b15053e02a861d06b20d1487683d6810305dc064806d0c3a186c30f906b00f20f0c1c380330632053c67c912b03d607bc0408d751a5e35541d7803f18a2435c8a3408187720eac6b18c5f222200fc81b808099f3187468d83ab200e347a0a7c61d0786132c21180790c360e1c18c830f004e0b5402a814f225643f405186790cfa1e243bc86650e1a444467c8cdb19f933e602a8345069a0d5428f8cf8829f18741e184c7099a01e430d838706320c3c02a8d1b1a3234841aa87090e1a1e243bc87230cfa0f5c0518d1f041a053c34a506b8192187483590b3075e0ed489ed0071af1348602a861d0996131c211834506b60d6469050b3a0d6032489e90b32293125c6b34cdb80ee19f43bc86b50cf21e2436886650442015430d861f1a5e451c0f781eb005e06440df8cdb04de09cc8758c97024a046a8a3c2210c3a08dc2d39145a00e35aa859c077044201b40bb8055014619f43bc86b50e1a19e43c486650c36187c89f8d0105d207040e2819100260014137827303da0d340318c990162108c859513f80da0154051867d0ef21c3430e8317227e450405a84cb098e108c1a2835b06b2450e68484d31a09450603b867b0f16191c33c87890d52199403680550c36187c0f481ed03de00740178191199200f400a806303660344092825f020631a289fc31700ee0154051867d0ef21c3430e861b0c3e147c1a68423099602d40f6819120bd44de02a9136a27b0884036817700aa028c33e87790e1a34746788d1b00aa187418b851f069a44242118d1f077e132a835c0c920b218746c0913d075241aa89ec2d521fa05dc0368055014619e43c486651aea33b630e8ced06b60d646c78d8b077e134c2634ced80aa019c01e8ceca0b3447c8909058a27709cc3435121a242359c68d83a9225a35aa890c3b1075634748968d78a23f084c10e8cf4a0b30f1c0bb806d00aa186c051867d0ef21c3435a90591a36424e830822521cd418602a861b0c3e33f468d8077044a418282cc61d078e132c21184c700aa186c6af8317069a0d1428c835b06b2168c1128d219a3e134c6904d5f9a3a44b466f4c5d81ae125613982348193032424a911f1ae6357c8908c5d1a9a44ec82c9092a277364c686821b077201b402a8199226f147c82f4c5da24201b40bb82ab18b9448605d80c3224131766c9821b1ae60ee402a80a30cf21e243378d3d227236241c6913718b944e631086230c3e0f2c2d385bb15a542ce09281209abf032424a8d93223e35cc1dc806d1a46343410f851f216644e46a681771abd42ce24a80c11a79357e6af90b31ae5357e6b9835506b2357c1c48d88a273015430d861f00ee088c82e8d0d03da0bd417881ef043e064413782f7037e1ac43c486d1046634f289bc1f321d144d61ac91330b060f62899c35900aa0d2c25683d69aa3026c6a8511180aa35d48888d62a25f01543a840c980da015430e861b0192125488f8079078a44ac1c38d731a460c3c18c8d5f007e0d548978d89071a317405d814f041a34f468681f30332073c033913196961b020a7c079078a187430d8387004e053c2cf512f80da015406183ab225e08341138d4d02ee4462897c3ab0186186c2cf85a30b4a14641ec900f221d447e24a84971afd44261d48055062e4422887c05522130d641a350878ea21ac432a906f8f12146436890cb0b3533a602a8d0d043a445c6744c45818202ec622414f80f244ba064c14d029e41bc84380b1044e03246a65087a10e413c6a650cb8b4a08ea843c61b0c3e0aac0648d23004a00840f6506f829a01b402a908720de0f2c887820d044e08948848d1721fe34a405d803903e641fe865807ca0df421c036861d0c46186c83f8079078a0e1c1878319074a01ec887820d044e44248378d44a21f41fc1e290b8a0ff421c24c907f1a8d421e24c861d0c36187c155911f004a008401380b1016607b488740c980da1894311861b0c3e0aac6918077044a07a489581ed1a1a35fc0c8821d19d200f48438d8907820322843c05501860ea4051867b0f16191c8438d72a25f0fcc05b511f89320aac88f8d1b2256359a064c0b70192082a895c61f00ee186c11281ed006618741e28386a253146482f511f8556))) (q (q (ReplayFast.packedGroup 6 0x19f43c487790cca1c3435a90b30846132c114823d224a0174034423d8b4e08f2034c42300aa3444892806700d2001409281bf04de0482114c5d30bb614b430e8cf5089a3502064c13b06b2020430e861b0192089c2cf85a30a662d02064c13b0c3a03240bb913f0996131c21184cd0989032609d835900da015430d80c92142028c33c867b0cfa1e243c587790cca1a8438686b504520aac67b90cf0ea2019c034851904de001c09285a3068a02c4211810f0242323a064c0c9065a447c1088cf6865b032409d835900da015430d80a3047244ac11290e7225108e60368055014619f43bc86b50cf61e2c35086790f121b4433280810c3633c468b90cf00ce146400180050b32055c0df85a505ae08ea064cd291a2a44ac1129059019234f2114c08100da01548a1414f9a7a10c46464139862e04e209dc359079602043108623027616ec114814f02ee354411e85a7047234a211ec61d178108e602a8cf519be147c32a414f8276024409d8229029e0d640e48229010208e489c8cf6847301b402a80a30cf61e2c35086790f121994040814b219e019c28f80031aa2437c0ab4229a1fa08a404d414f8c46189430d80b5015e187c0a583cb06b204ec0a781e9041607bc0368055014619e43c486650e4608e411e83c9065a33b211ec35907220f642d39110829f174c2ed852d0c42188c2dd814f1a4908e667a8cd11a82064c89b413b816a0d6402a861b0c3e0f1c09d809d02f244fc6868d3d05e20bd417b826f0472421c6914239816a02bc30d861f03da07a40c881ef20f104ee1e380b500da015430f842f05ea09bc09d8d0d1a7a08440518c3b19d104ee09d81c90472428c10b8cf4847304ec05a861f085e0bd413782f105ee0f141ac806d00aa028c33e87790e1a1ad411e8239225e340211cc06d00aa028c33e87790e1a19ec3c5871901020c5c88483770a3208e40e69146847b02d402a8d31062e0d142188bb5191904ee30f80b5085e0bc417b83c5015e0d6403680550c3633540f681e9005e06440f78ce9027608446808cc9007a019c33286690f121de438486d5221208f4125c519049504ee059806d00aa34c46688317007a019c33287890e12190c1a28015084610c421280d1191a34e4637813b023933a630d80b5015e187c1ac82f105ee33540f481ef00aa028c33e87790d6a415466fc0b50c3e0bd413780af215a33d266ac0550c36345467882110146433c8378678885f0f1c1ac806d085e33a46a645458a922a32217c3c5016a0d6403680552296032467b8d2919aa084488b40c98b020d641e5808100da015430e861b223e337c05183170cf644a4064878b0a3210bc21287190b360ddc27885550eaa2d043c785450ef6182c5e1514b878a02d41ac806d00aa186c85080a30cf244a43c485190e46166c2d283d89ad70f046b55149878e0f046c44139814604e433d5113862e444a8a3c61d0c3e2ada8a2c31706e5450e0ab800300cd44fe0bb81791a9944f604091398c3a187c89351298cfa1de4386867b0f161a84884910f0022351a5f1cbe30145440610b87509a132b2c6a644b989722edc212833f1a120dac5a0437186e20dca87cc78b0e3142ce02a8359216543b61d68d72a1af0aac0aa50cf80aa028c33c87890cca019c002905ea1670d141a5830f062e35741748d80889b147c5db41398f161c641b940c980aa19ec33e878b0ef21a843868345002305dc040806d00220c5c0ab82ab1abd020606481390101086e30e90068103086c048844d01023512845c0a3212e044a10dc44d043634bc81bc21119f9086e040821b089a35146bec0550c36187c11382f105ea167c2d182f704de169428c8d2f21f233f2226c44d010203246be809115971874565500f8c3608342cf85b31a0a084469a4d7d889a086c6be4d63814619e433e87890ef219943868d63068935f604080c90c3a42e41138acba00e352a226c35907561874064821b098e13342658423010201b402a84c51aa208a4565814d089a028a565c5d30bb614b456544c586b20eac02a84c5041a089c1128d1719ee06646b78345061e0c5c6ae8d469adf186c384870f0f121cec39186b907ba07042d285190b3113161d5861b0b3e168c2d28519098934861dc861d0996108c26380551a420c3c18b8d5d05d235f41a54d5d8c3a186c6acc079070d34861dc861d0996108c2638055068a0d341ad851f228513161a5900f07b911361dc844c8437020406483c7043602446a2421b810203241e383bf043602446a5421b81920f1c1df86210c4616ec0408d511ab2086c1ac83c3074e01b40a580550bb6174c30d861f0a5a34842a884c5014605345684d2180aa34c4174908a898b19f43bc870d0cf21e24391835900aa187418b9109068a147c2118cf5098a169c6904d5981920f1c1df86210c4616ec1ac80811aa20f0c1d380b5015e052c2ed85d30c36187c296814f03d207bc196814d1597432428f913919e90cb6114806d00aa44fc69885a720a508a610a821f19e9053e02a8d1519e2147c56540818192020409cc0c3018218748038d34810308a404080790c3a186c06483c3070e0c646aa830f228a00fc02a835f00ce199c3c58707094e0cb2040c14f019208a404083ab00f2187430d83c3070e0c641878031004e401c09c4c4d86b60d546ae4139843201b402a8d051ab2) (ReplayFast.packedGroup 6 0x4465d40838c3e02d430d80af0c3a058401781ed01be033482b80110396177c2e9828301060f0c0aa817b194a32642a88c8882ab1a5406183a70022072c02a8155118601bc051867d0ef21a4411c80550a3e3294640849584e62f520aac5d30bb614b406183a702aa34043b88c988107415c2ef85d30506176c296861f016a186c057861d02c200bc0f68695019a0d6406183a70022072c02a8229095a1254891806f014619e43c4866f0e460f648a381cd01061a9c2c190688d4f18745db44ad8ba6176c2968d931a1a328428f8770892b1a541ac80c30022072c02a86a7118601bc05186790cfa1e243bc87230e1a0f5c89a84ad194a125468848c39a4a147c67846a78ba6176c29686950186015440a806f0d4d20566788c890ee309cc539470980223314656851f0ba6176c296822101860e9c02a8229198621fc353c0a30cf219f43c487790e461c3489946818862445463e4669824e018a2a2c3450a6741c433244c58022187430d861f196a345c03a84c48a3b004430e861b0c3e32f468e84c5a1620582114c17b02fe328482b8cc2843701c41ac80550c36055405185190cf2166c3c485a52219055602a807121224422008d0810021026e17e87030e0a1dc47f940918ee202063828703060100460408011018202441148d2e812b0ca45b54091802203046978091078200440608c450c3e187404080c3013634a4155881519ea0e346988097012601b402a8317012a0cb450490e305420484461811b08460184066834502ae41d4385409581220f0400880c30182026c69482ab010233d4049809502a9024600880698186030469a401180d2024400880690c360e9c113907c80d30044034821b21fe342210dd13d04350556036805504de1d4435c873b0d4e0552196d0f521e5086e008861d0436198c19684b90772316225cc61d20b50cb6008866300d2362c6c483b920d5086e00880c91a360edc67c8d22819344ac890409b9a6a42f468a40118022024430d8011044e01a430f809b0192083c1968d050782167c2d282f105ee01b402a821b1a1a05e4882432d8136032410780110c3e089c17a826f05e20bdc034806d00aa186c3a886b90d621cec3c486810da2028c11d81790b4a45242cf40c98022089c04d8069217e187c17a826f05e20bdc02a861b1a3e01dc82e81ed1a0a07bc0c8821120f100460648011227a351211cc51d1a2100460648d45019233f40648069047201b402a801121fa028c04d808109720cb421780b1015235d433f87630e7219e43c486d10c3a177c2e9861b19b635cc5de84b50b06133411d82f721ea0a0c09e818e8973032468d442f80ee028c33c87890da2186c30f8be320be09bc0c890f503d607bc119432d80ee026c30d861f06590326034823900da015400890fd014619f43bc86b50cf61e2c35080c9085e0aac67b90fb1aa110be040806d02a903260408069002203242e985db0a5a08e4036805521fa028c33f87630e7219f43bc870d0c3a10bc6888cf1098a348425c8d0c898b02d41de9141062e3402217c069002208e487e85d30bb614b4040861d089a020403480c900da0154051867b0f161c6433c87890cca44441c491451b010cb60f6832d03d103262e985db0a5a1874682844d1b150046034823900da186c0088d6b0192428421784c519ee06646c783c8898b01b402a80a30cf61e2c350808121ad10be034823900da015406490a1014619f43bc86b50cf21e2436880111ad6026c040861b1a0a352c0cc87511b1e09bc2cc90f5219503260348239002235140348239002235ac04d806d00aa084c051867d0ef21ad4064423982ee2b2c89f4011802208e4850808100da0154051867b0f161a8421790d719ed10be33e87790d6a0f0402a861b0ca214641e4c5b30b3108e6850809b00d234146a5819902ee0f240f88ce28023026c034808100da015421783c1225a403c68b8177014608e433d83550f1634643508719071200441b98d5e885f026c034861b0c3e341468f8d4b043a01dc11281ed03d205dc196c19103de0f2204dc09b0122026c03490bf1a69026e697809b010208a204dcd2902ee01b402a911f014619ec3c586a11a5205dc0348d35010201b489690d902a901a603483a701420eac1d78d751afa026c1d783ab075235d487683a70102187430d861f1a8a359c03c8387225633e418c82ab1aaa0d7c2a2423d855609cc504409b87560ebc6ba861b074e167c1128d1b0b32020430e861f1a8a0aac55a83cf0a762a32034c32d07961884311809b0b7601a4040823c879301b402a80a30cfa1de435a808120aa06fc13790f4847b08f46ba432d80d234ba09dc5831781026e034809b1a5e04ec81b8d7c8277187c11382f504de01b402a83c719fa35cc10881791926028c61d8d1a813701a404d81771a89026e0348d450102187430f912700da01540348d2f0426028c33e87790d6a026c064cd1b0c36424a04dc08100da015430d861f015e02d41e3913f19fa351410e80a30cf219f43c487790da21ad404d85190b361694829823b03de43d40f4826f0ea2346a04dccfd00aa194483040698796020430e85db0ba6188431180c90b7601a404d852d047a113467a40698796188431180c90b7604ec040806d00aa43f403480a302ee354411e8d2880d343f41e586210c4616ec1ac861d0cf2)) (q (ReplayFast.packedGroup 6 0x4234217824b20a5020e0088c1f039608b411c861d200e447c0bb806d0022301c06f9009185601640cc83b3010604f43c586b30de6073c866832c839f0174155817700da004417b82e104de046c06681570d4a1d8c36181cf03e2300a11cc011181d08b60088c0a845319fc051421b875221e20e5d11f02ee01b40088c071846302c6078059018a0ea41558199014619ec3c586a10d7e073c0f98bf302da2fdc068815082ab00540aa807c83230efc05b41618ba6176c29680110c3a301c6178c1b201211320aad11d0ce5053e31183a081bf177c2e982830022187430f8c0717f6304c804823c81071c6435f86a1093200441b88c1280d31d8c34540118022431c82780118022015430e861b0c3e01a465a8d290fc601d482b81610ea200bc01880cd01be053c6a383871a8a02d41d383c5077a0f0c26281ed223635446a6806f02fa020c051414f80d233dc038801100d21f8c65a861d0c3e01d40b080df18e2049c3a890d10c9a199c3c5867102ca01fc624408380aa19e433e87890ef21c8c3488083193a1a046c4408386b23612034c61d00d2004402a80830126027c11483c3099635745658423061e0c6482b843f197232ec626803f0a8a019a041d11f0c3a01a403c80110c3e020c6978cbb19fa030482b816101be2ed2041c069223e053c30d861d00f2177c2e9861f0bba055482b8161050600c41c38083077a0f0c64e8d051b12113c1398431149d055688f814f002201546628cb3195a43141dc80c1220605546ae831919720d548678655001607020aac011198a0ee48628cad0c3a174c2ed852d077a0f0c0c88cbf0e1221820a7c61b002201541e2912b1aba00c418c904b197232cc65d8cad211e32bc01f83550182019c33287890cf21ac40518651075614641e48cbe80d3053c008861d0c4605540348229200e05941d0406980d2053c87e81550c3a187c03a816101be1d4482b8bd500d243f40a781550436072c1d983b5075212e46c541cb986e01c430e861f00ea058406f80cd0ea2415c02a80a30cf219f43c487790cca1a44256822d039630fc643866918d1072e0388055014619f43bc86b50cf21e2436881ef0022072c11b858320be07140c98273190908b602a8c8d18de125467a421b8c3a187c03a816101be033482b86931519053e034801121fa086c82b814f04522b2c04186a6829f01a487e821b0c3a187c03a816101be033401785d320ae1d442ee851d141a01a487e821b00ea415c3a8861d0c3e058401780cd01be1474860805505d2028c33e87790d2208b403490fd0436415c174861d0c3e01d40b080cd0bbe174c1418751218208e40a78c3703de198a174c5dd0ba6113c2ed852d00e2360464c8d7f05d210c442b46638ba6176c29680551186415428f90c905ae2f8a0a7cd3121c632340a78071046908e610d807520ae1d4430e861f02c200bc06680df0a3a430402a82390d2a198c0378c5e8a3b186c30f80b503da147210dc5d30bb614b486080110c3a18843118cc5196632f4656851f043608a480385bb197e169c5f3421b8a3e01c40088cb30182015482f81931951064603b801100aa186c30f80b503da064482f81c1045219541ac86a680d301a410d815500ea415c3a8861d0c3e058406f911f19fa2b2c5dacc97176a31da10dc0690436415c56587510c3a187c03a816101be447c85c822504722f566808c9918f22ed613981270d0d2b2e008861d0ba617741148a0d89962824263475182ca311211cc317076201c488f861d0c3e01d40b080df019a415c02a80a30cf219ec33e87890f161de433286470d221ad411c8751045b321c634822d22291d4630e861f00ea058406f80cd20ae01540cc80150076318413987508473187430f807502c2037c82b8c6b19122ed4678421b80d2004465e83170762004465982130182187465690b9044a32bc0cc821b098e08e426a8cc08473187426384cd0996108c008805506b60d146b78a0c8437004465690b9044a32bc0cc83b100e2084c06080550c3608a4051905f0cf214643c485990e4616942d98cbf06b20f62034c01100aa187430d861f015e02d41d383c1078e01a41148acb20ae058401780df03da08e410d8d67192e31dc038803b024e266211cd0a1220e345210dc61f016a186c057861d1596058401781ed01be033482b8011078e08a41e08069074e015488f823900de028c33c87890cca2f5410d8d0119322ed463c4bd580d2341464e8c7d176b049c326421b874e447c00883c704520f0403480b504352b2e00883c704520f0403483a7016a32cc65e8cbf1976084c10d4a8d80aa32946928d1102f609cc83284ac8d27187430f807502c2037c06690570022072c02a8071076a15446788c6b1912049c13981110d261d8c33f80a3017620560b28c408cc70044114861d0c3e01d40b080df019a415c02a8d251b2612b403786630d261d8c33f88150145282626a844a9187187430f807502c2033482b8011045232948928d1104e608d440ac0bb20d11dc603782348d4f02d405780110396187430d861f077e31441e18cbf1af205842a8802f03da347a34ac5d30bb614b446188148a3b0e9c00881cb00aa08e403780a30cfa1de434884ad0aa2340464c849518f112b602a8ca5190212546884239874e02d405780550a3a33c4644807104e6028c84b8be082ab) (ReplayFast.packedGroup 6 0x13a42874ca98c7218ca652c409093d230e11182f28c6b17a431a88c299431a541314c9d87021b1a64cc24f2041325e127826c9927023c0ae8172991f18ec3194c8d82ba32261c084a28ddf1bbc36e876c990f13ec28e4c8587021272640c15d093d31f62f5842e98f318f43194c7198e2099263bc3210a1913f627f84fd006931c62df860e98df0b1c3194c6b8be2183c634cc6305f531860c480b683f708bc0fd4c5f84860aca62ec07100de314262cc77f0eb131462758556989b016438790af20c642ec00580c8982f305c6ac4c49818602ec0608e84988b0d1c29980668323032c0c84c3f8a02147261dc0bd008a1bca617c53300c930ae6138fad06c23e92613c35506b63ea2611ce9d0a3e3a4260fc4c10812127260dc57f07451d6e0bd827302211cb6060821703321cb2363c409097612721eec6c10d8e42bc32b834b07ba146428f85a50eb51c8610b81990e411f8e2b787e29827031405e8e9a8e73435484a8738981f19940334c0b89c218ca603c03d00cd0e1e28483869807300c1d683b71fb1300e7f483ab1fb92ffe5ff8127025a3cda5ffcead02563bea5fdc71106890866037821921b505860378219055605825fbd09503a92fce213811297c7064c875865b037d2f8601c807e97ab15c42b249c585e20bcc16489c4976b017405b478b80721e2a565c4e90a212a3630c848e941b0aac0bb8150938b095481048c38aee18ca386c19503a21c340db48798a021592430c311068916462c880b6889b017422647198e320ce23aac3c70ea9215e11390168fc713ec2b2478f8ada15923c6c0a302a51e2e38280628f13090c156478184de0bb23bcc1f30e411dde13186db0df60be2174c773018e0ba23b9c5b90b6e18ca3b7c4a309951d9630c848a8ec7044c34686848ebb107407b475b9c821d5611385a08ea70eac7194751887e04823a5c0690c8d1d260cc90770d7a06fc0ea826f05520bb23a1c0c1061e018c01c8e5e8e5b07cc01c872c8e832d2c033473d8bda17a415347138b8e1b62102c27f0e250806102863104011cee2b886328e7301f400281d08e6b0aa417b82ec8e5b074489880628e5344c4033472183a219d6362867500f91c6618e831b0bcd1c5e0bc86a48e2b089c1794713a0e6038c81082ee8e1b1a9c360470984221bde05e804303ee1bda383c6b321aa1d7a382c6670e07435403f42e985d20fda37bc06b213d1bce035907e8dc7016482f46d180b22f8a32ac05b0ca91b3e03891128d9b087462e46c980d642a2361c3ab221d1afe03590e88d73085c85b46b580224022033c05500cd018e02a806280cb0154032415180da05420dfc059037d074603781d082a701b40a9415780da055a1a4c05b06910d1e02d834680fb01ac03e437580e20dd21a2c05b06890d3602d834c8697016c1a541c380b2070a0e3c059038d071602c81c4822f015c08b411380ae044a08ac0570229044602b811086e701c41b9407f80d601fa0eac06f03a90dde038837683a701bc0e946b18f021dda357c7810e251ab63c087488d571e3436446438ef2190a353c7790d591a263bc86888d4b1e2488546238f12188a350c7890eb91a7e3c487168d3b1c1438146958e0a1b8a349c7050d9d1a46382869c8d171d0c3a046818e861cb233fc76f0eb519f63b787528cf71dbc38a46798ede1d2a2e3c78f0b8d19c63c787548cd31bdc39e46638dee1cd232bc6f70e51194e39d87648ca31cec35746258f161892327c78b0e0d19363c586aa8b8f1dcc2e340158cae0052325c6530029191e32780148c87192c00a46258c8e0052311c6430029188602c91008ad7035c02b907a8ad3032c80a426d8bda09b22b3c61b0acd07b603b81ec83cb01dc0f241e780ee079a0f5c07703d50aee30f82ba893f187424f45658c3615aa250c61d0941128e30e84a2893b187424e411b80ba046a090c05d0241048e02e8122823f017408f411d80ba047228bc5eb0a2d151630d85688a3b186c2b242c18c3e0b0215ec61f05790ae630f82b8898b004461544b98022309a25ac011183512b60088bfa892b00445fb444d844e42d2217c57b0c650f2602e813d023504de02e81371ff10e1e283803486e31b7c196c76f0d990c3e060864c85d30e6480642e1859e092e2bf8202847b07cc0f88e708473426c35f422d89be0fda10dc4c70992102425141e98dee1c82051c7890d3d020e04180110146307a0e7c06b017a07dc021807c839700544e286b881470044609807102c6059482b80110c3a303c5fd90c317e62fdc109805702f601040e5807d0ce21e2c33d821b0146308c1d990071855072e00881ef03e630dc605416199ae0752041c08300222ffa041c08301bd053e11285a281bf004460940838022307c0088c0700da05dc88f80830c3a058480386210c4616ec0e580df047201641da861d200e00442ef85d3211a308c05185a70cfa1de4386814f018e073c1418bfb04e629e20e7c0110c3a401c6118059076a04f460d818f062e147c1a384d506ae309a0e5c61d200e447c0bb806d05ee037c1da82390022301c8468c2300b2028c2d3905083831d8c39c84b482c3020c0b040df802230ba064c0590381020e31186250c36020c03b82250c3e07a40f6820b018e00940e4911f02ee01b406480b707820f1c85282390c3e089430d807703d207bc0088c072012)))) (q (q (q (ReplayFast.packedGroup 6 0xc1c70f817b04e608743668ddf02ca058c6d28dbd00d6033c11a4f1d8afe023c1d24ecf87a23b3c78e4f4784e60bea707c307031d379e2a685191c1e379c0c98d8a9e3b12a44234f0b828e123a781c34f09093bde0a4818e9d9f3b3c1a8835906ae38b4770c34f20353b6618b83729a1b05d46864ed3804e005c7654ecf804e005c1a78ecb8a7e0ce2759c0b30c3a131c2624ead89d21432753c1ad0a2531160098005188922062bb857111013a961af8f269d3b3a741ac835f1dcd3a766de83511b753a6e2a38858820f042c08390669d33009c00b851506713a162be86329cf339241ac8fe4905f43ac33281bd0d491dde1208776905b0d5c1b18df288a720bc2298467105920be417845510a139d638982629c370a9470d4e71994232ca720d0f1046d38f602e8f391fbe09cc28f8fc70e2a3fba70dc2a31c17029c0c747b3816601742648e0b098d117e3d9845f10a211d4416445f88be118c41747b38f761ecc22d87b69c2701747248ddb085238e2705c4090895381e011801705a2040a4bec1c712fa045a702d0390fe937fe6a386329beb029c166818e9a8f02cc0538d469bdf1dcc1fb4ded895221026eec6db04c9375616286329b9b1e9c85387aa9017043c4054db78f7636be25487b49b27202425488029b1f150419c4d4b8166029c6a54d8b84221b8a32ac655019136260ba817720690b1e16382ba9b0b064c3a0c21f01911c9e1eb87410e4d1c7e05580a90b45194e10a80bd2175162e1ba858b0ca61c7a6c0c2c90c6535fe24c81569afb05d406b81169af3015c0be8886863f102c18f85e6983f0de460f4d7598d218421f3c47d09ca1d0c1f34d738efa1d1c2864d6f865235ae275850c9acf359c33c850f0b7a170c306903d04cd359e36f878304ce16fc3064d5f87020e8a6aac62906f60e822a9c58309e2154a125c2d30495081e047820690f301e403b88789aa313ac2878ca199421d3a104c07300ee15f41044d4d80f201d42504d4b8b660fda6a3c5b707ed350603c80770fc601cc01680190ae235026a2c47101ea41026a0c3a307420fa419c4d3d8be63ff269cc50f1a6b19e436f4d3180e601d40b94d2f815e01e403a8d1f09921282694c1ad1ff9349678582731e8d348e2fc902e8e5f1a5439745298a52179a33fc67f0de13486275850e8cc317cc13c860f0cc21e1a68fc07900ea347620484a29a3717b481c4d198be6091c16b9034834306840d185e69a2f179c0d190209a2b13542644d1180b2064c31143b5876a0c5c28f834c9a1b035c66f4d0980e20ecc3524d05843a05fc85d4d01832606ca66dc38f0c65335e1838f9e985f035c0ba805721ba42ec11a862517ca0d040e34c2385f61bec37e86db0efe3fd2331c6631711304e5c284a7176d2ffe5c88bbb894e2f0a495c4a7167d1de628987539ff618323a1c05d088d1c862048c808d9313ac28841d399ea02dc03a902082ab055415381d305a20bbc136816311864082331c4a7177511ee62c855487bb16ac15ac65d0f0508f66348ff6840b15ec2a641d3849e0bba0aac18f0bfa11fc17782c9118605542f282b5040a112a0aac8c30bfa0bbc30f818f0c6e17a41648633055211fc30484cd084640840b1816502ba05641e482f3016a089c22584470bc2102c26c852d0ae235640aa81d31c22373c6ff8def1c3636e470b8e130a3e04a42a8892883a7108c62481d31a2208f401d83dd1f6e3e542a88fb087bb0f741ad83631f550f7623d866300c908f676c8ee10aa23b2a0e9ccfd1d4e335c76e4155831e13641798227041a02d426681d30e42055462483dd047a3e2c7b48f811d861de473c423d847a1d0c0cc86650d7a41dc809886303e6308a1eec60907ba15443a98ef71d323f8c7f3803b03e60d8c364475392563fbc751835900721d4a495c35b08f6198c877477986b600ec3a9c1f30d910f7611e8e751ece3dac01c831707620d6c6178344847b182411e8f991d9e3e6c1b183dc847b182411e8f9d1da60d6c1eecd01061d08f628f892c82ab1c8411e8bff02aa382c6f68e071c06169c28f85771255055602b80710aa236bc71d8dfd1b8e02f402081f3062e06640678154847b381471e8753047a38cc71f8df518260d5c1ee8cda8e431de43908dbf1c7e04a46ea47218ef22ffc3908db70aa2371a390c1290e412ffe6e685511bb91de65ff8779024e04b479f85511e391de639c812b1d4a154475947399da2154478141d39a22074c682803900761c2e731812b1c99074e38587210252365c6e6804103a51c2e3bc8dbd1b2a36dc6e38dc11b6a001c1d580bd03e6147c1a687390e1534166868d0502563422686c127025a3432688c915094e23f2686ce6d03a63c72684ce4d03a63a92682ce6303a63b42680c47b0cc7198c3364cfd824e04b4791401583d200520e9c0bd03e6074a3bccd951b6e1de46da47219b5637e47258e091c7e02f402081f30aa21c8267cc0cb018e398267bc0a9031d33260218cc88ef3066405e87788ebb01243ae4cf580ee088c05b4cf18ae2159a676c3891cbd33a631286668ceb02a417941d38cea074a671c0630cce435435f4cdf80ae422a66dc1992025335e0958db88473083c1198239202533562bd851699a3083c0ca81f103a133260fb8cc380fa427411b4cc18b4e08ea65fc0e1024532e615b822305d932d636e86fc9967) (ReplayFast.packedGroup 6 0x3d7c0a1816f0c663eac2bf839b0f4607dc7494ebd80220d3c7ef835f1dca3f32431c21710c51f2e08386af07a6131426c87ca908f08bc3d14821904208bc4234e29911208bc4134e0181823d2473b803d03ee338a3e5c4d700223f946b8836106c63f3c7008fe089af1f2c7148ebd09ae3eba75ecfab06c63eb2714c35906b63ed426b8fb28f971f2c1ac835b09b6138c7f647cb8f963e1c26b882c8f973af41088efb01823d8409583630f9605ec89d47cb8c7e02c471482f305221f2a75ec2111df6030431f80b11d7a04ac1b18be304de09cc1798e289df701747998f3506c6135c7984ef784de0bca75ec4db1fc938a67df84d71f8513161e981070d5e0d3c2628e291d7a3bec71b8e3506ba3bdc7134efb898a38a41a78efb1c860d4477b8e2c9df71314714834f06ae0d4c7158ef789b63b960a18de69d7b1abc08383d309b21312722c64d0da538be2bc8632867b08440c981f70de601f419e867317ca0322714c0b300ba17742e9861d0896132a6cfc0b1004a07bc0f28de51b3607c46cf4de583e607dc6f24e1990b2208c11787d89c27009c00b85eb067113167248e390e86384c1ab83531c8a38bc26286290c5618fc31d882310b238641cb822f04161f62262ce391c920d4c71783571c8a13146148e0182de0e5431943d3820e137c75e81070d5e0d3c7728e01098a39141a881471c5e3a6427083d29c0313540834de79d320f4a2adc3ab0ab63804037857b0aee379a2adc0b1004a3bdc0f3856d0ade156c6f380711c513bde2be857903fe379c0358da29deb008c00b85ed02053bb60ae825505753b9677288679096129c4334ee59d7a1abc0a381071c72186425d834f09153af60838ebd06aa0d7c26f84d51fc13af608386af09aa00441a78027002e3af41ac84e11dca051475983389dcb137c7e94ebd804e005c7e78339028e1384759c57b07a5371605980a71d79041e0838870905b3e144168f8290d33d841b18f5e8d5f371435788691de23a7463a8ec1092a029c7598df5031e3ad476b82f7061a1c24319839b1cb93ace35788691de236f41b181491de537163578dbd10d23bc41b18ef309aa3bd2434c6af1dea136408386af07960d3c05980a71c3621bc1fb853f0a6a21a44358dc508da20f26e2ce1b10de17bc30587830cf60d94194883c8d5f1abc1ad8355020e0d3c6e28eb30b1612541c64eb386b60d64053805d1d5e3b1477e8eb3031e0c1c1458ee504e62022759c2a10e593716357835b06b23712725c531067137166e28f0109be3bfa6e2c4d909aa3bf2357cdc50d5e3acc70d46af820e37143578e4b1d660d3c7768dc106ae406c6e14eed9b6a01746a58dc70a3e052443586010a5a17842254e4b9c963acc3dd847910dd392e7598e4b1b851abe6e2834f0d5e3acc70d845f091a370a774c06b00e236541c88dbe9dbb36d41088db8833b06740cd85c69d93182c75dc5c70ef53ace26a84d91b5f370c1ab8dc08d5f371402e8db1020e05246e183570852370426c8850820f13343578e1b1b5e041c6e181491c970d3c24741079b5e133470d86af069e041c7858e369b5f13346d74107869e386c78581069bdb07dc37943d38046005c68d8102820f02cc053834f0d5e041c1fb8d4b1c363dac7258df90a3e14d46f6410787a6386c75d8f6b1c850366108805321ba221c6c5862520c6148428d80d901b606fc2e381070ef6182c3e446af869e386c3578f0b07a63b241ad87df1d653b4610e913a9d9f03241378e3c9d673b241ad86af07a60d3c70d80b3014e3acc1fb8f8d1ec600f40c98fb30182084476587c900c62f8c15082910cca38f483b80c89d973e3410880a7024a063c0b682f70dee3a7a759cec906b60d5435783d3069e386c01380170a6a21ec7598ecb1d9b3f446a58fd69d670d6c1a78eb30a3e341c7c68d470b7218cc0a18df49d93386c7b586af07a60d3c75980b3014e3f7c6b683f7028637d43b94ec385920bb275ec53507ed3aee1a78e1b1e1531ce3968df518f11cfe6fa8c79031d1afe36d82688d5f0f4c1a78e1b0166029c35f8ef107ee3dac3ef853f10ea134439f86af06ca0ca442447df8c221e1434584d08d7f0f4c35f472d814e3bda35fc35b1d660d3c1aa858b071a406c77e458b804e005c2f5833918e50e3605980a707ee352c6a3872d071a0b243b9438d9d7e3bb428f821f077216940588025071a3ba418b858b0a9e15440f68ecc871b3afc76a80c11dda087c0588025071a1dcc72d82d303ca3b340f9886319061afa396c389072e1dcc16487df0e5a3bec39cc1491be91cb616480b1004a0b4c0f28df5024a052476e8e630e721cb476847df9d7a394c1698ec91d8602c401281e50a8a3aec0f985510fbd36be70d8f6a87a73d9c1e9834f1c3612141b180b31b5d39e631981711f3122063198c7d110136be2648e7887a73d9c1af83631d9e0d3c1e981251d66386c0538df5031e0c3463e8dae9f3b3ee43668f40910315dc440888910e613ac7c5cd730c2136be0138017091e0ce47e643d39ece3b3c1e98f8b1b5e0d8c211814900ba3ccc7798f610076033c87586650cce1a3486a811302ea3d140b28f9980fe3a527cac3810a393e2e0a18dae9ecf386c7b38f6b88e6119c4244f679d9e38dc0a48f669ed3126c2634f679d9e38dc6f9805d1ba60f341e9834f1c36029c2468423031e)) (q (ReplayFast.packedGroup 6 0x9d454683ef01b23baa1c6c0110b160e347754275820e0d3c021805f06aa0d6419e8431076e02cc05383d507ee3bac02f835506b20d3c0838043067a10c425587b70baa00441e8827487ab1edc0be8451099a11fc3e487b50c221df4395842108020ff408984b30cd21a5a1e8cef508a218641ea865f0f910cf60088451095602cc053805d19223ca47548619028e1f2419e83f70c2213743be872b07a20f560a384510046005c081848b0f6a09ac2ea860108420fe42f343d19d66153219ec14700ba3c4c1f785b31e5a147c6e287c0867709bc36840039eb23e9c0c9800284eb18641a78cd50a9903661ac835500be3dec2118f590326041c1ac835500be0174794817d008618647bd83b708a2058c0b68f4318923e9c036800380060cec6c5405f8086041c255834f00ba017c0a38619091603642ee85d3089d03661a7804304ea017e02183d501b2017c26f8dc080bf010c30c810707a20f5406c8495086205f41db8451067a185c1cb839100be3b1230bc4df1cc10cf624a817d09be0cf224ac05d09be3aba06cc3d5092a0f441a78e130642010c228810700ba03642188db1071a3aba06cc3d5092a041c1e883b7069e384c190804308a2017430b8619071a3abc762817d0ca639841c8805f9df20c5c76d8071000708440608053000642ec092805f215e03641a6800f037608d2329c495069e384c2288321071a0cf676d80bb00723b14029833d1d6d185e1db805d1b8236c47748389072e05f46df8d951b6a014c6a58dc71b720ed4857865287ab041c1e883b700860d3c02e83591b6210c41ea84cd20350f567748edd00ba36c40be805307aa184c0628db88c2719641ed43d587aa3b7402e8db102fa014c34184b78cd212da1e8c34f1c260c840218451020e029c25a86af0c263bc430c8617099a0f440a4818f1bea0c3444046179b7a1fa430c805d1d5605f41d680c31d820d3c029861721761a0c5a586a717ca195c43383db0b4a153428c80c903263ad2433c50b1d6a00f40c990eb037206fc092825f04de09cc15383071dc520760c981be8fd33b041088ed68c2f01ac0388e5d07223bba309c4b50086041c255834f0162009474c81471bce381c30986170c7e18ec24588670d8e1c8464e839103da082c445881d1052220c3f481cd045e3e4a42ec1cd1fe1197e32f86108bab01742f085d5089d1abe02184df069e12d4021810700ba0e243098eab1dde05f41d984b50c260e5c72e86191b7a01ac02e8eab1d82014c2478485024a108c0018ed68c27051c78586171bcd133e2508499109d09d60a28de709c2184c247412b8be2183a021c10709561d0c02e80430d5e04ac26783b704ea385c7218dd91bf2031410884310f3635e46f49063032606fc13782731c4621746d984e490bb029c0a18e0e84eb133c2558743069e10946e1874304e9133e255874300ba38d471b8dd3099e109c428827589ca18540a1885b08f21eda095c4ab0e86017413a885d06c63cc4095842702861eda42ec82d00ba3f7c7d68f3301860eb4108817d10d200f4029816d1bda3a5213ac4ab0e8601741db835b06b23e3479c8fb302fa10c40608de51ec61e6c092805f03263b2c6c584e50676185406c4043820e0d3c02e8043002236bc13a835506b63bfc42e8eb11e5605bc26b485d820e09d421884ab0e8621721c5c43110b909d608384ab0e86017413a8f8507163c5213ac107008636bc008805d04ea32547998eab06c205bc26b8f2684eb041c255874304ea3eb41c5c42710b909d6083817d008636bc008834f016602c40298025042209d40958ef31ada05bc80683951f9a0ba41c58c1b1d2a3f6c2b883b303ce30ec423c1f31f3509d610880430182041c0be8daf09561d0c343913b04de09d41388847084e1edc152829b10b640fc3f8484780223bcc6b68fc102de36cc3198143060e1ebc2db857f108e1f126d9c0b10c7e0bca6d7c01109561d0c1a780b3014e0fdc6d98e9b1de635b46d74e9b869e12ac3a18db30166029c1fb801106aa3bfc3b9816f071937961db805302fa10c43cd8003818208443528cdf0cca000c0314db3869e117c74d845b08c2208e152886e8087010c08384ab0e860d3c4118db31b87050c22f4db3869e309425c80b3014e0fdc6d7c16f0ee5208e021810709561d0c058805d004a05bc4118e171c6e37642188daf0afe15c41cc87d903ce37946d54daf984a12e48064823820e208c0214859816602c40138d5d209e020a411c4ab02de1d0c058805d004a208c25a8c191c22374c21384e30c6615fc2b883990fb2079c6f28da4904712ac3a1842510b9010e08384ab0e860d3c02e8053092a36e46de8bf51b6236d46e183b702fa10c410883531b760e546d788231d360fbc42c8397046208bc6ca86f3008636ca74dc34f0166029c1fb88510b4a11cc74d885a9b5f02cc05387cb07ee0c2c3b947cb8c7e3ffa357c6af0f963bcc1b18ef08f970d6c1ac8efc8d5f36bc6de44d7872a4032262cd6d06c2354a1e9cd6906be354a083c6af020e0f4c26287cb02de135a77dc1990dc53b960d682690a2734d428944d7869e0d541ad8eff09ae3bec7724eff9c26356a77dc35b06aa0044319839509b23f52772c35b06aa0d64008834f1b063f4475ece990c651f2e357810707a6131426b801100ba1f2c75e836106c63f2c7988d690256) (ReplayFast.packedGroup 6 0xf361648c96876701743d48be3037e0a2c1428f0d001e1ebc3d3875b18450d96021834f096a09d470983d10c3205243e4845106423e0c7d583650422030433d87830c163d7c2f98be284eb010c001834f076609d480d804300060ecc13a83d3096a13841e683d58c660c2c10283a4879b062c0218003076609d430c8149079a049c3e484510f5e1ed42bb87c50c221df43c387470d3a0f543d18401845e0c021eac57d0ae61ef46b787c2879b01747528f30876712d41a780b1004a0f541e88c2b079a13643a183b3073216dc2bd857f0ae2079c0c58e1908021f743ea832908aa3f32200c82108aa211c74a43b3879a12d41ea87cb07650f361ea834f0166029c6a383f7076616e418583cc87a302cc053814907a2137c63983f687ab0d3c87b84c4879b12d431943b3807612d41a780b100ba014c15b8c2b018213141d98f331f0a049c067830f04221994333868d014643543ad8fc1079a403426c81671fca3d140bc806d0ad61a94089826f095e0bb41548156879b12d405980a707ee16e473c43b3818200ec25a834f0166029c02e812d06c23c9c7bc80cf061e1994333868d21aa0ecc1fb85b90c6601fc0b88e8c8767017479384b5201a13640b38fcf1e8205e45f942b789be1cb213ac27506c60d847e542759f9a0d7c7ef42058e5a13840b8863282df05ec76840498166029c6f740438006010c0248e3700ba374c0678c19096a0d3c0a4816f0e5a37d418682051bfe38d2102c72d00ba374c1838e1f02f637cc708821104e6031410282350d9a01ac6ef81651b4908160a48df5183212d41e683cf10da15dc1d9416f809238dc0a4834f0c32122c0248e370292137c02e8dd309aa38e40be8e35075a033c0c58df3014e05bc6ef806d040a384406286cd046a387c1378154840b37cc1088e1082df38d46f9805302ca36940358041017e01fc3378e1104221a92024c34f009210747138e9908da119c02e8dd30252033c0b78da5008208146ef817502261a3c86a807f017a3842102c451183212d40b38633061a081425587430f6e06142294205814e38e426d8823031d05be6f9805d1ba60e441cb8e331c6a01c41d48e110422031466f817504e9012602e8dd3025205bc1028da5009209d60b28dde809305bc02e8dd30252033c0ba81130d1e0fd483a82051b4a03dc0a980491c4e0e4471984991c720e6c60c84b5016605c431984db098d081602e8dd3019e08146ef81750ec610b2102c04100ba374c0678df30046412407b86850d121a34339875b0226387c04982b700fa1004701416f88a2017441d84470976386c083c83d08e62122021c00300ba374c0678df3069e010c0838e3502de38dc094842708aa0d7471c8e2709b6081413a8e1f0eb61a3c1fa83d4885b010407b43d580ba374c067817101ee01046d24275861602c41788631183212d46c04205983212d475e416f8292108c0a3c34f0ec9041e021805d1ba6136426f8e39084e38da021c043054a041c71b84231e05041e22d846100bf386c4374043869e108c22f84871c6d000e0218ee10006017c0218107016201740298025099a08140a38275096a389c6e98dbd09be05bc0be8e3502da0eb46d2806b008a02fc70882110c261bcc2d381ef03e638ec701855903cd09d60a3834f00ba09d41ea8dbb1ba205f426f816f1c5605b430c8da3017e156a1eac4df06220d4413a83b7028e02cc058805307aa0ff40be843102de05b46d48e15085a1c441a685190a3e391c2d785a0885b01ac10880bd0d0510060f98e1087fb01746e883511bad0f5674e8dc084eb12ac059805d004e008c2ee85d30c3a12b46ae904b089e10c435a884e828f008c00b85ed17ea051c08142058006017c0218df31be20d4426f8df68007010c1a7800304ea0d7c1028ec11f06051c26f8a8c840b010c10284df1dc2010a102c20504ea0d7c001805f00860d3c77883d3028e1864247801102df05bc60543b3991e31ca102c003040a06640c980b1004a15fc2b881e71e990e363328062840b010c30c827506be000c021834f07a23d7c7d5827506be0174001834f00860f44798803f08a2041c25580c1042215dc10285190a620324359906321aa0e346bc83b318060e4c3af8e9287a3137c6a3438d8f421e74308877d0ae21d5c62e879e84eb000c008805f0086041c1a780a700ba3b9c6a98f271ef2051c0be82751f96030c1d68619071a05bc270863307a20ff42bb8fa504220f540df80c904de09cc28c8fb90a9a0c1c2be81551c310ff61fe8f7887a3041c02f80031dce09d47e583ad01860174793817d1ef20f440878fa504220f540df83fd83263d5a1eacf790422014c5f290bb00d605b474643d180be000c02e8f27020e10b421980431dce09d41c68fcb0022354c270816f0c6618641d6817d028e3de422887c90c161dec0ce85770f22030c7bc834f1f4a362c2bd85190a990e367e58619075a030c0a3834f091a108c7bc805d1e4e029c0c7830702c63e7213ac05f0006010c7738147069e0f4454640d98f061842001c27500c20d641aa8107076e017c021845100ba0e347948f7b1dd605f4218861901b21e6c001438d871a0f4626f8042871b09d40928043067b0d3c5464275820e0d3c021805f06aa0d6419e845104ea051c75f838d0902379476a4275820e0d3c021805f06aa0d6419e84310f6e))) (q (q (ReplayFast.packedGroup 6 0x15dc1cd838f0a2a15346ce8dad1b3636846d3851902fa064c062821100e21b8a094c61910b20eac319830b040a0b4c16882c902ce36746cd8da1054e367c6cc804703260314108826f0f2630ba08bc6b3037d0106021807d002201040014115861a1cb2020c0bf008201ec1ac834f1c26033c74c8115067a18642458423004e02cc6ae84e109aa336c1858167207201fc153867304de42646be811702fa378a08ac3cb069e3a641d0411184de32e203ec1490021017e41d833f108101263f8833f0fe90046021811106b20d6c00880031f663e3409380cf01820c3c10886650d1a41dc3ad8f631f8e2f8c0c983071d9d0046024801109b21d0c0018111024e010c1aa835b1efa3f546f28c268093000c00884d9099a010c0888127019e0e241cb804902fa0edc218807d096e1a5a024c043000600ec1ad8f911d423fac7da806b062e0c3c3328d111ec900460018111024e010c08a8011095610c43a181b90f6d0046021811500be04441ad8003024e0d640678e1b0f9213443a2869d025200447c682a1104e3ecc18786650d1a1d6c17d4011869e0d6c1aa8eff00220122094c30b104e0bec164881b05ae0a4440741158166029c1a7811507ee16940018111024e010c1ac835506b604a46138f7d1d9a0c3c10883b90a3e1994350858c82530d3c05980a7022a3b4c1fb411580060444093804306b20d541ad834f00ba3f4408a844709561f7c3dd8f8d004e005c19c82a1052214c44048e3d10d50456021811106b20d6c1aa8fd1069e009c00b8115067e10c421a860b0f0a1a2c19c84d10a6221aa08ac0030222049c021835900760d6c06788510c221e1434584d106ca01f2088c111020e010c088835306ae0454715800302520d3c13a828d004e005c6c7428d830a1f2213ac111000604a423681850f69045600181110252010c2148115030a041a0dcc2a510b5041e70d810708ce11b4437411580ba1edc22384d90f76386c23987c88223000c06781b90222390c02183ab022a0a341a7835104ea38b2146c003019e06e402181111c860eac1468e23022a02c477b80430222390c00180cf03720eac08a80a7031e3d9c1488808851b0a346fc8053043a09cc0bd901f018a385a146c06b00da36ac0b28de0822b37e402983071c2e388c10880c504e605ec80f8791051a1e52088c1b9184a12e4021834f0166029c17f83f7022218f41858dfe8223000c0dc80cf022236ac020838b0846045434790d500fe02f470b41159bf202c43ad81151dee388a1c5c04303720bfc05981111b560e2c2648e488717000c02080cf008610c403e885106cb1a3c1fa84a901ed044661284b9069e044217fc4d90e86392421882e9830a1eda0dccc250972010c001834f014e04940dc8e2d06a2390c174818f09c613643a18e49086220ec07a83290fe2214c2bd903885d30c34185818b1bfd06e60928c250972029c0dc818f1bea0c34319834f1d310b762eb85e5050506e61a78c25097206e4186830b1d7906e61a78043000604940dc8e4304eb09d474c8043184a12e431984db0e860e2c7244275875637e406780b100a600940b8816705a60b246d58de103ca01ac02080bf02ea382410b8199043230bc3c08e228373309425c8389072a38fc0dc84d9201a1d0c724843102ce133c6f041b9872a02cc053873f07ed0446059817105d101f60be84310225018617f8c630c21010e021800300ba09d4030807d19fa3eb41b18fab072e3a0c05d803b0222199c0314111817600ec381407d80c20d3c13a8e130006010c01d84b5004e005c060807d024e04441cb882d04220c3c333864d10d2064c5f1826f07360ce428581b904be05c4319830d0c2a0a9c0c281518a7e1902088c07d024e030401d834f022220b4187866721aa01fc74983631d2904461c480cf024e0304709803b096a02c403186650cce1a3486a8e0104221d6c03f8e891cde04441838be30ad209bc76187728223014c74b8e9102fa342203ec0c1007601747998363025a3cc4031866721aa0e5c734807d03ee3c32030c34f04ea000c021803b01d6017430c8111024e018478f8f0d05ba3c941b28e6902a205940688f0486cb01740938f15029200ec0ffc1f70326084437b875f05ee19cc3538be51a0206fc12f826f054d054602e8f1504220d3c25a8e1307a23cc4029816502a23c14842806d02ee08a41d483911e5d054602e8f15042212d40588053004a0594782806d02ee28340a88f1b05520e440f28f2f03de07fc1d4905505ee081216ec05d1e2a12d47868193042218640a48e13060e109c13781bf0d6643543af8e6907360812088c043000609d430c814908a200ec075805d06ca030c03186650d1a0ecc16e8f1f019e1d6c66b8f9f0e5a109c26a826f1f5e05f408843b38c3200ec075805d1e2a3dbc067805d1e2a030c0a4879100a6018c332868d07663dcc109817b0d4a0ea470083911f010ece02e8f1502920c1c213872d04de1354088817d1f0d0b7606187c90f2200ec075805d04220c3c33286670cd61a3483b864d0dae0ecc13785f30c161e0c3c3867d0d3a109c216819301920b7479280cf1a2213cc29182fb19810b7683b8211032603243c8805d00a609cc16e852309e613a468881b701a207dc78281651cd10b7666083af05ba1a92216c05d1e1a3d44067875a884f02c418382ed054e) (ReplayFast.packedGroup 6 0x2dba3cdc5f314e91dde11781ad0eed1de60d687791d4e1e4e2df8ca08f23046c227478185060a5408e4767933e19a452c47658bc2175c2964763a0420aec11181e68ebf3fec305475b8d6a1b22013c547004d1afe51a84a5146d145681d860c804f14fc013408985e60ae2013c75b0c7602241f7802709ca11442bb85150d7d1d6e01380890e891d4e3a98d6a8e8b2dac2528b748e87129c5864741894e2eba013c577004d1c9e2538bbc8c6313fc28b4505894e12a45d4402781121c9c1f7863b0c62009a040c0810e9d009e0138079182e05c425681650ba2408428282ba8a2b023c31885148e7f090476447398952129c5d543eb87d63c72396c4a7095227ba393c0890e13129c383c4a917591c0e25389f4811315dc04446f7867e118430787830cfa148a379cd390cb11b7627485ef1ff91b3e3be86db04c6170c7fe46bf93ce2e2c4c38b7f172206b4690874f0cf21a543c18ff48d6b34d413446af89522c62350c4a917951a5e0d686158c2a3fda347c1ad05630904158860e8c2f12a458840898112185a172c61f05c9185e1bc861702ba0ff424f85e505920aec11181e7003a00942c68cf485cb0b240ae82e48b1b021c2c681728d170fbc27246898c02111233dc1ad09d2090465085108ce317bc3064669835a1966120826287fb0b241fe4655835a09a2172c49f0b9e18ca161c2c304aa0b9415d46539a6a099a31ec2d505f118c61de83c50b75185e208815f093d185612082b08c27187c63745fb8bf614b22eec6010a590b2e165820a8ad715ac30745db8eb21ab46b545d585ae08f22e9c003106d16e60018834816700bc01881ed016a356200fc031003e040a013c027016516de2f486370c65166e869860a8b3319c43b3458d8302040a059c0b31ab1010627885ef00810c7e18f8d588b171b74134456b8d7e1df22adc03504ba156620685e68a4332d4180451587de305a282c22318c1138e2f48ca889a3317c81990a681130b4c30e815d08a6127c2e790030112134431d8143031d13862c18b8489b30cfc29144d1859631e2267c3e909061392262c3370a2d0226044820a896f000c3f544b5844a167a257c0c30e4d12b630f8d80892b11dc6ba421982ee08620b0c17702c10f4642c83d0891b0164682430b8be20c2a243c1791afd117e01e8d0088b702fc03f44538592324a21ac3b10d9d04562708114876701b40388cbd197601bc6578cad225633142ed85d3076510ce2b78c8684130b3c104442d8a3e0c3a213c15d09410ff60ae849f0bca40821fbc06d00de317a1eac3c7044a02da1d9c51f0a5a21fa1cac1ad03f90e3e3f984a70fdd0e2e00d803106710d9e060830e82ab0c1c0aa436586220d2219ec3c5044a15842ce430f988a1952185c45705ff0fec21d42e98bea17c45f442a1969a160c5a841b7807206da146c193043a06fa13ac5050069081617a82f3058640820dbc0bb19c5051e1e18f68820f0384839407d8ae2141c1bf851c80bf0b4c31d8e2e8093166405a859a808717bc2748d730c19010675d860c8023147c3a0400380ba0d3c00180430022010402f835b00760d541ac8f191e563ce41cb8e6d1e4602ec0248d4b1e7e147c788875f19063612024c05d00820044021800300be0d6c1ac8f390092136479e404980be0d6c02e83591e720d547958395193e12b425587431e323c8c1cb8e6d01760e2479b803b201a3c440fb804905a6059c0ff87d91e12128429c833f0932217a024c05d00be0d6c78c83551e563c440c984ab0e860d6479c8f2304220e2479b83170076049418780490cc9017e02e84ad17f237641ab83531bae37441ca83971b2e373c08384d90e86376c212805f10b618dc3198dc903ee0b4c3ec405f80ba376423c82e88083017400884ad00860d3c02f814700fa2fe46e583d1022a1cb402082f71b9e372431987090736365a03ec34f06aa01f402e84ad0166029c6f7834f06aa06dc03e805d095a01041cd81150c6506de1a7835500fa017425680b3014e37bc1ac805d1e2e39ac3968f0f05ee1c24790414780be1ce203ec05d1c26324202fc4df0022010c1a780411d32004403e834f00860104709805d095a375c0018dcf1b9637240c984e10c66011c0628027002e05c46cb81f706721d7c28586730d4e06da024c05320ee032428c833f00be1e6c311829b01de012203ec34f00860044020800300760d6430c805d1e2e384c2708f0f03263c84060821100fa15dc28a854d073614647358707019101f6060805d1e2e05242568633061608140ff8e6a808301741fe835506b23ca2008c07d00220cf426f801100fa0cf40a3805d09aa0104094c5cf0b92113a020c01100fa010419e814709aa175430c8859069e02cc05881290aee15ec2b8854d0c02167c296412989c20f52020c34f004e005c7258859002218641a78e1300fa09d402081151bea18cc2bb85150a99010600884e1069e114402083210006049c1b3867b0f06384c1e88df70c32010c74c81290c661484305884905a203d43fb4275869e21640088e1307a21864020807d08a202c401287c90f8217bc305877d0f0e1b6c34e848f09c23a64319830b040a1ebc16982d105921e8c0f28dcd060207c40fb8e7e8373127c6ac4129908203d47024041869e01f40088a8d0082010c1ac834f00fa004400184e109aa0eac70986190252)) (q (ReplayFast.packedGroup 6 0xb240ae8c3b05761856175829e8bf706b414e89e6856302ac265429f859200ac0a8815d0ec6062401280b706f212f4213428f94b20a7c3b3418787e20f8c05b4151830e05441478bc483a70b2430f815d081230ec0e98763204218142f681a0851f12a40c3815116fd061e1588bcd056217ec3478615051e0ac40c38255047e1b240d686cb146e194e20c841b0ca51b260c385e502ba128c6178d1f0bb218542288c810f660a3c1588299123d1856347828f0562061c12a89a9035a1854533468f8562061c12789f68b1b295434b899a85630ac40c385e5051e163423b846911fa2114421879f02ba0a64251458d830e095414782b10f3616342548a3d0d1e2602329c1ad0ca61b22158c2b1175d1a4e4a484a712890ac60ae81870bca128c15887211a3e0a3c2ec858d0d26114423b84690f660a64481469384aa1a4c3b2c4a9130d1a4e0d684a90c2a290a2c6c187049e321a158c765030e1794617828f09d609541588c63094a1632158c4a50d262d5c1584765830e1794617824f10dd140e3c9850e84eb18042f381a38a0609d20c3c1a3179a25e43b28b59051e068c0c38183120d1d964bc8b59030e30bc1fc828f0346057416184eb0eca1cfc5334b59834617ec3b2825f02ba2ea41488c3a9313057415d41d383a630ea48fc97b08e22272483c90716b2119447b47658eca0a3c0d18b7513ee11c414d891e8ecb1d942488979834617ea3b2c28f03460b244fb8bad02ba0aec16a8297050a2c6c11e8a6681b3036428742b1835a0ac4639458d92f225244c483fb0e7d13060d684eb0ec9074e38982c902ba1c8415d876309820bac00e80250b1a074a5abc45d08d22d5a631c45d08d225da5cbc15d118521a665086c885cf06b412082e6830f0b24015815d030e1d8a349c5f10be629120d1c4a9175e2e2c27581a3051e0b24015815d05861d8c5218187185e2d941fc845d0e7e0a5c4f341a3975e0a3c25482c902ba40843b181a3004a00740e482bb0e2600ac57b898717162e5c521828513ce06b43498b8f0b1a15dc434837907ca128c213839d0bae215c190852d00862e125cbc2c902ba09bc461428f851e2e5c5e841878592057481081a30e4213040c38868972f12a41478b908d3f16fc6a846938d2607e2337c69f0cdd2d0e253899a81b319e406c46cb89d634f22edc5db0d951cfe2f9873e8eb7106420d875a966f06b42f88ffc932f182c7fd8d20920f11c422b8906904715dc2564295830e02da147c29502a22f1414a828f17991d961208e748e270b2401788228d63265c253897a851f0a5414785fb975a129c5ba437d835a090420182e78bf21c4c32c429f8bf20904389428f851e0a8c3908e1b059217a4204815d0bfa318c12a84c10c3e086c68f8b0d0152063c16485e9081205742fe8c631a3e0a660ae82c906fa311412e428f82ba13ac14a82c9053e0a3c14c8c93185e0fe42f085e5030e00ac15d90210ec60b9c0e48025016e0de421383c70bf6211c3658a67172e27dc3588758853f0a7c12f815d052a0b2430f8c2f0bc217942088b430c6a00ac8108763188a07242c6886906f2109c1e38765108e1b2c4d48bc70eb206b43568cb2908f2cdc5e7429f852a211c14f89f6992f090407a8264852b0a8c14a4c938592187c31a46b1848217e43584c878952279a641c6fb080131e634e840098e712a435f4c6f894a12a44bc4295852a2eba365c4eb0aa907f60d686cb03f91a4e3498d20852b05742f482c9052a17f468f84090946386c1be8c6304aa09745868c4519ed318e30f8d170ec50a560ae82c9185e179442382951185211e164815d185e17943b1801d08220a7442346938d261d3a622c0fd011a05ca61dc15d0592230a617c15d094632041bc84c897632ec42538b7a985734d46904c278482308e0d68d50812302442d6409b845e026a605cafd143e40b446f486f895221ba5d4c2c917521d8a209c61f0ec64084017803308260682436c5f110d9300e3cf8b6e88eb11d45994bf38cba1bfa0a8c54102a12f8e20585e682d305a41364b4382ba0b245a14bcb809a05ca5d7c4a509522daa461d02111860aea5d5c22f0b552ea600e802f108d2d0e2f284110ec600744234b378b062f1a586c2f320512c163c1867d0a4929965328882951b11a4236847111d911ee23d860c94a3129c2548a508e8b11a42368b448e731ce45c847098e121d12532c46b08de2d0a51acb7508e62cd24f7ca6508ce28ba32fc65f084127864f08aea908f040c42349e188e62b5a4cfca3708da289a48ec4a9094e2c12441c91d11e2119c4804881972212a45e8486796062b9421b8b268e5b219c396886f894a2782436c4f10b061bda010c075004220f20a8c151061a1f62435c25d057121a601281a503be02da0a8c1510fb100ae03a802b0ec5219e39689e290a717cc2f78a7290a313c42c18554908f0b243f5483d85760af403b825c906b01d403b82bc905b11dc22e847311d1209e052818e904705643b148099012119423c8b36901323b4230890684bb096c12e80348feb17cc2f88a168fe738a43f247eb82e6031c0c747e9845e251a3efc22f05f11f662f5857b09591e062ff825505920aec0ac87808d97162c365463d845e0b2436586fd03f2072431e82b88f7706b43bc841f1acd1ebe5e684a917151e763ce879f895212945b3479d8a0a) (ReplayFast.packedGroup 6 0x11fa143cb8b08e207d414384a712290b9e0e9808105120b9c4c381f50bfd0b9e0fa82e7073e1c0c201c4190ef10e7e0fa82870ca50b9e14284eb13ce06b434f8ffc8513074c0fa828905ce0a4c82642e785262612144c40303a60a2417381f504aa0a4c1cf440383a60a4c5c842e78102074c0fa815105ce1164331818508050b9e04081d30e2607d40a882e70e4206141be47218e42129c22b8b948e4313ac4f38b3716c90b9e0e9845905cd100e201845708e2242a0fac25503e91c4e14382890d931b2422b847112211b2e23288fe8d93240c2328b6489832b9c23288d288b30a4c0e944558d961b2423784591675104e5c6893308b22e9217ecb0108b2238a144c28905cf095417e429989820e820e9c2990102104c0e982e708a91a5e5a1898088ab17fc4c342e782a204ec0c2845483a7104c14c808102a206140a882e70276074c5c584711261074e32981d28d1f10643a9465388e2129c48c44d989b211b4238889689b325bc23c889888c711b423c88f488ab0b9c1bec37d08ae11c444d437d92ee119444c42e786fa0b9c275840396be119447e42e785ce277c51981ad1a790df622b8471121622bc61388b485cf17c42328d2911590a66040841305ce26e40a8829902a206141be8697094e2e421becbed05920574461823f1406194c5c842e785ce0544209808106fa2604201813b1685100e173808108260df44c0898f0a9611544b9437d82a20df409d85ff1276251412084d886fb05442a58987030a1c82173c15108260204173813b06fa1c9c0a8813b0e0606b43ad437d83a62e2a173c15108260204173837d0a960614389437d85ce152c1be823f1846277422a89ec86fb0b9c2a581510d1e06142538b4108aa11bc48242e797160b9c11f8c2313cd0b9e2a58b8b02a21a3c5b589e7030a13ac1be8b650806118c17388b28e271c4c485845511dd1c86390889b08aa225a390c46f08b225c2389c46f08b22ce2365cb631202118c59946c991e211544874413849e0b24209826c8d5b26144c98459114d1a5e5b48b9308b2245a289c51304c518f608d844a8bf3287c46f810f15f9176e1aa81308b1b17cc53c428f83920a3a2c5c15d0945104e164816382c6230a147c36f0aad099e1f4836c830f214c305408182a2062c0408187049e095414782670b1a104c253863c8827129c4f2428f851e061c12a824f047e020420985db094e162a2edcc23094e13ac4a485f30e7e10543a9458b89d626fc2f98ff70ea61df420a87748827061c1338080851f061c040824f0bf1099e304828e830f061c0408267171618d4209858a84cf061c2ed84130bfe176c2538081030e104c31a84eb04ce27d22edc1870c6a261c2ed80808b1b16344f8463d93021a5c51e463582a217f631d85ed104517ee2538bc0830f07d404081870bf6162c2fe85ff894e26822fec4eb04ce1c0a2fdcb8b0bf3261c2edc4eb04ce279a2c5c4a713e21eec4cd4267835a03620c3c08103ea099c2538b0f1782129c4d084a7030e0a1452d45378c160c7e63c878684cf261c1428af7171e290c0c3c22f21a63fda040c081030e0544133829982762ffa133c151031609541278a0317220a3c13384eb17d90a3e12a824f0bca0b240ae84a300f22c340588299054d099e2538b9307f60a3a0c3c15104ce04ec0c381510276093c11f854b09b21c0c253831e89b3279c6a881ad130d099e0a8818b04ce2e2c26c87270ba2054431b88230592187c2db8255047e17940ae84a3072605cc075818504ca1b8436d869b0df6302c1808beb045e26ca26cc24f13f911fe25389f084cf05440c585d102a218dc411824f047e11fc13384a713ea1b2418fc9a1035a14dc5a042678ba218dc164861f0b6e093c11f85e502ba32042518cdb072605cc07584d50a96099c49f831f0dbe099218fc6791ade25d2133c31f065227740d68c2b04cd133e2c184d886fb13ac597837d144911fe12a824f130e074e4f38c27148504ee25d87208103020409d81d2888f26d40d689fe83a7074c0c5815083a7074c5ff439f8e86129c5c881d3177e27cc0d689f302a2061448b863d01ea162a09dc15103160a4c09d431f9d1e3d6a09dc1d3030e11fc0e981510e2617f430f82c90c6a17a40c2818902aa0f2446182b90a7205940e48447097e401c18f839f0642176c253813b176d11fe5c58293059211fc15d81d302a217f430f86350bd21c4c1e48165088e12fc803831f073e0c846b586ad171e2bdc4c385fb0c7911fe2678150888f11fc2234537865221a2267c18503120552040c08105f9104e2bb81510c760b240ae8413004a1d8a17ec2fd172113061e18c1688270b240ae82e5057640840c484bd19e90bf65dd81f58592057415d902104460a7a040c151031602020c3cbbd094e2e2a040c081094e2e2c25381510592187c347863516ca100c2678b350c3e0b240a88635171e2bdc4c3822f10962d9434785e9005613042ff878105d6104c16a818702ca0bf437d86ff0e8e1d5c32e8d211fe635ac190839f06de31440fa83511d0513061648a43118617e4260816304da279a267cb8f15ee261c11784cf0b0614dc5c244cf8c6e120c26784cb078e3eda040c1510592187c3478635177a26845b58b0f178208bc3648b41010235ba364cbc113422c3c11786370906133c26583c71f6e160c29b8bb68d1f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x398a32dc65b03892ebe09f90e0975b2e5402d8e57018a00f4033866520e241dc729821103260c140df8e6704de0f1c1e28e651cbe3424184817d02f2108c7268cbf1c9d2ea667c8d95172a00f45d2c0c300cd2e561ac8d94951b07c411b46e380b21a0c37181e900260dda1c6c06f1df500060e286d120ee00041c647258a3e0ee48578be5068e0f660098010860b031410f835908590bc61c48e5a813b027472c81771c9e06240a3409d8786024c04e8c3318621d542d1830505e216942a7856105520f6472a8bf70e4928260a08d9506b6398a47bc22716c6168a295c3c9027a03840908e4f02ee3964183867502a914a628f831107720d32227ca09089d11d6295852888e711cc71683591fa111ce1a883551c85074e0e98475151a11e423988f68af315e45204b93964e2b3416b8a7296fb29bc59182d7158d2dd64b6889d92aa0b5c4b244039176100c472446b913a11aa5b9c65707b124064808d8296db07645fa46778cee0f625b4c9c1129606b452e4b638bc6157c1024b5989522f125abc4c71a5e02da5a1ca43154a0b5c57b4aaf955e293c16b8b02967701e403b878e966f08bc1894b319fee40ac7f846138afe184a58cc2550f252c4603b8075058a3262586c75f1ad52c0603b80790fc52906167820293ff0dec1ce4567844e159a499c5e90bda27fc4998b8c92770d6466c452d8a5a1532480c3591ad9209606180c11a65112e0c9819b04c50f9e2f990830cb10df62e182628587057416141d9883617b44f3844b0bd618bc2f4862d03b223e44808a2f104a22620ecc1d9025a11dc2f485eb16fa0764266844b0c5e18b460081ad104a11aa0ecc45106fa076422585e916e623dc2f58b6d145e0f9c49d437d948220ea0ecc44b03b2240c2f48b9108f22cd20ecc1d90bd62d6c2f48b63089628bc1be83e78c5e18b441241d994aa15242f585e90a762e3c5bf8b8507ce2e4451781d9130d0f9e0c483e683b317bc317862d040607240ec847b17150f9e31383e7016d2b8e0d68e7095b7064c568c2110191299609e8bf894b30eb4257444b88a217242e78a59027a112a52cc41b16c9210e4218d5306b63052421c35306c2306225fc5f310850f9e25f83e6923711a4238891a94ab03ac3178d30948317242e7805d089524262388908926703d44994a3584860734159447b89e2160c23d4a2f835a140a2acc5590069289e1c0842692d725ac59281cd150927964f290ea943f187431949f39ade11b43af4113878e044a4f8c6b321aa073a4f7c3ef073921a603b822510d110b61dc842c86273fc416b83128b3f171421d42b5856a16b2089c2270b3d035e06b811293db06840f249e5a1e208ca4f0c21d0d4926fe18b83b1068d26d601c8064934f091c1574239832a07c411c499f80de083c0f890548ae70b4c2b985b69337038408e400d801a264e00986e2922b15bc48a458f8776163a3adc05700b209ea367d0990c8610143ad40dd81ba047a281c6cf0b7a140a367c6cf0c1925e60608e4100cd2526162826c913b24ec44e8469113111ae4c289a708d6229a49dc47708e225ea356c37d0d5912761c2849c86cf08441b3491f962212a457641d783c2075c0a8491780aa4462184c3b1062e0d12182c309060a18ca25ac5610969245627d856691eb23d437d490f8182019a485c5491e3a1fca483c5f120850b6616c82f8837b06f4292490582ba0b2415d48f58dda23d21c9c39302e523d612182ae8dcf1dd4373827a909712a442548f1909623b62548870856b0ad430648e38486171a467c03d1a22303a462c3ab095d22be674806684ef091c16b82768397064c0e5828c915b023c60d482f8ae2357a0ffc0bb03fd1d2602c882e842f085c3a4489b8a3e0ed485581c4910701b4686479f8f3e0542437c2d30b6d21a606590b4908b15fc800484398d2183241ec07300f20e8a416c07500f2128a2acc2570ab120262eb85d901d10086164807500ee02b44e2802089ff13fc0d2473f966a129c5a0447f8e7e11fa3a1c74316591eee01a815910790ba63028be2840f0ba410347b3897632923cfc61f0592323a3cdc1f105f11e4e03a807720411d9e03c876683e707cc0f881f71d0107ce73981f31e9d020e84080828f030efc264477985ae2722144c15b0511116e022845a8ecf0c6401a475b819e044a3a2c8c508d222fa39fc99f08e61cfa2d1c2270b45198e33189b88e872b5416b8a7a8e7f28945138469145d1abe3578af48e430b5c568471389522d12381ca8b039a2ca210cc0d104311a7e41688088d2f3e847a981f11f2d198e5f681cd15a9156630285588ca703ec01a425984a2094c01a425784ae096213ec27d0bcd096612c803488eb11d44738477166111d6238846911d9074e532888308ea2dca015c02b03a517fe824817288b31164260c745146911fe4f78a4088cf11fc5718af508ce2c6223fc9e108da11a456d445996aa2e442338bd088070b5c467439f94862a947f88af685fb060405b42e7828a05ca14cc2430482282a0b0c19902c10a26208849e850f11b44f342078bde2e820eec57303ba0b4c10341d385fa2bd2015c4c108ae130423888d4804b05440c5808108a2054416481d304aa00ac0fa82870c7615dc1f784e503120a640b287630576009442b85ba850f074c0fa82e70d2e02040e982e705122e2c14381f50806) (ReplayFast.packedGroup 6 0x3452072c0ab178a00447338e5300ca39340ba806d1cba015c5f18023005200bc0e390dd0d9a039409c907521f2108c2188e55055239940b081ed016e153c2b08e5f062e0ddc24882b0838f3974011802903730e9c1d5843481572f140088e671ca601940a588091c9a05d472e8be3019a02d411382251cb2395415580ab01ca055c1db83ab0922399473084cb21121034666401183ce39741dc8e530a3e0194726817500da015c5f188870d06418c38881b9002236540098005069a043c4cc41b99cba0ee40328e4d02ea2f8c0368e530a3e1b4209cc0651c9a01b40ba80cd17c6015c83640e580ca39340368175019a2f8c02b90da81c7243c00281be81571a8c5f28199012709cc0df40659cba01940558e671ca6024c1128e551cae089c72c862104de038472782ab178a038c1608e51040207c444e8238812701940558e671ca601640708e4f044e39641128e550556066472b8bc5012602d40368be3019a00c43598be5212a41d485d81d502ae0ec42a780e4815702ac72b40e58922356472f40ab9ca62f140558e6507763654049805901c2393c0368be3217642bc44390631cba147c00886d100260014137834d1332108c0928120815725f45e28d95012601640708e4f00da2f8c85d8e5d0a3e1c94368835b04de398c50487508127019405a80a901c2393c0728be3004600a4049817902ee399472c88571cce365472b8e531cba10b4182835b06aa39847318e5b087e0e243b740659cba01947338029004602ac05b8e5317c602e467c8b95085a3652032c029004602ac05b80b900ca3964729805901c2393c03680e501c62f8c6198c31038e153c0f48e5f037204e438e85e70abe2d8c72a826f033218843598be5212a43e485d81d5029a303a09cc0ab037216842d28c311866038407180e500ca39640e381e91cbe00a401180b70172393c5f180cd050204e417a82f305520bdc72b823b0da641d42438e6508860eba0dccc311866038407180e500ca39640e381e91cbe14640dc8e5c83d315742b081390bcd071e05580651cb203940718c33186211d42d141b98052008c05580b70172394c5f183b119f22e541878d9482730a0410240ab9cba02ac7308e5303ce06e472a83a700b20384727806d17c6071c73383c7078a399472f8179093204e20e3c199074e03847278be30022147c35d838d0e2205e40e38e65062e0f0c72f40ab83ce06e472a83a70156019472c8e5301c2393c5f18029089a0efc72e8e671cca147c0bc838c83cf36540608e568373019472c81b904fe14aa0dcc3a71ca601640708e4f00da2f8c114888721761a0c8429063215e07a40b08e6703720ef472e8e610a3e0f640e3c6c31b2906e60708e4f00da2f8c1d38e5300b208a4842868303d2058473390bb215e03340178e5f037207b415484871cca0efc72e8e610a3e44246ca41b99cbe0e9c0368be300b21a0c0f4854f1cba0c5c1ba4161874e033401783c7078a39747328e5f0932121c18b852880cb394c02c80e11c9e01b40718be3019a00bc16a817700ca0cec2c7908502c20e9c1e383c50d0639747328e5f03d2126424383170556264c1bb41618b1e4214032833b01c2393c0bb82d51ca601b407280e317c600bc6198c3102c2146472e81c71caa079c0dc854f0ac2399472f83b709321b8a0e3c17717c60334018819905560e34431815707621acc2488e5f212a35642a781d48373079c2af85610bce128c60b41618052008c05b858f210a019419d80e11c9e05dc16a8e5301c60334018802f0e3a06e40b08e5f0ec2079c80e8e550922071a0b0c0650372397419d80e11c9e01b45f181771ca6016407180e50052008c05b871d0d0607a42c7908505aa0334017831702c2079c72a82ab092e055a0b0c059186630c42a783770922305c2f3855f02c1305e22184ca8373019419d80e11c9e01b45f181771ca6016401880e301ca00a401180b70e3a1a0c0f4858f210a0b54066802f1cca06e472f8499090e0aac72a81e7181f153c1bb83171cb906e672781b90ec301642a7856102c3058472a471d9cba0eac73083f30b41163e032833b01c2393c0bb8e5300b201b45f182290b1e0eac72e458f80ca0384727817700da2f8c7298059067608a40148023074e10d667c80b68677008c01480b9068e02dc1e08e6080cb0384727817705aa394c0718be3019a008c014802f1cce019405c8347016e39841df83bd1cba399472f851f09320cec3b0871d0b1e10d44c9c54f03ce395219dc3471cc20efc73283bd1cbe1264842815280cb399c0708e4f02ee394c02c806d17c625f485d90af00ca108c72e851f058f264c1a6406592fa3974729851f00b20384727806d17c605dc85d8b4b215e0b1c0908125141201946ca42c79ca6147c0708e4f00da2f8c0bb833a83cf07b416381e68a530ddc1548528981715c461f4bf7890e397a5f1ce53177b084472b43af977a10442654221875e088485d434781863652032c065000e0d1a5e8c35110c12f36139828c978b03046ca436586ca396a4bec3b91cb908b61b5822c838f0aac0ab400982f6015c1398009217608d45f2800f038d0026004800b12f92efe2d380c5041a088c7298e551ca2218c8118a8c93cb046c7264735841e07c44f2873520252ef62b0876e8a53153c0f643b5876a14a41788e5e97770d641ad8e6109a6)) (q (ReplayFast.packedGroup 6 0xeac1a28013037e09bc1e4400d800e19947298005084636541ac835b1cc2398c05a843f001a3992003cd95000202e400480070236049450490ee800f365472b8e53000a108c000826f000e399421f8e6306b602ac72840078422365400083b719f22e5407280e3000e2fec35d400d876e41c40008d9506960d6467c400580120012000ce5d0012000404f809d001a108c002c13d0239000672980051cc202d472b82111b2a2f14004830f06b6398c008826f0002393409f811a8003000400881391cb2365472b8e530422001473080b5178a0c3c1ad8e6302fa39945dd81491c1d01d61378009024a042c4f24011800200147308d951cae2f147298211016a0044733830f06aa396c03a8123113633b2091c1250012108c086816080eb394c0028e61016a365472b8211038a41dc33286bb0e2200045e2830f06b6398c0048063000e0d3421181231c9a05f403a4123827e0472000ce53000a398405a8e57042236545e28009013a00342118123023a09bc0928000816b147c05a400d801a0ec40a68e5e801b00147308e571ca608445e2800d016905360028e611b2a05341aa82f0829b00147308e571ca608446ca8bc5085a02d204ec0051cc2027405ac0111ccd02766ca8e571ca639340028e6104222f1421683b9001a0d6c21184311cc601d673284d30f01001672b8e53042236545e28305016a0d641d58e67061e146403a8e5500ee089405b805d1c9a027400280710f2e397c2a4833c800b015435290bb122e358c3328be5000a43bc08781be813b05ec0b38e5880eb394c6ca8e5704220eac5e28359061e14641828e67016a00240cc81571cb2089c0c881671c9a2ed403a80791c9e397c0bc83171cca2ebc2d1809d0a9e1b0438d81d5029a0dda0b3cc33186205d40be8e4f1cca1d542d885af02ce18ca0c8ce53033201bc1d58d9506b2395c1088bc500aa002435290bb1ac619945f2842321de06fc092810f02c1055e729819900de0eac6ca83591cae08445e280550012055c35290bb1ac619945f2842321de06fc092827302c304747264157875636541ac8e571ca608445e2800902f6393409c81bf0d7641dc332890f21de001c092811d08462fea09cc17b1c9a09bc29540e7841e2a32072c35917490336328866a816b39747288bad1b2902ae01e80b900cd02761088bc500122d2c5f290ef01c60494385826f0235019627d85168023004472b40298282047408d843d088209f2008c09d1cc62f142d983c10022019472a86650052394a04ec0cb0b660f0411640659b2a0194033803d1ca101961ad8e5c8053002483b88630c42146413783c91c9a09cc72c8227060e16742a782168023365406585b3078230c403b822510d22ed40018e4d1cba00a4731870b085243bc299801080530dac1e840118612397c19e851907120d92004ce5d0022393c00483b707620eac7328e5f1cc2126c8034009804600a40558e650012033473383c7016e33e400480cd1cce03940558e6501ce02d47298e5d00ca393402b8be3172a365472b8d63013a1c3c38890630cda038c08590ee813b39747298b950052008c0668e670156399472b8d9506ce14640328e4d17c6015c05a800901ce03946b1817b1cb21d542d783c7016e0c241a28e5f00260272066ce571cba394c0558e650012008c01481911b2a0c147304009816a394c72e80651c9a2f8c0f380cd1cce147c0048e590446395c72a8bbf10c6398435d87110769033605a8e5300ca39345f180cd044e089472c8e5502f609cc3b840b59cba019472684291cc6108c72980ab1cca00447278023005204e46ca8e67016a064473083051cad02d626a80b502b6130a073c023005202e41a380b7077e3982055ce530156395a072c0111c9e00c4017806f00e239540728e5e815702ac6ca400d8a3e0032055cbc500ca39340be8e5d086200447278be3006200bc006851f1cce02ac03780711caa397c11280e5878a15840f6815f1ab102ae0328e4d17c605f472e84310022393c07380cd19be08d4092870b04de09cc30c8e59060e0a9c113894905d90036626800d0699004672e80651c9a015c5f1806d02ea394c72b81b9178a14640088e6508620edc3418711058d00460148e570156008c5e28011016e397407280e9875633e2072c0e51cb200a472b80ab00462f1400880b700ca39340ba806d0296015c5f180cd0062006c86e907502c209bc17a82a904ba055c0748491081a0ac2072c0e51cad00460088e6700ca39340ba806d1cba015c5f183a7078a0f1c1e086831cbe39947308711038d06e60088e6700ca39340ba806d1cba015c5f18e57178a07a4341871103720f141e383c11cbe399473081c7862e10c45ca83448373395c0328e4d1ca606e41398e5904de02ac0a580310036008c01481c700ca39346188c33029620240088e671cae02ac0dc826f1ca609cc72c82051cca00a401180b7178a05d45f1806d00ae07a486e9075019a1c7c17a856105522fda102c029004602dc018801b005e1c7c38a88f705ea0c0c12e855b075e40820f4c0651c9a394c0dc82731cb209bc72b80ab0022399c0a58e5d0062006c0118029074e0ec405b8e5f0e3e15840e3c2f504ba08120dcce570156397401180290372058672b8bc50022399c0328e4d02ea01b472e8be3019a08d42118431085239947318139878e) (ReplayFast.packedGroup 6 0x11442f7860f0f0a1a6c1528003014e017409781330076034c0c7864509aa133424140d381220a94053811508a217bc30787850d3604cc097803b0a36063c26a86450ef61df42e9800300ba014c1b482491e763ca41db83111e42084448780c10cca41c420688611e0e10ac0b2819d0eea39ac069806b0c45092615280a7022a024422885ef0c1e1e1434d8133025e00ec0c784cd0006231208ac2a5014e063c04885d304ce0b941c982a50f92045442480f301da03d43fb8285101e17dc3d0800300ba014c23e885b07f6043c13e8f151b960d043228f17018622bc27a82490dcd09f604882670ba60b941c982a50f92212408a80f50fee0a14407847d10b6043c1fd84cd01e617dc228800300ba109c13e864509aa120e7988a591e69109e04882670ba60b941c982a50f92212408a80f50fee0a1440781bb021e0fec07980ed0bee03ac3d084510006017402983410a3618943338427174a243c1b58f20884f0a1440781330d3207a41e6881a8727174c25a809085cb12d443d41158ba6024422882a51052212c438847d09061f24424885b07f6191408a880f021e04bc34c869b0e561c04210832112160c0208ac091109621c426a8115054a19142e9847d0906216c42487c908a2008c00b828502061fdc1728699025e04d408483931d8210c476343938f42000c1c98ef101861e84001854306d221d47738eb5064e233a1c9c34108623b7c06088cf1d710b9636d876d094e206c43282c902ba0b941c9842684cf000c13340918006024443e82678a7620da048c52b04ce20a425b855510ea152427488890a521f943f980908aab152c25b40918ab2024437d83cb0e8e31dc1b644b78a56099c00185b910620a7414984b70ffe090473881ad0ae514ae13385430a8216e2133c2670aaa14ac2ae80030bde18343c3869d0ab215ce29487d28abf150c3de455d8a8617bc13385550a5618343c3869d0ab214a43ee4559880220a22aac2670006152429f88308a57000c419854310e5099e133852b111514ce16b879b1fe114ae0018549106d144e2bb8d1a84cf169428586090a321534338877d0e8e13a4286832104ce23c2152c2910549130e2f7858305550a960018837054a130c424852b0a2617cc30690d3105114ae26185290a9220843ea452985a6023c2bf820a8a2706146c9450f88ae31aa272c2d705f5132e127898884e709cc11e44c3830a23b225ac48311e1121e2748b0488f70c84210447383c64082231c04f1795115628e8565044a27b2226cc631316115c4bd44498c4e1392221c92b16650dc62f8837088830ba42ac443d8822103c01a40ab8afe02aa1dac3b5046907c6306877d0eae0aac0f88554847317bc2c18671086a1b7415587830472197406285a8886b17bc23d43d588ae1b2a03bc07707a91036036871687d7411462c885087bb102422443d9870612f425043d18702302a1ddc14b07750f0e2c08122877b16fc6ee43bb91ea0bea1dac597187d0ebe17d86fb0dfa1b6c3bf8c70874f1de44e7438d85ae269a1bec2431aa10dde107870c86e317cc52742c783da0b1a049c21d01250d961d88ed886bb0eac5e8434b8aee27ba1a4c61b0ae50d1e05d89b486770f1425a4021805a0082103c609040d0c3e16487ba860717c437b4229817a3322010c019004105d6114845481af05d406b417b80ae05ec44342f5817a330a04fc09f08e60d6c1ab83531c55027e04f82f506c20d7471a42f59f960d8c713409f813e3f32179c63b0d150bc60b583a085db0b5c16042c78c260542072c10f01c90b061238d2285630fa41ce42ab87ba1832154c10d0212419a140c5eb1d0909f621d81330d221cca04fc09f1fbd097619c804d074108ee5f48bef0b062fb211ac5650a3a08942d04229845208b62308462845308a42328471165d08a6473845711d1089e0278338842f078c0d24205859205743b141ed8ae212b2032c56f00c907a6123877483cf06b43a386db06fa143a0eac00b0bc232220e3c3870f1d06e621f899a83472a942548ac083332a8c2548abe83232f3c2548b8e82cf090c289401f809e007c19c4161820203ec0d14157809a1c620a6c2d715c904f60e688508273155433f82ac802313f400841238ae23e52088c03303ca07ac112807c8217142400540e98aee323a071c101079902d62c98590812b17cc52d80950522246204ac0e30bde2edc29d80b5176616f45a080951f150396308812f0d361e12071c47116d502e62368b6a816b17bc2988bb681570fa41d240a983161c2204fc47306be38da04ec2cf04a603ec136409986e2098a03ac5830b5100462be8516801b0c841f5400b87022f52004c3ad02fe1a92003c227016d00162bd85b68003394c5de80051cba03a400040059ca6001c1838d951ca2064c00080b90152001c004866520ee06fc137800b0d7a395c39a8e5501920014726800d19721d240ba8e4e801739440c980090cca41dc0df8007000202e46ca805500ea1a94183806f00da002c72a8e4f022206fa006c0051c9a000405c8d9500de01b404c8e551c9e0444343400980123942003ce51000a393472c80011ca609cc14690770cca001a004c001000f2ea472e40059cba395c7298211000a108c003866520e241dc0068009016a032400983488013001421180070cca41c40068e571ca6084483b80091cc2))) (q (q (ReplayFast.packedGroup 6 0x323a1f2c3f307ca02da1c3c38712122d6a205cbc709522e121ffcb1309522bba175c2eb016d055e1ce815707410f7625384a915610ebe57b84a916350e4e57984a9162d0e1e232845711f10dce205827486d70b542654345826a2d2451885f3068a27741208a2f12ea40fc0ee8b510ea6107c59a4345826a17b45a48345166a12a45a2863f04910d9e81889fc868b28c409a8b49068a1df436d8b3506ce27745179031094e25d4075845316810d9e59a82c9049e129c5cb8b40829b0574164824f118504d60298b54822b12ec1ee40539462014c54a8b350e2604544ee85f3001e0614479400f88e2003a08ac63b094e2d0430e851280a72d5459a8053152a28c44ee85f3048e40fc07a84a911e606145a2405396aa04d408a873f026a2a545188b3515ca116422b8345167a1df43d986ed00a504d654a873f029a2d2416885ed0c3a28c459a85f30c161df42548b450c7e1cec09a8b50829b2a540a68367145a08f4570436794622b941238ff70efa1e1c376869d055a0be40e4822f049625d208ac18b02290d1630685f3146107ae2ca8597016d05360f58a1303d6053453e41eb952a0b5c51841a1834207aa1a0c2ed1fe225c40e68b38861f125c6284015802a0dca180c1cd18a101de0e6858310a216645d54003800601da17ec0030881071e00181c68023000c0084275800609d20b0c00302c102d600180b4800f000c003429580060a52172c00309f90b8e0018b56856f000c2ad42a5800621aa13ec003061d09ce00182fc84cf000c3b342598006096212bc00304ad09860018c6084bb000c42b40b7800602da01ac0030069092630981ed0049086e13f8120831f0724125413589d62c34097c41503d104ae16b84be822b060c0e94085810a0e82086c25d204903c61e3821a81cb000c21e849d0069034e0018386816310045f98baa814f000c0808652812313c4267405d88ca039200bc32119a9000e001818b11e1003e07a904280070a94048845104ce174c08a80030f8217bc307877d0e8e003c3db80170f6a0fec02e87a7014e1dd41308cb30abd029e152800304ce1f042e984e90abd017600182a5002e03ac08a809108a220a413387c10bde183c3c3869d050a0f343d484e50f55014e0a5838c802f0a9400187b5002e0b442f68003054a003c3db81150122114441482670f8217bc30787830cba1df439586090ba621641fd84a7091210843dc832107d23c7481280e90f461f0c3e280238b062eaa00bc003054a003c3db81150122114413387c10bde183c3be872b0db6174c05888f10f4e1ed4483826507f6129c3d5823f08421ee419083e91e3a409414f400f854a000c2e9809108fa36da001c09108a2099c08a85d3014e11f409587850d361df436d800f0046043c0018803050a1fb400b80f1026a00f4134401780ba20a4048845104ce04542e980a708fa04ac3c3869d0006003c011810f10060a143f682fb0efa1b6c22580930d6e1bd4359830104221e644208109021a17c40298625080a13cc3ba824305c5000e00780230212043c08a85f1002e024422882671052174c053847d02561e1c34e87850d361df4395877b00ba000c02983fb01a603cc09782d1031e09cc0ce80930d6609f43128249047e09b213ec2850f2909ce13385d30122029c23e882908a20454634812a849313cc3ba412f9052000c0488451022a017413385d3014e11f4095877b0efa1cac3c2869b0f0e1a74011800f021e034c07a87f882070b2477640d38be2092409a40238122114413381151052174c053847d02561df436d883b025e1fc407a84a70eda09941d7884f102608fc16a8904802f02442288267022a20a42e980a708fa04ac3c3869d00ba003c1528023002e040c06982851e8e201a069c11504ce003c2e98091014e11f400b82a50046040c0c785ef01d61144414812b0f0a1a6c09a87870d3a1df4395877b00ba000c08780d30493143c1fd821d033a10840df8301007e071683b8665121d063e42a8285101504ae307812b0bde2152097c05d001e0454048845110520a141398806814f0a94705405d854a029c0c785d301220dac02e40d3850a200a04bc22b09850176048800f00ba000c069812f038a049c26684d51f1e3b1c0b680971cf9071626a8dfa825f0244007805d0ba611f42668829022a099c228800302fa10c442a883b0bde183c3be877b0e561b9409780eb01ea1fc4142880704ee0f34409412f894e12cc39b90af10c20d141ff842081a713347c18df3024e3b040b68e77012f00e4257405d856e01741d583ad09aa3e1a02ecf83076e13547c7400f822a024422880970bde183c3c2869b00ba003c6e58f15054a000c053812f031e191401d84cd118a3c5a04bc05d001e372c78a809108a20a9400180a705ca1e140c786450d36133478b812f075600ec257400f84fa025c050824904ce034c41481150c12024422882a500060b943be87850db61a6c097803b00ce1994333907707ea0714064826f1a32003c0c9819b054e206432c866105a2093c07c82d51312129c42f42e584ce04542e9809108a20a94053812b10aa11f40c7427d854a029c0c780d30492099c41481150ba60244228800308fa2154420812b0be21dec398830b06ce166a124c0d3022a174c133809108a20a9405381330d22063c3c3847d02562152069c1150122) (ReplayFast.packedGroup 6 0x1d6c034887f16ee265c2aa8b0c80d303b45bd85f3021e3fdc3bd86e50b8a09ec0dd875b080a101c3be8757132e2c3462e804b00ba191c03480f881db043c7fb877b0dca0bb43c2869b0f06197433e85f309e206f401184350b0601d429281bb20261b0402e8133169600ec5d240918fea182c3be8747033e03b450a8a131ade286c2988a13142e1fd430587830cfa2874048853f144103b630480ed02c20a9a076c6090fea182c3be819f09161e0c32e867d0e8e03b456c8ae715f635bc2788af903e2097c29f8aff00ea160c0da852306b237a2076c7f50c16067c3bd87310f0619f407688d311ba234408fc3fb01e713c4020833f0a4e09c418540ed8fea182c3bd877d033e08e42f6860909161e1434d87310dca1e0c33e872b021e12e416f854d0a160c241fd830b00b60e4c43f8add05a214a41eb80eb01da03cc1e6826d150a25ac2f2823f0bb2094c16084f70342047c69243d78bb610821c9c25f0fea182c3c1865d0cfa1df4278833f03d22b8453e81b5079a0374788430995de2bcc0488ad685bf14fc087860b0ef61cc43be874715ee0c2c16f8add1ade2c7216fc33f15c908e630482a6833f14ec11c8a17142a0fec1a787f50c161e0c32e867d143a13c41a180410a92288421a8583098601d4107819f0a4a03140df86bb0cae12a41eb42398a760d3c3fa860b0f06197433e877d0eae15241c984cd04722bec57f84f10b06154c26180750a460ea418480c5202108e61c985490fea150c305877d04722bbc58e83fb09d62c340f48321150a0fa478e80248473182c3bd87310efa1d5c2788587021e0ffc21a8553039208e457683fb087207a42558a8307fa124c58342398c161e0c33e84f10b06149402c865d00ea130c062843506861dec37289970472267c16f82c087ff182c3be8af316420fec58681e906422a241f48f1d010107c646a843113a506d627881bd086a160c2618075032a07c406282331c8a06d21c9c54907fe150c30484890fea182c3c1865d0efa1d1c1c98075079616e41b6458789e2234c47088db07f6161a1f9c5ed07e516e61908d6b123d163e2c7860a8b63263442e8aa68b2316444d5458783d208e21a1c4f10b0e0d0c29141bd89e216240de43418ef61b943be86ed087a0d0444b45af92ae008c549459f93222174556459d931a008c5ce4599879a10b22cbc18f086916564908b9905da2b0a216cb9f12520bb4564434594da29a4535809114910aa6304834480a71824029405780ae0aa206dc0db0d9d0ade30f82b6839701640e5421f80aa22ba0ffc03903fd082610f842c8023082400842a5906a0a92048c5f5012116462998ac48b1f1df43ab874709d635ac2c6c321051f092c14788ac8ae7228c0408951131e0bb44af4325864a13b4286455f947a017447e4465962a11862548af0884f109c22b84711181109e45f8465152d058629485310a6a05821eec33500a30234028423d96fa08f20b0c29b050a05841ee8427171e12a40c58bce884f0f54213808117b9109e2c683d514f2182c3bd86e5084d112e2758753082a171a213c93516562e9c1768ad287bb0a5c0b08609084e054429d813b068a0f740408bb0884f16343008427171e129c225849d08c1112e2388419125e1d4c4924427884e112a2aac04b09ed125e0a8844b889612a45798a3f170e260c21e8aa088c32ee45858a57156a10f44ce43dd88da11e447f422d845a2cf422b8b3482c30a140b042758c3a347c204827482c30a6c0b0422d88c211b45b2416182c214ec1ee84970c120d14116818b0aa9125e3048345045a125a1eec1610a7618241a2869f02a20a5c1ee453796b22dfa0b0c29b02c214ec30483450a6e0a5c15985558aaa0204537455581020dae2f9860b0f0e1a741b589ac8a6f0acc24bc18b07bb11041ee8a4314ea22ec194855487bb17cc305877d0f0e0f7434e89b3061e2ca21eec6ed0e8e35bc28d42b388da11e4481416185360a5c0a8853b0c12123c0e98601068a0acc20484970c3a0b4441385ed0bce058413642b387ba157421585f30c161df43c387470dda1d5c34e85370f3a35bc159840114fd14de48f8b3115721294559436b85a22dfc59184a7045e0dac5d9437186e214da187c22f0e420be2159c24710ba0734159830f15d114164b3895912ee0bb444c43dd8856157c28281cd07b9157e60181cd1532129454d455d94a21afa2adc22f13451566087859f1a450bfe08782fe8aab35ac33c8783148611c4308452b947a26ec4a28a351409144e52e84a9147113de372810f1a4609ec0c9821d01921acc31284f7080a171a23ec47d0a25146e5c58aa515ee21744c3436b86d60be225dca63095228fa24ec4bb0939144e20484bb0d110f561ea8b6108e22432279c51309e628da289c46908ba28ca287c9c108d226ea27ec46908ae27a227ac21112f105660ac803489e7115c52344cf93fa274c4e6893d10ba26f222cc5ef08b1132e5bf8471124d12fe5c28471125912de52f8469147512d642e8ac08883110453744b38e0625b2257ca61095228f224ec40905121e4224bc5e504a618f2241ca6708d2290a23bc6090aee1e7c29f805288b317c42f98a4a889705445e48b1714c6269421e8abc88832c8c5ec89ad158e10f60e68b30886317cc1208d44885731bc358442792362dc423b88fe881b15f410543f385a2)) (q (ReplayFast.packedGroup 6 0x112a02bcb7f00d23fdc3be86ed00ad01a60348b7e812f2bb44b3866913a1024644f885d118d01a62f9858e802b01a400a8a7480d300545d18091047201a40b08459002a182c3bd87311716025c49883fb08b2182c3c2869b0ef61cc4372877d0e56182408782ed0616150c245853f01920cfc1eb80eb0b3103264b98a91169e0f3411780dd1e45025e0b085f9164a0c2c19f854315bd024600a8ba3002a08e40b084590c161dec3728069012218242a1848b12620fec0f7860b0ef61cc412f810f061604846ec8f111e463c64060803d0422067422f86a90c9a41dc33380c9067e019a048c8fd15e22d7c1768a9f079a03ac2af40698472058422c80150c161e1c34e877b0dca1df42948091012e036407180690c121164305877d0f0e1a7406c877b0e621b94087830b01da02045e9833f168d03b609a833f085903663768b9f131e2e6c27480d90a66020455540e3802a08e40b084590a52182c3be877b0dca02441fd80e31252248c27481e90102232a071c0150472058422c860b0ef61b942948091012e15245ec84590c161dec37282ed0f0e1a742b9808108022b3a04bc60b0efa2c9457e8b1f09d20fec0f48081150d02465bc88fd15e22d7c1768081153d01a6477892912460ca4021401796f2325c49140158122005400b823902c2116430587830cba01a4294853f01c603b422c860b0f06197404b8a7307f6182c3bd87310f0619f4278834306060cfc02084370b12149c185819b02fa06fc25486b7094e0702079c1c9148101a611c816108b2182c3bd87310f0619f43be8747002e182400a848b01e614a403480f91ade292453483fb086e12ac179851281f31164305877b0e621e0c33e877d0e8e22cc4008805146628e451d8945132e13ac1928303067e06bc0d385890a4e06fc3598625080e042421d40f388b20aa41a289f301c503b65158943004628b2071ca25146628ec4368a3e80d3014c0408a2880bb26ec51c8a2f1289005e00a80911fee1e0c02e806904720584076852901f2005c5d38ba10cba008c4ca40179fee1dec39887830cfa1df439580f301c6005c56640e39fee1dec372843d05da228200bc3fb1622038c1e680eb01f61084172801681e70fec2f980f281f317b47fb87830cba18241a080f90c3e2c4412780e3079a03ac07d82e50af6145c30383210bce0fe432f40f98b5e2a3a076c23902c201a430480150a9901a629f8529047205842f6805d01223fdc3bd87310dca1e0c33e877d0dda17cc00a857708ee1e7c4f98595023e16c202ec0911fee1e1c34e87830cba17cc3048015091608e40b080f900d203b4087854d026201745c1840112fd017602e8b8e8263097c0f7857d148207240908f111e463c646ec81930422117c06086a90d4e41dc36a80c9086a08da07cc2390a5205842f680911fee1dec39886e50efa1bb42f980150aee11dc3cf850510ba2a7454b88bf067e2d0c2ac405d89e2008c2c1896f0dee25da02bc0810a3500562a4819f012203e40b0805d0262150c22c860b0f06197404b801500ad025e5268a4b0046251a02bca6d129a008c534401588b2182c25387830cba19f43be87570ef60d3c4cb84eb161a3174193832b0102112c0cb841f00ae00541b88a70802b0d0c011880d141e073412680150aad015e30587870d3a1e0c33e889312a6253c4a090270686025c126821f00ad04c607c854902c21164305877d0eae01742a1824b02d20724536885114d1015e3c3869d0f0a1a6c81380570261067e04880f902c2017451d84590c161e0c32e8549147e008c2cb894481f3017404886110efa1cac3ab854901f222d44de8a33149a03d425383bd2082410c52285c30b8a08fc5038421120a0c8416a828f0fd2145207cc5f100ba03e4455819f0a8622da0cfc6110efa1d5c0b48a2f112503e62a180f907f617c42a480910c221e1c34e805d033e068453684011299068601281a112720dc44e341a1801e28bc4a0419f8c221df43ab872b011e12a40b489c314ba03d423d80aa82d313ac2c68b0c81f317c402e89bb01f2150c51c40f98c221df43ab84eb161a28bc190828f1289017602e891101223fdc3c1865d00ba03e40b0854900d2150c7fb87830cba05a45ce8b990b2e16720b4cff70f0619743be87570dda1dec2f984eb161a0c8414780810b3e112c1238aa90046256a099c1b30ca21c3a034cb6116ba008c21a806912ed03e602e8ff70efa1b6c2f980f9192e04cc2a189ea82671d5c37684eb161a0c841478081099d03e602e8ff70efa1d5c4ef80f90a862d6a07cc5f309d62c345178321051e25da02ec0911fee1e0c32e823902c201742a480ed07f6150c7fb877d0eae17cc07c892109d62c340f4832111920a3c01240f985a23fdc3c1865d0efa17cc278804103d208fc07c8925118e008c21a889f039208040b482be81f313c47fb87830cba1df43ab85f3161a0c841478081119a008c44a40ed91f623fc0118435113201a60e482e080bb15240348239069e150c0488ff70ef61b940b080ed01f2165402e80eb079903b604880ed17ba03e62f98b0d083e0172034c091047205841a785490a863fdc3c1865d0ef61b94176813300d203e2099c2cf058a25645508023153903e67fb877b0dca0bb40998a9d049e03e2099c041047e03e613680eb00b901a612f8ff70ef61b942f985c5080e) (ReplayFast.packedGroup 6 0x6ac121876d039a0ab4068801480a727048538a0a808f003c14d800d0a52011c289850f00ba037428140478a520034071401581ee0b6c0484011943211a450a400d812e022c00a800d13fa00442858465019217cc306877d0db619643c3869d0dda14cc02b4015802a0542008c0970be6004430687870d3a00540068151008e13945624047802a00340088151008e17cc30687870d3a014c25484e51575014e2f9860d0f0e1a743be86ed0e8e05840294047801e06140078125001a005400889fd02a20f9c2f9860d0f0e1a743be86ed0b2217cc306877d0dda1dec3728241207e0f9c023875b145e06a43f0895f05ae0e347f882770a2a09e46c4820f03a21ae436084e901b6238a02bc5f30c1a1e1c34e877d0dda0f9c120903f008e0b5c7f8837705f1005600685f3001e0b4c008860d0efa1b6c3768015011e05cc0a5838d030a0b4c047817300ae1e74229809c80af2dbc2528a9f02ba2d9a00ac0eb01fe0d9a008c00d001e00440c28b1480231184006c0970a5200342f9860d0efa1bb400a8151002100562548068802317cc306877d0dda146a006c00f0536025c007800d00ea04940a88015002217cc306877d0eae015c2548969162e2a04298813d1625015e2f9860d0efa1d5c2988056802317cc008860d0ef6112c48f4075801e0614304800d01aa01d448e82d30c3a1904140407595e6165c03a40d5801e061400785f3024a18343be87570022185c34781688023274412085f30c1a1dec372875b0efa1b6c4e88aed15d640fc32c80d50021003629f800d0be6003c0c281510c1a00543bd891f08962bda006c53f001e17cc0c2860d0efa247c3ab87470c1205a46b5800d08cd03b62f9831f0c1903a627e89df08ba278a06cc757051d025e0c2800e81231e34342408b8536003a008c5f30c161df43ab86db02d212a404b400f802224c400784711716004604580111175022e007847114860046008808b0be6003c076860d0efa1bb406c80e90122240c23688a910ba129c2a188bd027623aa048c00f0116004407680e901b217cc306877d0dda1d1c07c8419094e35ac489813b012103e6045801101da17cc306877d0dda226447c885d004a22fa074c5f30c1a1df4376860908d6054442e874481b3003c07480d9070d03a600780ed0be618343be86ed01161824356885d01d103b64728011801e11c423c8b350a86003c0458471002204ac552802516fd03a6012842681b318242a181748117003c06c808b1206150c23688f281170364045892681b3003c23c847101b2150c59a40d9801e11c45bf808b8be6022a06ac0470c1a1df43ab84eb18ba1d4c0d4877501aa0c543a5875c811718343be875709d616343a9401584820362008c00f08e22bda007c00f14ea003c00a823902c200440748529030e1df43c187570cba290c0458a791422255409e8a72811704ec0458693094e295c0768baa8117022c50a40e9801e08e40088a43094e0b442f690e501d10046007852902a2004407c84a914cd03e64598a3716861252076ca570b06294a071c6110efa1d1c289805d1a4203762548b68802f17bc28a4011943212a450a400f802e003c00885f30c161e1c34e80150a5203745c58beb01c60c3c4d940e382761c9a06ec5f30c161e1c34e815101c603742ea8ace81c726042008b8681bb037416b84a90ab60be206ec40112bd032654f809d89522aea00bc00f1651004629f8015001e17cc305877d0dda14a400880170f5e02745bc85fd158a0e340a587b30e81027616885ed010203a417786f901bd014e4c08b81153e14cc6594017802205840078b250a522bc429f85f30c161df43a38b1f010213a4756812f150d004629485f3001e182c3c3869d0efa1bb436d89fd0482098c00880530cd214cc00b85eb0aea1e7c4658c97153d014e4518c97130100464fe88df192e2bc2007c5f3002a182c3be87830dda1d5c32e800f047205842948053002212a42538069013a04ec36387b306de052c2a9838d159902764d08023176d01a60a884b51351014e00a8069001e14a45c7849700a62b4c21e89b680a704ec2fd4011930e008c5c2400f80d2014c00a800f02c200441d78af701162cac59384b307d5022e09d84a7161d015e4b38af315de04f453f40118be6182c3be87570c12015c57b809d0afa0b442068a41011607240088391094e1b1c58588511611015e2a18641091e0b4425c8280801f01a4029801500ae14c42f9860b0efa1d5c36d8af7019204ec363836f001e154c593400f91c227640078a8880af17cc305877d0db6015c57b40c9894e275464b88d680af12a402b89d680eb14c457740698a7e014a02bcc9711b1014e294805300ae17cc034860b0efa1bb45918075135a2f7442e836b158d01d62f9860b0efa1b6c06440698a52014c02b85f3002a108c275808101ba3fdc0348997161a1df43c1867d0cba038c0b0841503d201d45698023159901d64ae807512c1038e7fb877d0be62c34034808109d610540f489ce81bb14a404084eb00ae17cc3058b0d0efa10540f48a8a81b3091c4e540538a5203640298b2301ba17f422040dd82a208f2029c0570a52014a06cc52900ae17cc305877d0db60324029c5f30c161df43a38d6f0102152402940c993f2325c49340758096160c21a80750a460654099835c80d33fdc3bd85f30482)))) (q (q (q (ReplayFast.packedGroup 6 0x2cea026c035070a071a018c3c70469003e2f0882c80170a14005853f052e013c007800b00620a740268742809f003c018829705de002c2bb80df07e50136006861b0ada0fca018c297053a003c018800d0e86002c027804d039215e4331404f852e0a74018800d0d5d013656a8a7b0dd63fc2018c29d00160a6c018854903a500c60058549001614d430d82d1052e003c14e813505de002c14d85ed023e123c3b980d4801f0a7400781dd052e013a007c00b0c6a003c14b82c5049e002c2c980890ac217b42b68b11104616d41d080870169003e03e80ab0799002e14b829d001e00340268743001600c411d8ad517da014453d8be9048e13c42be80f30271013614b800f001a0a74026404f801a01360a68bfe806314c4005400f853a00c45f78031052e003c5698b2b025629e2018c297001e0bbc14e80310e862cb4026852913710136117809b05f23db47068f9f0dfe030c1ac865d04122eaa021cc1f070208d2018c297001e002c298829b006214a4429860d0f0e1a743c1865d008608bc5d582f90b022d0c48a8433094e07241c08ab70626296a021c60d0ef61b943be86ed12ca22a44aa898716ea0bb412382af092a129c4ca814b13521ecc4d04031852e0a74005853110a618343bd87310efa1cac2a1856f053617b45728b2711ca288c23c803101d60b441368af70bb2129c5878a1f0c821274581833f05fd00c614b806506422bdc25484a708422c6c58783fb193a2c0a007c00b00ca0f3427d824f042e013c58080fb066600d2005c297053a002c0068bef052e0a74005800d001e1d0c177808304760124018834f04be01440f78f55165a3e8c7bb8e25046200f402b8066801f0a5c14e80310016003c17081db079a2c44006814d014e01a439c400f804a0132005c529053a022c0188297001e1d0c4488ad513722fbc5968a7b013608bc1e58bff0626072481281d500160cd40ad80d2801f022c0418031052e214c306877d0ef61e1c3a386ed0d3a003c0648097019a2df45a18043095215c41c083210562042204bc097136e2b4c595853314f1033637680cd0dba13a402180dd082a171c07182f9045e25540f4896481c72a2c1238a2281bb2a944c38a430a662bda066cb230fbe26b2064cb27135e2f9c5c987de801f0a5c045808310a600c4306877d0dda0b44384800f1a820fa408c8571182613a4021832101c60e7404680c904da03ec05380d3026233c40e4839f094e105455b81e914b502ae1278b11020203ec05380d3042d022e1e6824f162200c414b829d0bda040407d80d3042e029c08c864103d9020e29d803080d3023c19880aa80a300344dc8ad517de2cb453d8663166d01360068bde80670f542094031853a1534294803301160b4414d829d052e00c41e6826d0bbe04d417782d10bda0134006874309ae094c2ec85e502360144227848a80a318f4097404d84a609442f182d11a62014c1c0804c80630b442f6826b020203ec113802d06360c640418373006211d42458175001a058c17781110e86037434b89b0806714a40458033052e0144006829d079a0bbc09a874300d2137c0664069879a0034034403384d60a5c028800d053a022c168829b01f20f2c5aa893702c60bbc3a1803309be3d4c7d08f751c4607fc0b68e8a81f309ac00682d102c601a617781350e8601a2028c0f905a209b46988051019103e60b480fb020209ac0758297053a05f4168808b053617b409d82ef021e122c0668743155e2d0c1fd80f8821f0bbc07585010c36180413a85e707f217742c081610e86043c066416187960acc30887830cba16a45c78161176105f61548b5482d309ac0758297053a0a6c2f6813b026a05a4245809e82d30bbc280861b0c02179c1fc80690e8603e65be8b4301f20586194865e82770b440b14033806611bc5c6809b15e9043e26e80da809b0b44064804d0bfd022e14e8297053617b408781d3091e12e432085ed05de04d41688d1b01b600343a18f751f423d4c71181ff1d160e641cd808a826702d42dd411f96862df41948b930e86100c5be8ead10a611e43af40cd8266047c06641339f7238741ad8fbc82630cec0d2412f82ea035208fc36106a6387a08cc3310ae20dfc158411582ba103c1c284a2821f190416340ff81fe12a442387ae813b141c088809c82132b0458d82d714cd03fe5c784e1171503e63a1846d1685014e2b88bd500a61472071c3e90ae20e9206ecfc51f2e15447e440db8c361cea06acfc71c460d647e0408b8116388a064c24f04b2044406440cd9c460d547e040c98bc6096404ec37f17a9025e5f38cb317b9024609b844e81173f1c1af8fbc80d3022c034835506be3efa045cfbb1c3a0d647dc405d89b200ce4c2846f114d00c618e831b006200cc2f6807d00ba11d4127811080eb385c7d983591f5901a670f83511c4101761338bd480af033422f4053844a0792000c03b00720002023c2a116a500560c989f115a10046302848102320452007cbb3094e2dfa006c097001a12bc04b800f0536011c0068609002a11fc008852f0a7a12dc25d8597098608bc4a284a91295005600686110efa1b6c2948151002a015c254805280af26ec8538a04802b0034023800f0a5205442ae84910c221df437686db024a005425489c114160a643b684170a62010452f4015928a28544dd8a050a56) (ReplayFast.packedGroup 6 0x25400887cc80e3221400280710eb21dfc306861110ee17bc43f80050a5e20e4236884c80e301c4090887e80e301c403784f10aad04862988876823f1f3c3eb83f7094e1f4402687da8167036c415408f80161f3a036c00b0fdd0016447801d0bd218dc0028349108a01c4035806f0c3e18741d9808f188202cc62a400580d601bc00283b3186e2052002c0db00161fec08f86370bd201b4002824910ed01b608f8637030a04ac090806c823f0614164811f059201b208fc7fb025603d408f881e825701ac03787b10f4a1eb41fb86f1065a0e540fd87bf0a7e1f1a090c0f5023e1f4463e812080db01b403787d7102213440d68541107d0486035806f01ea07f408f8816816702cc825411f8dde0fda085cc7b18da169c63f41039a6a3ab2080c05913c1038e05486c8817f062c00640a9830a0072042c27f02aa086a03ec1e71905018e1208ae30a822d2202ec54716a5014635a8100809b0424071404b807201f2023c0bf17c10116284805080630d3c02e402d808a00b2009ca311692004c0268541010a0cdc19982550a7e14a45a980470886012c27f8531039200c45a8404b85921e4c0ac8762808f14a412a820509fe077c14f4013969214fc5a48a31010a02a427c854116a6011c0248063002637ac7188dfd021e012c359864f065e0c4471d40138182004c7bf8f4b0096019c333864f065e0c447c44013842202d47ae803f0026243a05ac03d038a043a031cb4909f216ac3b5877f00c62d52054ccd51691004e332866720ee193c0df8013065d02162a0804d003a021459984a701e22cfa042cb0109f6095430f85eb010a2cf430282e9042e019419b82b6810b02a429f81dd16a617c4042860c809b150400e8b550a7e14a402685310a7e2d4c03180858f0e1a74572840112e9013629480fb16a62a544ba8b510a620734018c4351699009e27d8030801f040c08f80270aee0e0400781d5021615140268593016a0f940424027824215dc08f861d0256009c24d88230c5e1744810411f824214d41bc83810aee053c08f412b8bda3752090c577095a173c2c5411f8b76046e1f7801c820718ec00e40f9801622c2071c57b0c3a17ac29480cd0f9607d400640df8c2a040a06dc18b003903561f89046810f0304668803d0e51020e1e385a2805b0eac1a8802c80ff12640a9407d868e02ec3824077878e02da02bc28b024100b605f867700fd007608f81910e1201f40f780cd00ee15c4071838100ae14042988053003a020c04383a1005a20ba041c3d10ae2046a02bc70900ae01da018c3810ae2048c0418031046a173c25083c105e2036a02bc07d03de033400580d5075e068c02b840b045e090c571853709f603e42a080431102081c155407780fa07bc38480cd01aa0ebc3d781a301be01dc20540df8a72002c29880de823f151c29f800b01bf01f44408537145e015a06ac0d50e1217ac30e82cd061a10ba06ac0df01aa14da06fc00b00ae037c44087090c3a17ac1668639085d037e29b80df0e120b3430e84e31101037e03e81ad0e1207bc15180cd0ae206641be80de80fb14a403e40cd819a0542069c0d3010503ae08f80eb0eda1b64324818f0f11047e04782d3077605ca026c15f009903ee2f580fa823721e40f541198cde01fa088c5ef090e19c2054c2c3015103f62f580fc80c718342f78b4c80030004031405b80b601c41d890ba821f084440e410d81aa0032084c0cd01e30b2430e85710702323451385cf0bc2402c0784101835a2b2a07fc3c10b4103f6166842e81f7186c2b787ca81f3160407f80f389f6048a072c333066e095a06fc6a1171102ae75680ab0e99027604e80e481bb25d40d689dc81571a0421040838ae232141c0803080fb1d944d44057990e27da028c255042d00b61f68338803300640168056803714a406a800d0156006c1f780df0efa1d1c02883810c3616cc09185e109ce1734251877302d631dc4174051801602ac00d83ef01b9013e0c480f8803703540058239030a035400d8609006f002c153401b803603cc260401b81560354006850b0ae2152400d802d015a02bc041883c803702ac06a800d029215240c080f9001616942b880b500fa006c01b808d188a0e841bd838100a2013c05b9049041a07840f982f481f315c43158171074201e4099407d81aa003405580b500fa142c19c80d5001a409406e40f38a9202ae06a8609001602ac15340f18ae20e8428e8bd501d3021c00140e5870215c408640e3822a0272041c083067102ae0c280aa806300c428e40ab8016035430482a70a5202ac260853b01aa037406f877d0db6039400683811a3a056c69784c10086038c06940e581d213cc334844c8157049406a800d0c36182432080ab03de023c422814918b606dc61240cd991a178406640e381fa0f7206ec42b145e1cb206ac00b01a9026e144809a808715c402140d581ba035206fc6110c1a17cc24140dd8afe023c16540d5831602ae05584a9011302244c340cd8c360e040918a2702ba03c2064c1651aa9025e04b8d6c815702ac4fb40c384fa078c15240ab945e26a2053c61b08a9026e6a680e4812f0d546ad408b8be6290a044ca2f13cd020e00c827280eb0acc59a847111e501a62f0851c80af0ce441e40519f6e385c7d680751ee23124104404f9d463a1c6d58e9f1d2a0c1473d400f801e)) (q (ReplayFast.packedGroup 6 0x1c483b84ef15a1004e01d803f1dc9001e2f585e917b617b450084e9196601c43a78a770d2a0a444998268800700c46108003182a001c0098bf5183200b40b68bf0802717b40038a01002600ae49a80f5171d00a629d800c80270524009401588920072009c007000630542f48c25083a07645c6842301c5001e00180310c5a0e7460c862d000600c41d2801f001a005c610853b0b4e30b419e8c09078a01e46028059018a0eac063816d000e2fd4608816504322ff2001c017003e00342f48369184a306400a80130052012c02d84230852000c0198bf9045e015c015405b984a07640b68bf4800718bc2f4862d084610943568c29018e000c101404b984a300460280170b9218bc2f4862d0b9e082c5f881f713e211ac356810f084609bc0488b6c8053007c0068c1906d2309401481d902862fd2014cc250852299200ac01f183230146008193002e2b4400a86bb17e21c44037401f802e00c42f585c90bd20d3c00f8c21180a03141088029182a30042a681930a322b4400a86b30d762f948318bf121f21c441c88c19020230741d58357062e016c1b28375069a3094258854f084630a42458113028230440908bf8805300c400f8c2106a2306200fc031003e00a46ab83551ad100a6018801f069e35a41ad8d830bd617a4018854d0a3235a46818825002e338456d80150d7641dc62b87110cca0e448758d77024a0c5c1d8848b08460d3200fc35919f6005c1a780310bd617a42a6807d0a320d641b18825069e2b6c3598be520ee435433290eb07a604942f585e90bda0e2c00f81cf18ea313c6b681270722122c64a8d65087e41cc1d48d7101c2350a00bc0311a66303404a80311a66303441280cd0cca41dc67985e9001a03640148143126e333c0c9801d03161cf413781c3051a005c4724029806234cc6068cf3104a003406c80290096310a014c0311a6630346798825001a02a406c85e9126e31b401d80cd0cce0fd4332868d169601540148c8b02de033c69380f7010a037406b8165196103762f489370be2166c18388e4810b115c0ec402998da02144cd80290846076469b408598da028c65880d1018e0214693821d02ee0024506811f1a76344c0018d3e81b3033433390d51696199402a862f024a0364636812d024e34dc645802901ba031c0428d27043a002469d875109aa0a2c3f540dd9886116c1b48d2a805317342e58107005206e469383ab01c234ea06cc16d17c2310a066c095180e333a04ac3591a5901262a7804880fb24ec670406f872226fc60e4031803a0fa42f585e9001a02542a68519006230940378c1506a63062037cc01181a0e5c5f881cf0ce62f9456d8c04806317ac2f480950a9a1464006806f006201f204ac5e909be025409f848e817717a426f9018812b17a42b484df0252121203ecd371ada0d546ad839718b600546834031801a18bc2f4862d06c20d6c6a98d2d072e082c62781f7036e0494018406f980233641ad8ce480c7030405d8c4280bb084432d890e8027301460c851f1859003600680130a722d32009c0130e7e0174006861d10de0072009c06300ba00340098a9500de01f2009c9750016004c4ee407d92ea002c4ee8b45094a01840668a950027090c1378ae30025018e518897500162774031800c80df187c037405d822e0254006805d0afe25d406d807d15c902562bd8b48801b002c00689dc8103038c040400d96aa03b40068b49021a01d43be874716a235ac19084eb0016140c06c80dc801b2d54076801d0a16062c04a800c81db002c4ee8b5501da2d24517812e81db03b4137850b0025045e00589dc81db14fc08b8b53025e2d540768a30825f14a44ba4117803a03ec57240bd817a07dc11940f184b611ca061c2c90185037e06680f101bd01d63088075045a18342f885ef0a762e8203ac529003a1844097813100c2129c4c3829100ea14bc2658a2f022d04c6308801108fa01d2097c60d0bde184425f8b85002204ae2538060822f002c4f340b38166045a080c5cd0bd614b2002c00502010486002817a80130014004411f800a088207fc00520cd0386002848c8173001432340b3800a189204ec0050c9502660028642812b09bc009408f809203fc1e08389076901c60d686f280db02640fc406180da01c40308b41011e150c5d9406f859216da030c06100db02e45e1406180c22f0429f806c80c302cc30887870d3a0184587840100dd01b604e8bb280c3060c00280b91786002c48c89f501662dac07a80e1161e01b45d98431012a14fc294856b0c1e41045e089a10f06170c2e28245035608bc298867d0cbe0ad40308bb706460d440e5852681c3062c38340b996d601b42a08bb2816702745d980b90a822f0a04ecb6b00db002c0368bc313ea023e517806e80db002c4fa854b00d901c600589f480db2d04194806d035a01be29489a080db17a40b38ab7003a18dc124402981c234b4014406b850e2772002c00500d61df430685ef10fe1844426846d0a7620e2035c529023e1aac035806f10ee01b443b86ab00e202cc035806f011e00741ca81fb00160e3c500800f07de152404e408f811e129c3ed86ed00e20fdc08487d0823f1bb4002800b023e01ac05986ab00de07ec29f888c80db1f5c1ca806c80e301c400280b305ee00344428c5d0eb21dfc306861101c6007442684a708e2) (ReplayFast.packedGroup 6 0x2804001852913ce24fc00e801701f6276c014801b0a8601aa014c4fb00ea129c3c180610cba0f0c5d5401b8ade13ec262800b0a5224fc3fe89c91fee1e1c34e87df05aa0e9c06181150255005e00580091402000c4f38017003a002c4f38471030a03e200bc00b13fa14a449f86110efa129c3ab8061009a273c09e8016801f0a246a6856f09f603ec02584c5013618c4298801501ca034c02180f30702175c25086e905060a444cd40038002000a004c0010a7e000a000c52901b6002c00780010012006c03a8a2f0f0e31e4500400f8016276c517800192da002c49f801b00ea1e1c34e8009136e409c004800b003601d43be87870d3a00044b280370db61db4007826f0e8e00b428181b103521f9c4db8031016602643c1865d01fe0bec022804f0b5204441e78029135d013e004800b00ea1df436d800112ca1db400787e70a0606c40d48747005a027436280b9210a26dc376858519a2317c0288152808b16ac08f85ac806f0b6c17d403184560b62016c4ed0a1a107c044400f81de0222004c02d00022594004802d001e002c36d8747127e1db44d98987083e35aa016c00b003a00240f3800f0eae1d1c00089fd1ad60c841a5836f0602273a007c01d0ada186c01883ef009d00263be80750035000600e802500aa006c03a877d0e8e142c302802d0ae20b2458c82550c3e035400783e300120dec000402d8ae200f412a861f05922c64190850d09ce011401b808d031200b46aa800e80ab0204084800b00c201462538088809705741ec83fd03c20982024c09f06da0032023c1ad00a100060008156807f00043e5403d8002092201dc00100bd00e600080a6806f000417e403380022112018c001191d00b6000900c803f000431940198002179a00bc53113f5005600a80bf0039005600a801900c2129c00f87870d3a14a400b8b8f130e007407d802788022bda00fc08b0c19006600a8531002e005427d8065070200742bd823507b2048c04780c9004d005e29f8015803602a4001801394de249c2188b7e801f0b2412a82eb0572078405b400987c227fa002c3290019000e00589f8800300042a4800280030074000800d000a0d6c1b1800307de35a2002c003023600040068c2106ae3062000c001184a30640068005182a0d4405d8c20800b000461280050bd60e2c0048baf17f100260008c0d0006189c3168009001e0e5c1c885bb1842005c00f8c01183a0ea46068005000616942e6862d002630242b280e701061b5c0908c10802703a4002400f80022fc460680030b4a300400f8228801314d40014001801a0004004800f06be0d5405d8d68801f00340048005000617a40188d2b1aa6134c06085b3090a123c6b08423087e049410a83b91922220c65b8005001e0594625400f8c5a01ec0a383a2800300046b6901b09aa0012000c00d000a0d6400984d5001a0d6400980050bd21214247843f0002326c00683590006189c31685bb0bd600640028825024a340c148816f1a921c540c6825c800300341ac8013000a0efc0018001001e131a000c3970bd2123c2f5838b0c5e000482482e680030e5c03183890bd2123c092849100021e2c629400180c604941b2871b169605140004013800a000c6c18d3707de0e241cb80c11af6316c01c9005092204641b240099086025a002c0030236002460c8c210006001460a83510025001600a8009184a00b45fc8141184230a41d68017000616942f585e906d2123c1c584cd20e60f6c6088723180a05fc00240098066000c2d285eb0b9217a42e78055104a04a401b803b00260d3c1ac835f00620e2c2228d711a5a123c83983ad099a350c00483da807735a40098d87076e34cc41285eb069e0d546ab838b20e60f246818d4904de03845f2810f19c100de01981290b92173c0a084448067000c2a4803280131c8c1098008806700b400a85e900662fe4612813f091500ce00685e91202122c09f8c9b06b23252016c015000617a42a4800d005a00dc0198900806f00b40018549002a17a461280338292122a018cd531aae0d6460a402d820a04a200fc2111809005e41280c51819005622880148027152400640038152000a003c22f1359000e00b8031000e340c001801f0bd200fc6704007803e003429d8017000e169c0188003104a015400f85e90026019c332866b20ee1b5c0168d0f19d608440c980b504de00dc17b8307017a353c0198009179a042c6c88ca300ae1d4421181d91b1900b641280670cce435433280a30076331c01e81cf005900f66638a55039e30f406381651956034401e8cef0092021a01ec225067a01dc67f8d0b02f201fa01dc82500ce199402a8211007600f40238c3918ca031c03990770146059465380d10096332c112833d00ee337467381791a11012e2f48621141a09bc6698307006d011e2f4803f816a09bc06d8036807b019c33390d5008d00ee033866721aa199483b804702da17a461c8193016a09bc01b8307006704dc0b68c350126311a016cc3d02da319a003c0310006209400f8017000e004c03384f512f219b468180a116e5004e01d8039007a31940b68c38800f17ac2f485ed03de004c0168bdb088e001a016c5ed140217ac5178bdc802717b450088250bd6340c6638c07035a19b45bd865709520f7a003c5e90bda28042f58bdb000e004c487805d0cca))) (q (q (ReplayFast.packedGroup 5 0x129c02e84330b0202c2000c5290002000c0d6802a800714a40008013048600542b88003001e429c73886d9006e192430185010032129c02e8bd500a600e40e4802f009a1e2416a82dd0522047200ac529002a002c0098009005607340088243002e00a4021806c802f005401b813d0eae1da401180288027000c01240098012009a007c00300320024013800f004a004c00d8031005200ac59b8777094e0724016800100ba1f8a009c02900620094075800f80160042004c01d0032002c0088009001e1b7c33c84a7009600ec29f80011d4e00aa007c00f00261db2007c003001e005c29f80010caa004e07a80408013002400c400f8076129c02540098a7e152403240038012019c00140098c5214a42b880128007015430f800300f2029405680af0042018401f82e280070b240018009001e007c2f282bb2042088c130401f80ba018a007c0030c3e0b2400f803509b6003a01ac003001214a416485e520421d8c0ef82608013015c02f40038c3e0b2400f852902a20024001805b00c2018c1e3806880130b240eb9021057a178c2b34003852a1904001804500c1000e2948151052a09cc02882c901e202dc065804904fa00d433a89c50012013c2b180030991012616484630a92123c024405180a201640314067894e006202fc05f00c301540304065800a0002001c60500050036237800c80c3128403040638946018202fc37900c101761c0806080b70e0c0304059870a018202bc4bd00c101560ae806080a3103c030404f88220182026c40900c1012e30e8060808b132468e84c6808306140204043835a14c4000c00117bd01060008936806f00045f4403180021d0a016c0010cc500ae00089b880530004596402780022fba012c00115a9006e0008a7a803300045c840178002258a00ac00117d9004e00080250fb22f7a008c0011405003e24f806080130a2403040038c3e095400c40018a52007400980010006129c026806080070054000853f000601d43be86db00122b4c3b68185005500260098001001218fc25380610c3a03f2004c00900ea1dec398877d0eae1b6c00980010a7e000c545896d0eda03d425385430a622394030841708362c9c008813d10ce2ca4255800e8013005c0048964802f01d43c3869d0efa1b6c00980010006090c3b68531002e105c20089af008226ca00bc00100ea1df436d800300261db407a8029052222a2009c0010a7e261c5c7801500ea1e1c34e818b004d002618f8074800300045bf801d0012000c000818500250026001801d001203d40008185124d002603a877d0db6000c3b68265047e129c03080df00022b1a001c00b0012) (ReplayFast.packedGroup 3 0x5c64b8529000e1482007c015003a001400780f50156171400f400f800a3ab43a78695002a02a445d86590a52003a010c013002a02a400d8021001a00940028ead0e9e1a5445d841b2061009600880a9124d008e29489828043004400a8b7f003b13a400e80711485007629489868037000400889f9007a00244fd801113f2004c4f380051d5a1d3c34e80150036007417d401f882e10540818264803b0e9c00d4001803a18dc000401b81b6276a00cc6190001005e06d8b22802b0a4c00040138a960002008c5410001003e0d688a8801314e400040038a8e000600e818b0016004400a80010a52002401480190056)) (q (ReplayFast.packedGroup 2 0x4400a801b003200040098003004212e4003800f002e29b451f80f5000a011c0198952802f003c00380210006004c008801b04822f742748071004603d464b872f000a007c210400f800e000c0098011002a02a400d88ff11722494002867b0a522292003c0210026004400a80a90036003c5bf892714de) (q (ReplayFast.packedGroup 1 0x2400080031709000600a80a90036000c5eb8a73125a001464b800d01ea1b7c37084a70cf21a0402584210b82000428881ad135d000600080328007) (ReplayFast.packedGroup 0 0x9800b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29530 : (runProg 6 (evenMask 217) (s29530,get4 s29530 0) p29530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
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
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h78 h79 h80 h84 h92 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s29530 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4329 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5416 u63 63) u127 127),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u57 Z2093 57),(R (R Z5974 u68 68) u82 82),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3058 121),(R Z6821 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z270 u38 38),Z4710,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1386,Z5514,Z1386,Z1386⟩,⟨Z2275,Z6168,Z2275,Z2275⟩,⟨Z3388,Z6978,Z3388,Z3388⟩⟩,⟨⟨(R u78 Z483 78),(R Z4866 u106 106),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5623,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),(R Z6428 u83 83),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3618,Z7167,Z3618,Z3618⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R Z5273 u106 106),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R u102 Z1905 102),(R Z5779 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2825,Z6672,Z2825,Z2825⟩,⟨Z3861,(R (R Z7612 u83 83) u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4430 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1149 7),Z5440,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2160 u58 58),(R Z6010 u68 68),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3195 126),(R Z6851 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4779,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5548 u106 106),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R Z2345 u110 110),Z6224,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3443,Z7031,Z3443,Z3443⟩⟩,⟨⟨(R Z544 u79 79),Z4889,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1712,Z5640,Z1712,Z1712⟩,⟨Z2633,Z6480,Z2633,Z2633⟩,⟨Z3670,(R Z7243 u88 88),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5291 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z5810 u63 63) u127 127),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R Z2876 u127 127),(R (R Z6720 u68 68) u88 88),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z3967,(R Z7701 u88 88),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4570 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1239 57),(R Z5471 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,Z6056,Z2225,Z2225⟩,⟨(R Z3315 u127 127),(R Z6873 u68 68),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4817,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1499,(R (R Z5571 u63 63) u127 127),Z1499,Z1499⟩,⟨Z2438,Z6280,Z2438,Z2438⟩,⟨Z3521,(R (R Z7100 u83 83) u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u92 Z582 92),Z5208,(R u92 Z582 92),(R u92 Z582 92)⟩,⟨Z1779,(R (R Z5686 u63 63) u127 127),Z1779,Z1779⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6532 u88 88),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3762,(R Z7370 u99 99),Z3762,Z3762⟩⟩,⟨⟨(R Z940 u20 20),Z5320,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2013 71),(R (R Z5836 u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),(R Z6743 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4030,(R Z7778 u99 99),Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z159,Z4631,Z159,Z159⟩,⟨Z1296,Z5490,Z1296,Z1296⟩,⟨Z2250,Z6104,Z2250,Z2250⟩,⟨Z3339,Z6896,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z424 65),Z4835,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1574,Z5595,Z1574,Z1574⟩,⟨(R u80 Z2499 80),(R Z6382 u82 82),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3569,(R Z7127 u88 88),Z3569,Z3569⟩⟩,⟨⟨(R Z651 u79 79),Z5232,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1833,(R Z5758 u106 106),Z1833,Z1833⟩,⟨Z2761,Z6626,Z2761,Z2761⟩,⟨Z3822,(R (R Z7548 u82 82) u99 99),Z3822,Z3822⟩⟩,⟨⟨Z1064,(R Z5374 u106 106),Z1064,Z1064⟩,⟨(R u102 Z2057 102),Z5863,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u121 Z2961 121),(R Z6775 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4239,(R Z7824 u99 99),Z4239,Z4239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4342,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1127 u82 82),Z5423,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u121 Z2121 121),(R Z5982 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,(R Z6825 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u102 Z289 102),Z4722,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u92 Z1424 92),Z5518,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R Z2291 u106 106),Z6188,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3415,(R Z7002 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z497,Z4870,Z497,Z497⟩,⟨(R u80 Z1642 80),Z5627,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2551 121),(R Z6436 u83 83),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3642,Z7184,Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z5277,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R u102 Z1951 102),(R Z5784 u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2838,Z6680,Z2838,Z2838⟩,⟨Z3866,(R (R Z7617 u83 83) u99 99),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4466 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1177 u83 83) u88 88),Z5448,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2198,(R Z6018 u68 68),Z2198,Z2198⟩,⟨(R u126 Z3201 126),(R Z6857 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4783 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1447,Z5554,Z1447,Z1447⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6240 u82 82),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3488,Z7045,Z3488,Z3488⟩⟩,⟨⟨Z550,Z4894,Z550,Z550⟩,⟨Z1726,(R (R Z5649 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u116 Z2640 116),(R Z6500 u88 88),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3696,Z7267,Z3696,Z3696⟩⟩,⟨⟨Z873,(R (R Z5297 u63 63) u127 127),Z873,Z873⟩,⟨(R u7 Z1981 7),Z5819,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6726 u68 68),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z3990,(R Z7708 u88 88),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4582 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1250 57),Z5475,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2238,Z6068,Z2238,Z2238⟩,⟨Z3320,(R Z6878 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z364 71),Z4821,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5577,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z6352 u82 82) u83 83),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3528,(R Z7106 u83 83),Z3528,Z3528⟩⟩,⟨⟨(R u92 (R u80 Z591 80) 92),Z5214,(R u92 (R u80 Z591 80) 92),(R u92 (R u80 Z591 80) 92)⟩,⟨Z1789,(R (R Z5697 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6582,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3778,(R (R (R Z7494 u82 82) u83 83) u99 99),Z3778,Z3778⟩⟩,⟨⟨Z1023,(R (R Z5326 u63 63) u127 127),Z1023,Z1023⟩,⟨(R Z2024 u99 99),Z5847,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2949 121),(R (R Z6750 u68 68) u82 82),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4042,Z7793,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4650,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5494,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2254,(R Z6120 u83 83),Z2254,Z2254⟩,⟨Z3353,(R Z6910 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z436,Z4840,Z436,Z436⟩,⟨Z1584,(R Z5609 u106 106),Z1584,Z1584⟩,⟨(R u57 Z2509 57),(R Z6392 u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,Z7146,Z3579,Z3579⟩⟩,⟨⟨(R u78 Z683 78),Z5240,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u116 Z1858 116),(R Z5766 u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2769,(R Z6634 u99 99),Z2769,Z2769⟩,⟨Z3827,(R Z7572 u83 83),Z3827,Z3827⟩⟩,⟨⟨Z1073,Z5383,Z1073,Z1073⟩,⟨(R u102 Z2067 102),(R (R Z5868 u63 63) u127 127),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6802 u68 68) u82 82),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4250 u63 63) u127 127),Z7834,(R (R Z4250 u63 63) u127 127),(R (R Z4250 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4383 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),(R (R Z5430 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z5994 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z6832 u68 68) u88 88) u99 99),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4732 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5528,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2295,Z6202,Z2295,Z2295⟩,⟨Z3425,(R Z7016 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z514,(R (R Z4875 u63 63) u127 127),Z514,Z514⟩,⟨(R u1 Z1663 1),Z5632,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6448 u83 83),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3651,(R Z7211 u82 82),Z3651,Z3651⟩⟩,⟨⟨Z811,Z5282,Z811,Z811⟩,⟨(R u102 Z1957 102),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2854,Z6706,Z2854,Z2854⟩,⟨Z3895,(R Z7627 u83 83),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4490,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1202,(R (R Z5453 u63 63) u127 127),Z1202,Z1202⟩,⟨Z2207,Z6030,Z2207,Z2207⟩,⟨(R u126 Z3208 126),(R Z6862 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4798 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5559,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2414,(R Z6250 u88 88),Z2414,Z2414⟩,⟨Z3498,Z7049,Z3498,Z3498⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4900 u63 63) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u102 Z1739 102),(R Z5665 u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6512 u88 88),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3716,(R Z7273 u99 99),Z3716,Z3716⟩⟩,⟨⟨Z884,Z5308,Z884,Z884⟩,⟨(R u7 Z1990 7),Z5825,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2909 116),(R Z6731 u68 68),(R u116 Z2909 116),(R u116 Z2909 116)⟩,⟨Z3999,(R Z7719 u88 88),Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4594,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u121 Z1270 121),Z5481,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,(R Z6076 u99 99),Z2242,Z2242⟩,⟨Z3324,(R Z6887 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z392 1),Z4826,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R Z5583 u63 63) u127 127),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z6360 u82 82) u88 88),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3545,Z7114,Z3545,Z3545⟩⟩,⟨⟨(R Z620 u14 14),Z5218,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1819,(R (R Z5704 u63 63) u127 127),Z1819,Z1819⟩,⟨Z2735,Z6600,Z2735,Z2735⟩,⟨Z3784,(R (R Z7532 u82 82) u99 99),Z3784,Z3784⟩⟩,⟨⟨Z1046,(R Z5342 u106 106),Z1046,Z1046⟩,⟨Z2047,(R (R Z5852 u63 63) u127 127),Z2047,Z2047⟩,⟨(R u121 Z2953 121),(R Z6756 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4199,Z7808,Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4670 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1355,Z5500,Z1355,Z1355⟩,⟨Z2258,Z6136,Z2258,Z2258⟩,⟨Z3373,(R Z6953 u82 82),Z3373,Z3373⟩⟩,⟨⟨Z454,Z4847,Z454,Z454⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5613 u106 106),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u57 Z2518 57),(R Z6404 u83 83),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,(R Z7153 u99 99),Z3594,Z3594⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z5249,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1888,(R Z5771 u106 106),Z1888,Z1888⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6642 u99 99),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3832,(R (R Z7584 u83 83) u88 88),Z3832,Z3832⟩⟩,⟨⟨Z1077,Z5393,Z1077,Z1077⟩,⟨(R u102 Z2071 102),(R Z5954 u68 68),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z3021 57),(R (R Z6810 u68 68) u83 83),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4402,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1143 7),Z5436,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z2147 46),(R (R Z6002 u68 68) u99 99),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u116 (R u92 Z3117 92) 116),(R (R Z6836 u68 68) u88 88),(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4774 u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u92 Z1433 92),(R Z5543 u106 106),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2310,Z6212,Z2310,Z2310⟩,⟨Z3433,(R Z7021 u99 99),Z3433,Z3433⟩⟩,⟨⟨Z529,(R (R Z4882 u63 63) u127 127),Z529,Z529⟩,⟨(R u65 Z1692 65),Z5636,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6464,Z2613,Z2613⟩,⟨Z3663,(R Z7223 u83 83),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),Z5286,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1966 102),Z5802,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2872 u127 127),(R Z6715 u68 68),(R Z2872 u127 127),(R Z2872 u127 127)⟩,⟨(R Z3935 u106 106),(R Z7668 u99 99),(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4511 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1206,(R Z5467 u106 106),Z1206,Z1206⟩,⟨Z2212,(R Z6046 u82 82),Z2212,Z2212⟩,⟨(R u126 Z3303 126),(R (R Z6866 u68 68) u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z334,Z4810,Z334,Z334⟩,⟨Z1495,Z5566,Z1495,Z1495⟩,⟨(R Z2427 u63 63),Z6264,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3505,(R Z7092 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u92 Z575 92),Z5193,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R Z1762 u106 106),Z5676,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6520 u88 88),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3754,Z7283,Z3754,Z3754⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5312 u63 63) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1996 7),Z5832,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2921 116),(R (R Z6737 u68 68) u88 88),(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨Z4018,(R Z7769 u99 99),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4610,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1277 121),Z5486,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2246,Z6084,Z2246,Z2246⟩,⟨Z3328,Z6892,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z401 1),Z4831,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1555,Z5589,Z1555,Z1555⟩,⟨(R u80 Z2489 80),(R (R Z6374 u82 82) u99 99),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3563,(R Z7122 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u78 Z631 78),(R Z5225 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1825,(R Z5754 u106 106),Z1825,Z1825⟩,⟨Z2749,Z6612,Z2749,Z2749⟩,⟨Z3805,(R Z7541 u82 82),Z3805,Z3805⟩⟩,⟨⟨Z1053,Z5349,Z1053,Z1053⟩,⟨(R Z2053 u38 38),(R (R Z5859 u63 63) u127 127),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2957 121),(R Z6760 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4218,(R Z7818 u99 99),Z4218,Z4218⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4695,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1364 u28 28),(R (R Z5507 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2262,Z6148,Z2262,Z2262⟩,⟨Z3382,(R Z6965 u83 83),Z3382,Z3382⟩⟩,⟨⟨(R Z465 u14 14),(R Z4862 u106 106),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5619,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z6420 u83 83),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3614,Z7158,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z720 7),(R Z5269 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1899 102),(R Z5775 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 Z2813 126),Z6656,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3854,(R (R Z7605 u83 83) u99 99),Z3854,Z3854⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R Z5407 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2083,(R Z5962 u68 68),Z2083,Z2083⟩,⟨(R u57 Z3034 57),(R (R Z6814 u68 68) u83 83),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4310 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4330 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5417 u63 63) u127 127),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u57 Z2095 57),(R (R Z5976 u68 68) u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),(R (R Z6822 u68 68) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R (R Z4718 u63 63) u127 127),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R Z1393 u83 83),Z5515,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2285,Z6172,Z2285,Z2285⟩,⟨Z3390,(R (R Z6985 u88 88) u99 99),Z3390,Z3390⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4867 u63 63) u106 106) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u92 Z1633 92),(R (R Z5624 u63 63) u127 127),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u121 Z2547 121),(R Z6430 u83 83),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,Z7169,Z3619,Z3619⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R Z5274 u106 106),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1911,(R Z5780 u106 106),Z1911,Z1911⟩,⟨Z2826,Z6674,Z2826,Z2826⟩,⟨Z3862,(R (R Z7613 u83 83) u99 99),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4434,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1169 71),(R (R Z5442 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,(R Z6012 u68 68),Z2189,Z2189⟩,⟨(R u126 Z3197 126),(R Z6852 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4780,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5549 u106 106),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2346 u110 110),Z6230,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3445,Z7033,Z3445,Z3445⟩⟩,⟨⟨(R Z545 u79 79),Z4890,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1714,(R (R Z5642 u63 63) u127 127),Z1714,Z1714⟩,⟨(R Z2634 u52 52),Z6484,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3689,(R Z7244 u88 88),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z856 65),Z5294,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5813 u63 63) u127 127),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R Z2877 u127 127),(R Z6723 u68 68),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z3982,(R Z7704 u88 88),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4574 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z5472 u63 63) u106 106) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2234,(R Z6058 u88 88),Z2234,Z2234⟩,⟨Z3317,(R Z6874 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z341 7),Z4818,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1530 126),Z5572,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2449 u79 79),Z6284,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3522,(R Z7101 u83 83),Z3522,Z3522⟩⟩,⟨⟨(R u92 (R u80 Z584 80) 92),Z5210,(R u92 (R u80 Z584 80) 92),(R u92 (R u80 Z584 80) 92)⟩,⟨Z1782,Z5691,Z1782,Z1782⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6574 u99 99),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3763,Z7372,Z3763,Z3763⟩⟩,⟨⟨(R Z941 u20 20),Z5321,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2018 71),(R (R Z5837 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R Z6744 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4034,(R Z7779 u99 99),Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4632,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5491,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2251,Z6108,Z2251,Z2251⟩,⟨Z3341,Z6897,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z427 65),Z4836,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1579 u63 63),Z5596,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u80 Z2500 80),(R Z6384 u82 82),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3570,(R Z7138 u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z5233,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1836,(R Z5759 u106 106),Z1836,Z1836⟩,⟨Z2764,Z6628,Z2764,Z2764⟩,⟨Z3823,(R Z7557 u82 82),Z3823,Z3823⟩⟩,⟨⟨Z1067,(R Z5375 u106 106),Z1067,Z1067⟩,⟨(R u102 Z2058 102),(R (R Z5865 u63 63) u127 127),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2962 121),(R Z6776 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4240,(R Z7826 u99 99),Z4240,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4350,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5424,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u121 Z2123 121),(R Z5984 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6828 u68 68),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4726 u63 63) u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5520 u63 63) u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2292 u106 106),(R Z6190 u88 88),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3417,Z7005,Z3417,Z3417⟩⟩,⟨⟨Z499,Z4872,Z499,Z499⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5629,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨Z2560,(R Z6438 u83 83),Z2560,Z2560⟩,⟨Z3644,(R Z7203 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z5278,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u102 Z1953 102),(R (R (R Z5785 u63 63) u106 106) u127 127),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2848,Z6688,Z2848,Z2848⟩,⟨Z3868,(R Z7619 u83 83),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4467 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1191,Z5449,Z1191,Z1191⟩,⟨Z2200,(R Z6020 u68 68),Z2200,Z2200⟩,⟨(R u126 Z3203 126),(R Z6858 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4784,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1461,Z5555,Z1461,Z1461⟩,⟨Z2401,(R Z6242 u83 83),Z2401,Z2401⟩,⟨Z3489,(R Z7046 u99 99),Z3489,Z3489⟩⟩,⟨⟨Z555,Z4895,Z555,Z555⟩,⟨Z1732,(R (R Z5651 u63 63) u127 127),Z1732,Z1732⟩,⟨(R u116 Z2644 116),(R Z6502 u88 88),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3708,Z7268,Z3708,Z3708⟩⟩,⟨⟨Z881,Z5299,Z881,Z881⟩,⟨(R u7 Z1984 7),Z5821,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6727 u68 68),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z3994,(R (R Z7713 u88 88) u99 99),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4586 u63 63) u106 106) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1253 57),Z5476,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2239 u99 99),Z6070,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3321,(R Z6880 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4822,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u126 Z1541 126),Z5578,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6354 u82 82),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3530,(R Z7107 u88 88),Z3530,Z3530⟩⟩,⟨⟨Z599,Z5215,Z599,Z599⟩,⟨Z1790,Z5699,Z1790,Z1790⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6584,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3780,(R (R Z7500 u82 82) u83 83),Z3780,Z3780⟩⟩,⟨⟨Z1025,Z5327,Z1025,Z1025⟩,⟨Z2030,Z5848,Z2030,Z2030⟩,⟨(R u121 Z2950 121),(R (R Z6751 u68 68) u83 83),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4046 u63 63) u127 127),(R Z7798 u99 99),(R (R Z4046 u63 63) u127 127),(R (R Z4046 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4654,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 Z1317 92),Z5495,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2255,Z6124,Z2255,Z2255⟩,⟨Z3357,Z6912,Z3357,Z3357⟩⟩,⟨⟨Z440,Z4841,Z440,Z440⟩,⟨Z1590,(R Z5610 u106 106),Z1590,Z1590⟩,⟨(R u57 Z2512 57),(R Z6398 u82 82),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,Z7147,Z3589,Z3589⟩⟩,⟨⟨(R u78 Z686 78),Z5242,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u116 Z1861 116),(R (R (R Z5767 u63 63) u106 106) u127 127),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2770,(R Z6636 u99 99),Z2770,Z2770⟩,⟨Z3828,(R Z7574 u83 83),Z3828,Z3828⟩⟩,⟨⟨Z1074,Z5384,Z1074,Z1074⟩,⟨(R u102 Z2068 102),(R (R Z5870 u63 63) u127 127),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6805 u68 68) u82 82),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4266,Z7837,Z4266,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4386,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1137 7),Z5431,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u106 106),(R Z5996 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u116 Z3114 116),(R (R Z6833 u68 68) u88 88),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4769,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5529,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u46 Z2297 46),Z6204,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3427,(R Z7017 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z515,Z4877,Z515,Z515⟩,⟨(R u1 Z1666 1),Z5633,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6450 u88 88),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3654,(R Z7219 u83 83),Z3654,Z3654⟩⟩,⟨⟨(R u1 Z814 1),Z5283,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1960 102),Z5794,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2855,Z6708,Z2855,Z2855⟩,⟨Z3907,(R (R Z7636 u88 88) u99 99),Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4502,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1203 u20 20),(R Z5464 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2208,Z6032,Z2208,Z2208⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z6863 u68 68) u99 99),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4803 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5560,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2423,(R Z6252 u88 88),Z2423,Z2423⟩,⟨Z3500,Z7052,Z3500,Z3500⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4901,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u102 Z1744 102),(R Z5670 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u116 Z2698 116),(R Z6514 u88 88),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3724,(R Z7274 u99 99),Z3724,Z3724⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5309 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1992 7),(R (R Z5827 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2910 116),(R (R Z6734 u68 68) u82 82),(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨Z4002,(R Z7723 u88 88),Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z88,Z4598,Z88,Z88⟩,⟨(R u121 Z1271 121),Z5483,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,Z6078,Z2243,Z2243⟩,⟨Z3325,(R Z6888 u83 83),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z395 1),(R Z4828 u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5585 u63 63) u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2485,(R Z6366 u82 82),Z2485,Z2485⟩,⟨Z3546,Z7117,Z3546,Z3546⟩⟩,⟨⟨(R Z621 u14 14),Z5219,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1820,(R (R Z5706 u63 63) u127 127),Z1820,Z1820⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6602 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3789,(R Z7535 u82 82),Z3789,Z3789⟩⟩,⟨⟨Z1047,Z5343,Z1047,Z1047⟩,⟨Z2048,Z5853,Z2048,Z2048⟩,⟨(R u121 Z2954 121),(R (R Z6757 u68 68) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4206,Z7809,Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4682,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1358,(R (R Z5502 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2259,Z6138,Z2259,Z2259⟩,⟨Z3375,(R Z6955 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z455,(R (R Z4848 u63 63) u127 127),Z455,Z455⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5614 u106 106),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u57 Z2521 57),(R (R Z6406 u83 83) u88 88),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3608,(R Z7154 u99 99),Z3608,Z3608⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5254,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1893 u38 38),(R Z5772 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z2807 126),(R Z6644 u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3833,(R (R Z7598 u83 83) u99 99),Z3833,Z3833⟩⟩,⟨⟨Z1079,Z5395,Z1079,Z1079⟩,⟨(R u102 Z2072 102),(R Z5956 u68 68),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z3022 57),(R (R (R Z6811 u68 68) u83 83) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4414,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1145 7),Z5437,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2149 46),(R (R Z6004 u68 68) u99 99),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6838 u68 68) u88 88),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z311 7),Z4775,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5544 u106 106),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2336,Z6214,Z2336,Z2336⟩,⟨Z3437,Z7022,Z3437,Z3437⟩⟩,⟨⟨(R Z540 u79 79),Z4886,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u65 Z1694 65),(R (R Z5637 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2629,(R Z6468 u99 99),Z2629,Z2629⟩,⟨Z3665,(R Z7231 u99 99),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z825 1),Z5288,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1969 102),Z5803,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2873 u127 127),(R (R Z6717 u68 68) u82 82),(R Z2873 u127 127),(R Z2873 u127 127)⟩,⟨Z3939,(R Z7669 u99 99),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4554 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1207 u20 20),(R Z5468 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2213,(R Z6048 u82 82),Z2213,Z2213⟩,⟨(R u126 Z3304 126),(R (R Z6868 u68 68) u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4812 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1496,Z5568,Z1496,Z1496⟩,⟨Z2428,(R Z6268 u99 99),Z2428,Z2428⟩,⟨Z3506,(R Z7095 u83 83),Z3506,Z3506⟩⟩,⟨⟨Z576,(R Z5198 u106 106),Z576,Z576⟩,⟨Z1768,Z5678,Z1768,Z1768⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6522 u88 88),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3756,Z7284,Z3756,Z3756⟩⟩,⟨⟨Z932,(R Z5317 u106 106),Z932,Z932⟩,⟨(R u7 Z1997 7),Z5833,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2928 u88 88),(R Z6740 u68 68),(R Z2928 u88 88),(R Z2928 u88 88)⟩,⟨Z4022,Z7771,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4614,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1279 121),(R (R Z5487 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2247,Z6086,Z2247,Z2247⟩,⟨Z3333,Z6893,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z402 1),Z4832,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1556,Z5591,Z1556,Z1556⟩,⟨(R u80 Z2490 80),(R (R Z6376 u82 82) u99 99),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3564,(R Z7123 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z632 78),Z5226,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1827,(R Z5755 u106 106),Z1827,Z1827⟩,⟨Z2755,Z6614,Z2755,Z2755⟩,⟨Z3806,(R Z7542 u82 82),Z3806,Z3806⟩⟩,⟨⟨Z1054,(R (R Z5351 u63 63) u127 127),Z1054,Z1054⟩,⟨(R Z2054 u38 38),Z5860,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z2958 121),(R Z6761 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4223,(R Z7819 u99 99),Z4223,Z4223⟩⟩⟩,⟨⟨⟨Z247,Z4702,Z247,Z247⟩,⟨(R Z1365 u28 28),(R (R Z5508 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2267,Z6150,Z2267,Z2267⟩,⟨Z3384,(R Z6967 u83 83),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z472 78),(R Z4863 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5620,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R (R Z6422 u83 83) u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3615,Z7159,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z722 7),(R Z5270 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1900 102),(R Z5776 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6658,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3858,(R Z7607 u83 83),Z3858,Z3858⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z5411 u63 63) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),(R Z5964 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),(R (R Z6815 u68 68) u83 83),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4331 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5421 u106 106),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u57 Z2097 57),(R (R Z5978 u68 68) u83 83),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3060 121),(R Z6823 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4719 u63 63) u127 127),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5516,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2289 u106 106),(R Z6180 u82 82),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3412,(R Z6987 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z493,Z4868,Z493,Z493⟩,⟨(R u80 Z1635 80),Z5625,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2548 121),(R Z6432 u83 83),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R Z7181 u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z5275 u106 106),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1914,(R (R (R Z5782 u63 63) u106 106) u127 127),Z1914,Z1914⟩,⟨Z2828,Z6676,Z2828,Z2828⟩,⟨Z3863,(R (R Z7614 u83 83) u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4456,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1171 71),(R Z5444 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,(R Z6014 u68 68),Z2194,Z2194⟩,⟨(R u126 Z3199 126),(R Z6855 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4781,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R (R Z5550 u63 63) u106 106) u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6232,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3446,Z7041,Z3446,Z3446⟩⟩,⟨⟨Z546,Z4891,Z546,Z546⟩,⟨Z1715,Z5643,Z1715,Z1715⟩,⟨(R Z2635 u52 52),Z6492,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3690,(R Z7258 u99 99),Z3690,Z3690⟩⟩,⟨⟨(R (R Z859 u82 82) u83 83),Z5295,(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5814,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2878,(R (R Z6724 u68 68) u99 99),Z2878,Z2878⟩,⟨Z3983,(R (R Z7705 u88 88) u99 99),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4576 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1245 57),Z5473,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2236 u99 99),(R Z6060 u88 88),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3318,(R Z6875 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z344 7),Z4819,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1533 126),Z5573,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6292,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3524,(R Z7102 u83 83),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z585 80),(R Z5212 u106 106),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1787,(R (R Z5692 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u116 Z2709 116),(R Z6576 u99 99),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3764,(R Z7379 u99 99),Z3764,Z3764⟩⟩,⟨⟨(R Z942 u20 20),Z5323,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2019 71),(R (R Z5842 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),(R Z6745 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4038,Z7783,Z4038,Z4038⟩⟩⟩,⟨⟨⟨Z163,Z4642,Z163,Z163⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5492,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2252,(R Z6114 u82 82),Z2252,Z2252⟩,⟨Z3351,Z6898,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4837 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1580,(R (R Z5597 u63 63) u127 127),Z1580,Z1580⟩,⟨(R Z2501 u110 110),(R Z6386 u82 82),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3572,Z7140,Z3572,Z3572⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z5234 u63 63) u127 127),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R Z1839 u52 52),(R (R (R Z5760 u63 63) u106 106) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2766,(R Z6630 u99 99),Z2766,Z2766⟩,⟨Z3824,(R Z7561 u82 82),Z3824,Z3824⟩⟩,⟨⟨Z1070,(R Z5378 u106 106),Z1070,Z1070⟩,⟨(R u102 Z2059 102),Z5866,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z2963 121),(R (R Z6794 u68 68) u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4246,(R Z7827 u99 99),Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4357,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1129,Z5427,Z1129,Z1129⟩,⟨(R u121 Z2125 121),(R (R Z5986 u68 68) u88 88),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6830 u68 68) u88 88),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R (R Z4727 u63 63) u127 127),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u92 Z1426 92),Z5524,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2293,(R Z6192 u88 88),Z2293,Z2293⟩,⟨Z3422,(R Z7009 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z500,Z4873,Z500,Z500⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5630,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6440 u83 83),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3645,(R (R Z7208 u82 82) u99 99),Z3645,Z3645⟩⟩,⟨⟨(R u80 Z801 80),Z5279,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u102 Z1954 102),(R Z5786 u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2850 u63 63),Z6698,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z3875,(R Z7623 u83 83),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4478,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1196,Z5451,Z1196,Z1196⟩,⟨Z2202,(R Z6026 u68 68),Z2202,Z2202⟩,⟨(R u126 Z3204 126),(R Z6859 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4789 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5556,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2402,(R Z6244 u83 83),Z2402,Z2402⟩,⟨Z3491,Z7047,Z3491,Z3491⟩⟩,⟨⟨Z561,(R (R Z4897 u63 63) u127 127),Z561,Z561⟩,⟨(R Z1734 u38 38),(R (R Z5652 u63 63) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2665 u83 83) u99 99),(R (R Z6506 u88 88) u99 99),(R (R Z2665 u83 83) u99 99),(R (R Z2665 u83 83) u99 99)⟩,⟨Z3713,Z7271,Z3713,Z3713⟩⟩,⟨⟨Z882,(R (R Z5302 u63 63) u127 127),Z882,Z882⟩,⟨(R u7 Z1986 7),(R (R Z5822 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6728 u68 68),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z3995,(R (R Z7714 u88 88) u99 99),Z3995,Z3995⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1254 57),Z5478,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2240 u99 99),Z6072,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3322,Z6884,Z3322,Z3322⟩⟩,⟨⟨Z387,Z4823,Z387,Z387⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5580 u63 63) u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2454,(R Z6356 u82 82),Z2454,Z2454⟩,⟨Z3531,Z7110,Z3531,Z3531⟩⟩,⟨⟨Z615,Z5216,Z615,Z615⟩,⟨Z1791,(R (R Z5701 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u116 Z2713 116),Z6592,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3782,(R (R Z7505 u82 82) u99 99),Z3782,Z3782⟩⟩,⟨⟨Z1032,Z5331,Z1032,Z1032⟩,⟨Z2035,(R (R Z5849 u63 63) u127 127),Z2035,Z2035⟩,⟨(R u121 Z2951 121),(R Z6752 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4047 u63 63) u127 127),(R Z7799 u99 99),(R (R Z4047 u63 63) u127 127),(R (R Z4047 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4662,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1339 u82 82),Z5496,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2256,(R Z6126 u88 88),Z2256,Z2256⟩,⟨Z3359,Z6913,Z3359,Z3359⟩⟩,⟨⟨Z444,Z4842,Z444,Z444⟩,⟨(R Z1600 u79 79),(R Z5611 u106 106),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u57 Z2515 57),(R Z6400 u82 82),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3591,Z7151,Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R (R Z5246 u63 63) u127 127),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R (R Z1866 u68 68) u99 99),(R Z5768 u106 106),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u126 Z2800 126),(R Z6638 u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3829,(R (R Z7579 u83 83) u88 88),Z3829,Z3829⟩⟩,⟨⟨Z1075,(R (R Z5389 u63 63) u127 127),Z1075,Z1075⟩,⟨(R u102 Z2069 102),(R (R Z5871 u63 63) u127 127),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6806 u68 68) u83 83),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R Z4274 u106 106),Z7843,(R Z4274 u106 106),(R Z4274 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4390,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1139 7),(R Z5433 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z2141 46),(R Z5998 u68 68),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u116 (R u92 Z3115 92) 116),(R (R Z6834 u68 68) u88 88),(R u116 (R u92 Z3115 92) 116),(R u116 (R u92 Z3115 92) 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4770,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u92 Z1430 92),(R (R Z5531 u63 63) u127 127),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u46 Z2299 46),(R Z6206 u99 99),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3428,(R Z7018 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z517,Z4879,Z517,Z517⟩,⟨(R u1 Z1668 1),Z5634,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2598 116),(R Z6452 u88 88),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3656,(R (R Z7220 u83 83) u99 99),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5284 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1962 102),(R (R Z5795 u63 63) u127 127),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2863,(R Z6713 u68 68),Z2863,Z2863⟩,⟨Z3915,(R Z7639 u88 88),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4506,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1204 u20 20),(R Z5465 u106 106),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2209,Z6034,Z2209,Z2209⟩,⟨(R u126 Z3301 126),(R (R Z6864 u68 68) u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4804,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1485,Z5563,Z1485,Z1485⟩,⟨(R Z2425 u63 63),Z6260,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3501,(R (R Z7088 u82 82) u99 99),Z3501,Z3501⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4902 u63 63) u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u102 Z1751 102),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6516 u88 88),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3732,(R Z7275 u99 99),Z3732,Z3732⟩⟩,⟨⟨(R Z886 u20 20),Z5310,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u7 Z1993 7),Z5829,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2912,(R (R Z6735 u68 68) u83 83),Z2912,Z2912⟩,⟨(R Z4010 u106 106),(R Z7727 u88 88),(R Z4010 u106 106),(R Z4010 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4602,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1274 121),Z5484,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2244,Z6080,Z2244,Z2244⟩,⟨Z3326,Z6889,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z396 1),Z4829,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1553,(R (R Z5586 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u80 Z2487 80),(R Z6368 u82 82),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3547,(R Z7120 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z5221 u63 63) u127 127),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1822,(R (R Z5707 u63 63) u127 127),Z1822,Z1822⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6604 u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3801,(R Z7538 u82 82),Z3801,Z3801⟩⟩,⟨⟨Z1049,Z5344,Z1049,Z1049⟩,⟨Z2049,Z5854,Z2049,Z2049⟩,⟨(R u121 Z2955 121),(R Z6758 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4214 u106 106),Z7812,(R Z4214 u106 106),(R Z4214 u106 106)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4686,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1361,(R (R Z5505 u63 63) u127 127),Z1361,Z1361⟩,⟨Z2260,(R Z6142 u99 99),Z2260,Z2260⟩,⟨Z3378,(R Z6959 u83 83),Z3378,Z3378⟩⟩,⟨⟨Z456,(R Z4859 u106 106),Z456,Z456⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5615 u106 106),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u57 Z2522 57),(R (R Z6408 u83 83) u88 88),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3610,(R Z7155 u99 99),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5257 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1894 u38 38),(R (R (R Z5773 u63 63) u106 106) u127 127),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 Z2809 126),(R Z6652 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3835,(R Z7601 u83 83),Z3835,Z3835⟩⟩,⟨⟨Z1082,(R (R Z5396 u63 63) u127 127),Z1082,Z1082⟩,⟨Z2074,(R Z5958 u68 68),Z2074,Z2074⟩,⟨(R u57 Z3032 57),(R (R Z6812 u68 68) u83 83),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4418 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1146 7),Z5438,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,(R Z6006 u68 68),Z2151,Z2151⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6848 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4777,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5546 u106 106),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2342 u110 110),Z6216,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3439,Z7026,Z3439,Z3439⟩⟩,⟨⟨(R Z541 u79 79),Z4887,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1695 65),Z5638,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2631,Z6472,Z2631,Z2631⟩,⟨Z3666,Z7234,Z3666,Z3666⟩⟩,⟨⟨(R u1 Z827 1),Z5289,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5804,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2874,(R (R Z6718 u68 68) u83 83),Z2874,Z2874⟩,⟨Z3951,Z7684,Z3951,Z3951⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4562 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1208 u20 20),(R Z5469 u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2219,(R Z6050 u83 83),Z2219,Z2219⟩,⟨(R u126 Z3305 126),(R Z6869 u68 68),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4814,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1497,Z5569,Z1497,Z1497⟩,⟨Z2429,Z6272,Z2429,Z2429⟩,⟨Z3517,(R (R Z7096 u83 83) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u92 (R u80 Z578 80) 92),Z5199,(R u92 (R u80 Z578 80) 92),(R u92 (R u80 Z578 80) 92)⟩,⟨Z1771,(R (R Z5679 u63 63) u127 127),Z1771,Z1771⟩,⟨(R u116 Z2704 116),(R Z6524 u88 88),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3757,Z7287,Z3757,Z3757⟩⟩,⟨⟨Z935,Z5318,Z935,Z935⟩,⟨(R u71 Z2007 71),(R (R Z5834 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),(R (R Z6741 u68 68) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4026,Z7772,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4618 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1280 121),Z5488,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,Z6092,Z2248,Z2248⟩,⟨Z3335,(R Z6894 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z415 65),Z4833,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1559,Z5593,Z1559,Z1559⟩,⟨Z2497,(R Z6378 u82 82),Z2497,Z2497⟩,⟨Z3566,(R Z7124 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z635 78),Z5230,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1829,(R Z5756 u106 106),Z1829,Z1829⟩,⟨Z2757,Z6616,Z2757,Z2757⟩,⟨Z3818,(R Z7545 u82 82),Z3818,Z3818⟩⟩,⟨⟨Z1058,(R (R Z5362 u63 63) u127 127),Z1058,Z1058⟩,⟨Z2055,(R (R Z5861 u63 63) u127 127),Z2055,Z2055⟩,⟨(R u121 Z2959 121),(R Z6763 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4230,(R Z7820 u99 99),Z4230,Z4230⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4706 u63 63) u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u92 Z1370 92),Z5509,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2273,Z6152,Z2273,Z2273⟩,⟨Z3385,(R Z6968 u83 83),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z477 78),(R Z4864 u106 106),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5621,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R (R Z6424 u83 83) u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,Z7163,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z723 7),(R Z5271 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1902 102),(R Z5777 u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 Z2816 126),Z6660,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3859,(R Z7608 u83 83),Z3859,Z3859⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z5414 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),(R Z5966 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),(R (R Z6817 u68 68) u83 83),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4312 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4334,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1126 u88 88),Z5422,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u57 Z2099 57),(R (R Z5980 u68 68) u83 83),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3069 u127 127),(R Z6824 u68 68),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R (R Z4720 u63 63) u127 127),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u92 Z1423 92),Z5517,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R Z2290 u106 106),(R Z6184 u83 83),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3413,(R Z6988 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z496,Z4869,Z496,Z496⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5626,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u121 Z2550 121),(R Z6434 u83 83),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3633,Z7183,Z3633,Z3633⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R (R (R Z5276 u63 63) u106 106) u127 127),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1923,(R Z5783 u106 106),Z1923,Z1923⟩,⟨Z2837,Z6678,Z2837,Z2837⟩,⟨Z3864,(R (R Z7615 u83 83) u99 99),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4462,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1175 71),Z5447,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,(R Z6016 u68 68),Z2196,Z2196⟩,⟨(R u126 Z3200 126),(R (R Z6856 u68 68) u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4782,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u92 Z1443 92),Z5553,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6238 u82 82),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3447,(R Z7042 u88 88),Z3447,Z3447⟩⟩,⟨⟨Z548,(R (R Z4893 u63 63) u127 127),Z548,Z548⟩,⟨Z1720,(R (R Z5646 u63 63) u127 127),Z1720,Z1720⟩,⟨(R Z2637 u52 52),(R Z6498 u88 88),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3691,(R Z7265 u99 99),Z3691,Z3691⟩⟩,⟨⟨Z871,Z5296,Z871,Z871⟩,⟨Z1977,(R (R Z5815 u63 63) u127 127),Z1977,Z1977⟩,⟨Z2888,(R Z6725 u68 68),Z2888,Z2888⟩,⟨Z3986,(R Z7707 u88 88),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4578 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1248 57),Z5474,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2237 u99 99),Z6066,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3319,(R Z6877 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4820,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u126 Z1535 126),(R (R Z5576 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z6350 u82 82) u83 83),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3525,(R Z7104 u83 83),Z3525,Z3525⟩⟩,⟨⟨(R u92 Z588 92),Z5213,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨Z1788,Z5694,Z1788,Z1788⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6580,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3776,(R (R Z7489 u82 82) u83 83),Z3776,Z3776⟩⟩,⟨⟨Z943,Z5324,Z943,Z943⟩,⟨(R u71 Z2023 71),(R (R Z5846 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6747 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4039,Z7787,Z4039,Z4039⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4646 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5493 u63 63) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2253,(R Z6118 u83 83),Z2253,Z2253⟩,⟨Z3352,Z6900,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z430 65),(R Z4839 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1581,(R Z5608 u106 106),Z1581,Z1581⟩,⟨Z2507,(R Z6390 u82 82),Z2507,Z2507⟩,⟨Z3574,(R Z7145 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z5237 u106 106),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R Z1844 u52 52),(R Z5764 u106 106),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2767,(R Z6632 u99 99),Z2767,Z2767⟩,⟨Z3826,(R (R Z7571 u83 83) u99 99),Z3826,Z3826⟩⟩,⟨⟨Z1072,(R (R (R Z5381 u63 63) u106 106) u127 127),Z1072,Z1072⟩,⟨Z2061,(R (R Z5867 u63 63) u127 127),Z2061,Z2061⟩,⟨(R u121 Z2964 121),(R (R Z6798 u68 68) u82 82),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4249 u63 63) u127 127),(R Z7829 u99 99),(R (R Z4249 u63 63) u127 127),(R (R Z4249 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4362,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),Z5428,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R (R Z5988 u68 68) u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6831 u68 68) u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R (R Z4731 u63 63) u127 127),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u92 Z1427 92),Z5527,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2294 u106 106),Z6200,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3424,Z7012,Z3424,Z3424⟩⟩,⟨⟨Z503,Z4874,Z503,Z503⟩,⟨Z1659,(R (R Z5631 u63 63) u127 127),Z1659,Z1659⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6446 u83 83),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3649,(R Z7210 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),Z5281,(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R u102 Z1956 102),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2851 u63 63),Z6700,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3881,(R Z7624 u83 83),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4486,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1197,Z5452,Z1197,Z1197⟩,⟨Z2206,(R Z6028 u68 68),Z2206,Z2206⟩,⟨(R u126 Z3206 126),(R Z6860 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4790,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5558 u63 63) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2412,Z6248,Z2412,Z2412⟩,⟨Z3495,Z7048,Z3495,Z3495⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4898,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1735 u38 38),(R Z5663 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2695 116),(R (R Z6508 u88 88) u99 99),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3715,(R Z7272 u99 99),Z3715,Z3715⟩⟩,⟨⟨Z883,(R (R Z5306 u63 63) u127 127),Z883,Z883⟩,⟨(R u7 Z1987 7),Z5824,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2905 116),(R Z6730 u68 68),(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨Z3998,(R (R Z7715 u88 88) u99 99),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4590,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1268 121),(R (R Z5480 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2241 u99 99),(R Z6074 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3323,Z6885,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4825 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1544 126),Z5581,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2459,(R (R Z6358 u82 82) u88 88),Z2459,Z2459⟩,⟨Z3534,(R Z7111 u99 99),Z3534,Z3534⟩⟩,⟨⟨Z618,Z5217,Z618,Z618⟩,⟨Z1818,Z5702,Z1818,Z1818⟩,⟨Z2719,Z6598,Z2719,Z2719⟩,⟨Z3783,(R Z7508 u82 82),Z3783,Z3783⟩⟩,⟨⟨Z1044,(R (R Z5339 u63 63) u127 127),Z1044,Z1044⟩,⟨Z2036,(R (R Z5851 u63 63) u127 127),Z2036,Z2036⟩,⟨(R u121 Z2952 121),(R (R Z6753 u68 68) u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4191,(R Z7800 u99 99),Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4666,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1341,(R (R Z5498 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2257,(R Z6128 u88 88),Z2257,Z2257⟩,⟨Z3372,(R (R Z6952 u82 82) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z450,Z4845,Z450,Z450⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5612 u106 106),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u57 Z2516 57),(R Z6402 u83 83),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3593,(R Z7152 u99 99),Z3593,Z3593⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z5248 u106 106),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1871,(R Z5770 u106 106),Z1871,Z1871⟩,⟨(R u126 Z2803 126),(R Z6640 u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3830,(R (R (R Z7581 u83 83) u88 88) u99 99),Z3830,Z3830⟩⟩,⟨⟨Z1076,Z5390,Z1076,Z1076⟩,⟨(R u102 Z2070 102),(R (R Z5872 u63 63) u127 127),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z3020 57),(R (R (R Z6807 u68 68) u83 83) u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4275 u106 106),Z7845,(R Z4275 u106 106),(R Z4275 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4399,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1141 7),Z5434,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z2143 46),(R Z6000 u68 68),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u92 Z3116 92),(R (R Z6835 u68 68) u88 88),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u7 Z306 7),Z4772,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5542 u106 106),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u46 Z2304 46),(R Z6208 u99 99),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3430,(R Z7019 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z519,Z4881,Z519,Z519⟩,⟨(R u1 Z1672 1),Z5635,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u82 82),Z6460,(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3661,(R Z7222 u83 83),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z819 1),Z5285,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u102 Z1963 102),(R (R Z5801 u63 63) u127 127),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2864,(R Z6714 u68 68),Z2864,Z2864⟩,⟨Z3927,Z7656,Z3927,Z3927⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4510 u63 63) u127 127),Z35,Z35⟩,⟨(R Z1205 u20 20),(R Z5466 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2210,Z6040,Z2210,Z2210⟩,⟨(R u126 Z3302 126),(R (R Z6865 u68 68) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4807,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1487,(R (R Z5565 u63 63) u127 127),Z1487,Z1487⟩,⟨(R Z2426 u63 63),Z6262,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3503,(R Z7090 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4903 u63 63) u127 127),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u102 Z1757 102),Z5673,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 Z2700 116),(R Z6518 u88 88),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3753,Z7279,Z3753,Z3753⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5311 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1995 7),(R (R Z5831 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2916 116),(R Z6736 u68 68),(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨Z4014,(R Z7729 u88 88),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4603,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1276 121),Z5485,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z6082,Z2245,Z2245⟩,⟨Z3327,(R Z6890 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z398 1),Z4830,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1554,(R Z5588 u106 106),Z1554,Z1554⟩,⟨Z2488,(R Z6372 u82 82),Z2488,Z2488⟩,⟨Z3550,(R (R Z7121 u88 88) u99 99),Z3550,Z3550⟩⟩,⟨⟨Z625,Z5223,Z625,Z625⟩,⟨Z1823,(R Z5753 u106 106),Z1823,Z1823⟩,⟨(R (R Z2744 u54 54) u61 61),Z6610,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3803,(R (R Z7539 u82 82) u99 99),Z3803,Z3803⟩⟩,⟨⟨Z1051,Z5345,Z1051,Z1051⟩,⟨(R Z2052 u38 38),(R (R Z5856 u63 63) u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2956 121),(R Z6759 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4215 u106 106),Z7814,(R Z4215 u106 106),(R Z4215 u106 106)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4691 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1363 u28 28),Z5506,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2261,(R Z6144 u99 99),Z2261,Z2261⟩,⟨Z3380,(R (R Z6964 u83 83) u99 99),Z3380,Z3380⟩⟩,⟨⟨(R Z462 u14 14),(R Z4861 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1606,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1606,Z1606⟩,⟨(R u57 Z2524 57),(R Z6416 u83 83),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3613,(R Z7157 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z719 7),(R Z5268 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1897,(R Z5774 u106 106),Z1897,Z1897⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6654,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3837,(R Z7604 u83 83),Z3837,Z3837⟩⟩,⟨⟨Z1088,(R (R Z5402 u63 63) u127 127),Z1088,Z1088⟩,⟨Z2081,(R Z5960 u68 68),Z2081,Z2081⟩,⟨(R u57 Z3033 57),(R (R Z6813 u68 68) u83 83),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4419 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1148 7),Z5439,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2154 46),(R Z6008 u68 68),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6849 u68 68) u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4778,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u92 Z1436 92),(R Z5547 u106 106),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R Z2344 u110 110),Z6218,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3441,Z7027,Z3441,Z3441⟩⟩,⟨⟨Z543,(R (R Z4888 u63 63) u127 127),Z543,Z543⟩,⟨(R u65 Z1704 65),Z5639,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z6476,Z2632,Z2632⟩,⟨Z3668,(R (R Z7241 u88 88) u99 99),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z828 1),Z5290,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5807,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R Z2875 u127 127),(R Z6719 u68 68),(R Z2875 u127 127),(R Z2875 u127 127)⟩,⟨Z3959,(R (R Z7698 u88 88) u99 99),Z3959,Z3959⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4567 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,(R Z5470 u106 106),Z1235,Z1235⟩,⟨Z2222,(R Z6052 u83 83),Z2222,Z2222⟩,⟨(R u126 Z3306 126),(R Z6870 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4816 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1498,Z5570,Z1498,Z1498⟩,⟨Z2432,Z6276,Z2432,Z2432⟩,⟨Z3519,(R Z7099 u83 83),Z3519,Z3519⟩⟩,⟨⟨(R u80 Z579 80),(R (R Z5207 u63 63) u127 127),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1773,Z5685,Z1773,Z1773⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6530 u88 88),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3760,Z7289,Z3760,Z3760⟩⟩,⟨⟨(R Z938 u20 20),Z5319,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2012 71),Z5835,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),(R Z6742 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4027,(R Z7777 u99 99),Z4027,Z4027⟩⟩⟩,⟨⟨⟨Z156,Z4630,Z156,Z156⟩,⟨Z1288,Z5489,Z1288,Z1288⟩,⟨Z2249,Z6100,Z2249,Z2249⟩,⟨Z3337,Z6895,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z418 65),Z4834,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1565,Z5594,Z1565,Z1565⟩,⟨(R u80 Z2498 80),(R Z6380 u82 82),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3568,(R Z7125 u88 88),Z3568,Z3568⟩⟩,⟨⟨Z644,Z5231,Z644,Z644⟩,⟨Z1831,(R Z5757 u106 106),Z1831,Z1831⟩,⟨Z2758,Z6620,Z2758,Z2758⟩,⟨Z3821,(R (R Z7547 u82 82) u99 99),Z3821,Z3821⟩⟩,⟨⟨Z1060,(R Z5373 u106 106),Z1060,Z1060⟩,⟨(R Z2056 u38 38),(R (R Z5862 u63 63) u127 127),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u121 Z2960 121),(R (R Z6772 u68 68) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4238,(R Z7823 u99 99),Z4238,Z4238⟩⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4707 u63 63) u127 127),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u92 Z1373 92),(R Z5511 u106 106),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2274,Z6166,Z2274,Z2274⟩,⟨Z3386,Z6977,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z478 78),(R Z4865 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5622,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6426 u83 83),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3617,Z7164,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z725 7),(R Z5272 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1903 102),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6664,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3860,(R Z7611 u83 83),Z3860,Z3860⟩⟩,⟨⟨Z1112,Z5415,Z1112,Z1112⟩,⟨(R u57 Z2091 57),(R Z5968 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3048 121),(R (R Z6818 u68 68) u88 88),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29530 ok29530)
