import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s21589 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136353133035596) (lf 155653) (lf 155653)) (node (lf 127555161325704) (lf 7674728321559367811092) (lf 127555161325704) (lf 127555161325704)) (lf 48934106603545) (lf 3309863)) (node (node (lf 5435957257) (lf 1130507969201946632) (lf 5435957257) (lf 5435957257)) (lf 99517816152213) (lf 123709622460577) (lf 3408249)) (node (node (lf 1677893641) (lf 1130494776672829472) (lf 1677893641) (lf 1677893641)) (lf 106115691323553) (lf 7449698347) (lf 105563585773596)) (node (node (lf 106113677893785) (lf 1130534363252768862) (lf 106113677893785) (lf 106113677893785)) (lf 1712331) (lf 16712130775) (lf 9150449850652492824628))) (node (node (node (lf 1409359877) (lf 1785946) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416805) (lf 8560262110191096102934) (lf 59926672416805) (lf 59926672416805)) (lf 136903762026649) (lf 3522875)) (node (node (lf 1220629) (lf 1130500272888872972) (lf 1220629) (lf 1220629)) (lf 1107989974220161174) (lf 129757540286628) (lf 85772107743256)) (node (node (lf 972861642219094152) (lf 1130525563267301412) (lf 972861642219094152) (lf 972861642219094152)) (lf 8338874188302428700867) (lf 1941677) (lf 131951865233436)) (node (node (lf 11476983971) (lf 7674728314962298044424) (lf 11476983971) (lf 11476983971)) (lf 1513271053890756624) (lf 16779149532) (lf 136351522422836))) (node (node (node (lf 13221798021) (lf 9150666036628746534988) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 8560081977201117233194) (lf 3154468903) (lf 3154468903)) (lf 14832853197) (lf 3211601)) (node (node (lf 117108525670533) (lf 1130512368053829652) (lf 117108525670533) (lf 117108525670533)) (lf 4228358171) (lf 128108608643271) (lf 100065759117336)) (node (node (lf 18143888236565) (lf 1130517867088445482) (lf 18143888236565) (lf 18143888236565)) (lf 15503777987) (lf 13577312604388730732592) (lf 100067101294636)) (node (node (lf 1417381) (lf 7969660049559096819724) (lf 1417381) (lf 1417381)) (lf 14698569875) (lf 3293449) (lf 9150503894947532996662))) (node (node (node (lf 112711552966797) (lf 136355548954736) (lf 112711552966797) (lf 112711552966797)) (lf 16174686381) (lf 15101321435) (lf 3228009)) (node (node (lf 118209782145171) (lf 1130531059885998102) (lf 118209782145171) (lf 118209782145171)) (lf 4094074909) (lf 197920146923622) (lf 131951596797976)) (node (node (lf 990879889489035404) (lf 1130531062570352702) (lf 990879889489035404) (lf 990879889489035404)) (lf 44535388921869) (lf 2056419) (lf 8855355984270085161004)) (node (node (lf 127005875298467) (lf 8560027917512914272268) (lf 127005875298467) (lf 127005875298467)) (lf 65427317907527) (lf 3195163) (lf 136352327729216)))) (node (node (node (node (lf 548883) (lf 126458065109076) (lf 548883) (lf 548883)) (node (lf 385067) (lf 8560262109091584475156) (lf 385067) (lf 385067)) (lf 66526963769429) (lf 3211569)) (node (node (lf 1204243) (lf 1130522262853320712) (lf 1204243) (lf 1204243)) (lf 12148048020) (lf 1013430876934635680) (lf 3506553)) (node (node (lf 88520954929301) (lf 1130512368859136032) (lf 88520954929301) (lf 88520954929301)) (lf 106115624206496) (lf 1630362445313294378) (lf 126454307012636)) (node (node (lf 105563922071704) (lf 6124949611188743929864) (lf 105563922071704) (lf 105563922071704)) (lf 1663175) (lf 16577650871) (lf 117659824472116))) (node (node (node (lf 2483134469) (lf 1835104) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 7969759141945038684196) (lf 97318390292621) (lf 97318390292621)) (lf 1117012018962530456) (lf 3162439)) (node (node (lf 46732801187861) (lf 1130517865075179532) (lf 46732801187861) (lf 46732801187861)) (lf 3691421721) (lf 61029942616135) (lf 94568200896536)) (node (node (lf 2080612379) (lf 1130507971215212582) (lf 2080612379) (lf 2080612379)) (lf 13758931139) (lf 1648379043718676526) (lf 7527082324569524437036)) (node (node (lf 15235113123) (lf 5534689831825006821388) (lf 15235113123) (lf 15235113123)) (lf 131956429430988) (lf 3227907) (lf 105565330604086))) (node (node (node (lf 145136608681988) (lf 136353669906516) (lf 145136608681988) (lf 145136608681988)) (node (lf 7449468967) (lf 8781623070961850581072) (lf 7449468967) (lf 7449468967)) (lf 15101304989) (lf 3424597)) (node (node (lf 7822122132367603810436) (lf 1130488178931875862) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228210715) (lf 135805726941351) (lf 117657945423896)) (node (node (lf 10478020867438799962132) (lf 1130507971886301232) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1663051) (lf 1085498367919587536) (lf 8855301941074556616748)) (node (node (lf 12148121765) (lf 5903633720499123699724) (lf 12148121765) (lf 12148121765)) (lf 12544308434414017740820) (lf 3244301) (lf 9150548930943806783542))) (node (node (node (lf 112161730035853) (lf 138001460928574) (lf 112161730035853) (lf 112161730035853)) (lf 3691421747) (lf 1843297) (lf 3457387)) (node (node (lf 117659959230615) (lf 1130494776270176282) (lf 117659959230615) (lf 117659959230615)) (lf 12886466742) (lf 1908967) (lf 7084324429206577840156)) (node (node (lf 6375612447) (lf 1130517868967493702) (lf 6375612447) (lf 6375612447)) (lf 12249124496039062568972) (lf 1859763) (lf 117659287601196)) (node (node (lf 15637733541) (lf 7674638245168773726220) (lf 15637733541) (lf 15637733541)) (lf 135804250415303) (lf 3211553) (lf 8486466149786613104704)))) (node (node (node (node (lf 1335429) (lf 119861129461846) (lf 1335429) (lf 1335429)) (node (lf 11544125602) (lf 7453232285785140805654) (lf 11544125602) (lf 11544125602)) (lf 123709622509781) (lf 3391797)) (node (node (lf 10403094675) (lf 666609718516678668) (lf 10403094675) (lf 10403094675)) (lf 3691307031) (lf 1859747) (lf 3391869)) (node (node (lf 119307817394327) (lf 1130534359092019232) (lf 119307817394327) (lf 119307817394327)) (lf 5033730115) (lf 892973) (lf 8265060165114212745244)) (node (node (lf 1335331) (lf 5682272789415183171592) (lf 1335331) (lf 1335331)) (lf 1958087) (lf 16712122600) (lf 8855355988668131672116))) (node (node (node (lf 10000343173) (lf 1966192) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693907620) (lf 8560262117887677497380) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 52232909840411) (lf 3293511)) (node (node (lf 117108525670547) (lf 1130485979774369812) (lf 117108525670547) (lf 117108525670547)) (lf 8120623129) (lf 61029808365639) (lf 94568200896536)) (node (node (lf 6107160603) (lf 1130522264866586662) (lf 6107160603) (lf 6107160603)) (lf 14295801989) (lf 62129856946225) (lf 8486313016404165951532)) (node (node (lf 1315075282931302404) (lf 6124985642184786214924) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 14430150867) (lf 3318163) (lf 123157516910646))) (node (node (node (lf 10201669764) (lf 126458199326806) (lf 10201669764) (lf 10201669764)) (lf 62125695672337) (lf 1826911) (lf 3162463)) (node (node (lf 7822230220957885309060) (lf 1130496975025029142) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 532541) (lf 9076870068535266394278) (lf 136349643374616)) (node (node (lf 86322065875085) (lf 1130522265537675312) (lf 86322065875085) (lf 86322065875085)) (lf 1486237360156401730) (lf 1085497268139327664) (lf 117659287601196)) (node (node (lf 1324087980348203042) (lf 7674521151578461880332) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 990910679573217428) (lf 3244303) (lf 8855473083357955145782))) (node (node (node (lf 385055) (lf 1130484879457419272) (lf 385055) (lf 385055)) (lf 12148170915) (lf 53332287299617) (lf 3342703)) (node (node (lf 13745439023113) (lf 1130511268944838682) (lf 13745439023113) (lf 13745439023113)) (lf 1581121) (lf 16712081641) (lf 8855211860285916020764)) (node (node (lf 4228112407) (lf 1130517869235929162) (lf 4228112407) (lf 4228112407)) (lf 114912724033677) (lf 958549) (lf 126455380754476)) (node (node (lf 11879620745) (lf 8560262104693537964044) (lf 11879620745) (lf 11879620745)) (lf 8191327264458147414166) (lf 3326241) (lf 119859653066816)))) (node (node (node (node (lf 1597603) (lf 1753174) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 7453367393773962166294) (lf 26941055131661) (lf 26941055131661)) (lf 123709622509721) (lf 3227961)) (node (node (lf 12013723795) (lf 1130491476795719692) (lf 12013723795) (lf 12013723795)) (lf 105015642841239) (lf 15637979301) (lf 3506557)) (node (node (lf 119307280490633) (lf 1130507971080994852) (lf 119307280490633) (lf 119307280490633)) (lf 13624713411) (lf 1974509) (lf 116558702215196)) (node (node (lf 2886000675) (lf 6125039683181291503624) (lf 2886000675) (lf 2886000675)) (lf 62128917192781) (lf 208914994790460) (lf 8855401024664405458996))) (node (node (node (lf 11074117765) (lf 117661435084876) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 7453340380972290916390) (lf 3288719403) (lf 3288719403)) (lf 9224371956933029675162) (lf 3342667)) (node (node (lf 99516071190661) (lf 1130494775867523092) (lf 99516071190661) (lf 99516071190661)) (lf 8120705049) (lf 65428391780391) (lf 98966247473176)) (node (node (lf 14631010459) (lf 1130500274902138922) (lf 14631010459) (lf 14631010459)) (lf 179227241013314) (lf 62129722695761) (lf 7084369473998944649260)) (node (node (lf 1351843) (lf 7231790286609372577804) (lf 1351843) (lf 1351843)) (lf 14698602707) (lf 3178761) (lf 1490998))) (node (node (node (lf 9887797112474236461060) (lf 131956025983066) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 91882494649641645491191824) (lf 12913153249393756520478) (lf 3490145)) (node (node (lf 10256777044238889312274) (lf 1130514567211335702) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 4362575925) (lf 9076870067985174806694) (lf 8855392002071987912728)) (node (node (lf 720662262378037388) (lf 1130512370872401982) (lf 720662262378037388) (lf 720662262378037388)) (lf 119860459299010) (lf 2056439) (lf 1409068)) (node (node (lf 10847144912193109418018) (lf 6125039685380314759180) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 52232775721031) (lf 3162391) (lf 116561118134336))) (node (node (node (lf 3288473613) (lf 1130493675550572552) (lf 3288473613) (lf 3288473613)) (lf 819754100241744018) (lf 123710025179297) (lf 3506545)) (node (node (lf 1677910025) (lf 1130525562596212762) (lf 1677910025) (lf 1677910025)) (lf 4362592289) (lf 7449976907) (lf 98966515908636)) (node (node (lf 18143888220177) (lf 1130525566220091472) (lf 18143888220177) (lf 18143888220177)) (lf 8707800064226900869260) (lf 8121147447) (lf 8043600170231632674868)) (node (node (lf 96768164659336) (lf 8781397857995132813332) (lf 96768164659336) (lf 96768164659336)) (lf 9076798001593970114710) (lf 3162407) (lf 116561923440716))))) (node (node (node (node (node (lf 286725) (lf 117661971955796) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 7969885233938512265236) (lf 1400875) (lf 1400875)) (lf 66526963769431) (lf 3326247)) (node (node (lf 3288604689) (lf 1130512367248523272) (lf 3288604689) (lf 3288604689)) (lf 12148162724) (lf 1013431976714764496) (lf 3424633)) (node (node (lf 2214797321) (lf 1130496975696117792) (lf 2214797321) (lf 2214797321)) (lf 106115624206496) (lf 6644391979) (lf 8855301932278463594524)) (node (node (lf 123705863938201) (lf 5460866824533992112136) (lf 123705863938201) (lf 123705863938201)) (lf 1712327) (lf 16712130743) (lf 105565196386356))) (node (node (node (lf 2483101701) (lf 126458870415456) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 8781623039076013375510) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 136904298930329) (lf 3350935)) (node (node (lf 29139004497941) (lf 1130507969470382092) (lf 29139004497941) (lf 29139004497941)) (lf 1107986125593821334) (lf 129757942939812) (lf 8855139800492854706200)) (node (node (lf 972865490711134344) (lf 1130534359360454692) (lf 972865490711134344) (lf 972865490711134344)) (lf 1613893) (lf 15906480301) (lf 6715425585324827770924)) (node (node (lf 12013854883) (lf 7674755336560062316552) (lf 12013854883) (lf 12013854883)) (lf 15101206733) (lf 3187075) (lf 105565330604086))) (node (node (node (lf 1122313) (lf 9150548947436481200212) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 8560262121186212380714) (lf 4228243499) (lf 4228243499)) (lf 14832853149) (lf 3244369)) (node (node (lf 117110136348821) (lf 1130514567077117972) (lf 117110136348821) (lf 117110136348821)) (lf 4093992987) (lf 128108608413863) (lf 105563317338136)) (node (node (lf 18143888236557) (lf 1130525563669954602) (lf 18143888236557) (lf 18143888236557)) (lf 127008023044291) (lf 132507192074449) (lf 105564659515436)) (node (node (lf 12148056197) (lf 8191020978444014092300) (lf 12148056197) (lf 12148056197)) (lf 1744981) (lf 3326217) (lf 112162400469046))) (node (node (node (lf 94568470126724) (lf 137999045009434) (lf 94568470126724) (lf 94568470126724)) (lf 132504104607917) (lf 15101321431) (lf 3309929)) (node (node (lf 100065759912082) (lf 1130534358420930582) (lf 100065759912082) (lf 100065759912082)) (lf 4094009373) (lf 1621361844068098150) (lf 136349643374616)) (node (node (lf 2214846491) (lf 1130534361105285182) (lf 2214846491) (lf 2214846491)) (lf 42336231399437) (lf 2056403) (lf 9150503889449974857772)) (node (node (lf 126456052375714) (lf 8781388846397831544844) (lf 126456052375714) (lf 126456052375714)) (lf 52232641372183) (lf 3440925) (lf 1572928)))) (node (node (node (node (lf 548899) (lf 131955623329876) (lf 548899) (lf 548899)) (node (lf 11544125602) (lf 6272586621870053474326) (lf 11544125602) (lf 11544125602)) (lf 53332287332377) (lf 3244337)) (node (node (lf 1543675923) (lf 1130525561388253192) (lf 1543675923) (lf 1543675923)) (lf 1499191) (lf 843875) (lf 3187075)) (node (node (lf 84122774184073) (lf 1130514567882424352) (lf 84122774184073) (lf 84122774184073)) (lf 12953452704) (lf 1941613) (lf 131951865233436)) (node (node (lf 123156108116120) (lf 7231754255613330292744) (lf 123156108116120) (lf 123156108116120)) (lf 1827019) (lf 2039929) (lf 123157382692916))) (node (node (node (lf 2483200005) (lf 131956831289446) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 8560054952304818077732) (lf 95119232770189) (lf 95119232770189)) (lf 1117015867454570648) (lf 3211591)) (node (node (lf 99516071190675) (lf 1130522263121756172) (lf 99516071190675) (lf 99516071190675)) (lf 8120623157) (lf 61029942616103) (lf 7527046284777389129752)) (node (node (lf 1946378259) (lf 1130512369261789222) (lf 1946378259) (lf 1946378259)) (lf 14295802051) (lf 16175194343) (lf 7822230229749414133804)) (node (node (lf 8338730055520019054755) (lf 5682263784414951669772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5839167571) (lf 3252619) (lf 112162400469046))) (node (node (node (lf 145137145552900) (lf 9150566962934502342742) (lf 145137145552900) (lf 145137145552900)) (lf 7449600047) (lf 14832804045) (lf 3490133)) (node (node (lf 7822230220957885309074) (lf 1130491477466808342) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3422904347) (lf 131407143297191) (lf 123155503644696)) (node (node (lf 10478020867438799912972) (lf 1130512369932877872) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 50032947060803) (lf 1085498367919587504) (lf 9150449846254446313516)) (node (node (lf 11611185285) (lf 6051207673089068548108) (lf 11611185285) (lf 11611185285)) (lf 12544308436063486509076) (lf 3293453) (lf 117659958689846))) (node (node (node (lf 918828892453707908) (lf 138002266234954) (lf 918828892453707908) (lf 918828892453707908)) (lf 434227) (lf 53332690018385) (lf 3244399)) (node (node (lf 117659959222418) (lf 1130496975293464602) (lf 117659959222418) (lf 117659959222418)) (lf 1573055) (lf 136905372803303) (lf 94568469331996)) (node (node (lf 2080595991) (lf 1130525565549002822) (lf 2080595991) (lf 2080595991)) (lf 12249124497688531337228) (lf 1728691) (lf 8486484153190006341676)) (node (node (lf 11879637129) (lf 7969786150348663422988) (lf 11879637129) (lf 11879637129)) (lf 119311441649815) (lf 3244321) (lf 8855401031261475225664)))) (node (node (node (node (lf 1597573) (lf 123159664394326) (lf 1597573) (lf 1597573)) (node (lf 1400994) (lf 8781397859094644441110) (lf 1400994) (lf 1400994)) (lf 136903762043093) (lf 3522869)) (node (node (lf 12013707411) (lf 1130484879725854732) (lf 12013707411) (lf 12013707411)) (lf 34638307680295) (lf 15504007363) (lf 3416479)) (node (node (lf 119307280507017) (lf 1130494776941264932) (lf 119307280507017) (lf 119307280507017)) (lf 5033746499) (lf 7584194637) (lf 8486421093999130017820)) (node (node (lf 2617548835) (lf 5903633718300100444168) (lf 2617548835) (lf 2617548835)) (lf 1958111) (lf 16712122584) (lf 8855392017465150701620))) (node (node (node (lf 11074084997) (lf 2031736) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907596) (lf 8781623046772594769956) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 50033349713947) (lf 3342663)) (node (node (lf 117110136283283) (lf 1130488178797658132) (lf 117110136283283) (lf 117110136283283)) (lf 4362510361) (lf 61029808365607) (lf 98966247473176)) (node (node (lf 6107127827) (lf 1130525563401519142) (lf 6107127827) (lf 6107127827)) (lf 954875284410613892) (lf 62129856913489) (lf 8855247897879028072492)) (node (node (lf 1315079680977813508) (lf 6272559594774731063308) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 14698586323) (lf 3350935) (lf 126456051843126))) (node (node (node (lf 1155085) (lf 131955757547606) (lf 1155085) (lf 1155085)) (lf 11215908654132681342992) (lf 53332690034775) (lf 3211615)) (node (node (lf 47832447000599) (lf 1130500273559961622) (lf 47832447000599) (lf 47832447000599)) (lf 499765) (lf 8781695141208057757862) (lf 1245208)) (node (node (lf 88521223348365) (lf 1130525564072607792) (lf 88521223348365) (lf 88521223348365)) (lf 13758980291) (lf 974931) (lf 123156845821996)) (node (node (lf 1324114368627269666) (lf 8559964867118130970636) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 990909030104334484) (lf 3260687) (lf 126456051843126))) (node (node (node (lf 148437157003280) (lf 1130485978969063432) (lf 148437157003280) (lf 148437157003280)) (lf 12148170899) (lf 1585320401457315920) (lf 3441009)) (node (node (lf 1677910037) (lf 1130512368456482842) (lf 1677910037) (lf 1677910037)) (lf 4362592317) (lf 1974505) (lf 7084360458003596869660)) (node (node (lf 6375596055) (lf 1130525565817438282) (lf 6375596055) (lf 6375596055)) (lf 121509793800333) (lf 958517) (lf 9150666019036560490540)) (node (node (lf 15637815461) (lf 8781623033578455236620) (lf 15637815461) (lf 15637815461)) (lf 9076798002144061571222) (lf 3178789) (lf 126456722931776)))) (node (node (node (node (lf 106663500726404) (lf 123159932829786) (lf 106663500726404) (lf 106663500726404)) (node (lf 33538124898341) (lf 7674728322658879438870) (lf 33538124898341) (lf 33538124898341)) (lf 136903762043033) (lf 3277113)) (node (node (lf 14161207443) (lf 1130493675819008012) (lf 14161207443) (lf 14161207443)) (lf 105015642742935) (lf 129757943185604) (lf 3539325)) (node (node (lf 119307817394313) (lf 1130512369127571492) (lf 119307817394313) (lf 119307817394313)) (lf 14161584323) (lf 16175177933) (lf 8486484144393913319452)) (node (node (lf 6644097059) (lf 7969714090555602108424) (lf 6644097059) (lf 6644097059)) (lf 1513262256791060496) (lf 2056429) (lf 117659824472116))) (node (node (node (lf 13221601413) (lf 9150566957436944203852) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 8781505954281794551846) (lf 3288719399) (lf 3288719399)) (lf 9224362949183415074970) (lf 3457357)) (node (node (lf 117108257235077) (lf 1130496974890811412) (lf 117108257235077) (lf 117108257235077)) (lf 1405158271735988248) (lf 61029808136231) (lf 7527091320773662916632)) (node (node (lf 119857237680274) (lf 1130507971483648042) (lf 119857237680274) (lf 119857237680274)) (lf 179227241136199) (lf 62129454063665) (lf 100067101294636)) (node (node (lf 11611185315) (lf 7305577262904345001996) (lf 11611185315) (lf 11611185315)) (lf 14430134467) (lf 3211529) (lf 7896125297933001785398))) (node (node (node (lf 9887797121270329483268) (lf 126458870415456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11216124835161333678096) (lf 1576312652513853470) (lf 3514795)) (node (node (lf 10256777044239291973655) (lf 1130517865746268182) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 4362575917) (lf 1908841) (lf 116558433779736)) (node (node (lf 990879889489084564) (lf 1130514569895690302) (lf 990879889489084564) (lf 990879889489084564)) (lf 1679437) (lf 2023651) (lf 7822338316140471222316)) (node (node (lf 12282290339) (lf 6125057699778824273932) (lf 12282290339) (lf 12282290339)) (lf 52232775720983) (lf 3227927) (lf 117660629778496))) (node (node (node (lf 5435957261) (lf 1130494775062216712) (lf 5435957261) (lf 5435957261)) (lf 1482805) (lf 123710025113761) (lf 3359091)) (node (node (lf 48929945346057) (lf 1130531060154433562) (lf 48929945346057) (lf 48929945346057)) (lf 35738356162593) (lf 7449976875) (lf 100066027552796)) (node (node (lf 87045020344130017658339344) (lf 1130531063778312272) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 8707854109071898132620) (lf 7986798679) (lf 100067638165556)) (node (node (lf 127555161342116) (lf 7969759133148945661972) (lf 127555161342116) (lf 127555161342116)) (lf 1777753) (lf 3211559) (lf 117661435084876))))) (node (node (node (node (node (lf 548869) (lf 119860995244116) (lf 548869) (lf 548869)) (node (lf 3154485291) (lf 7674755343157132083220) (lf 3154485291) (lf 3154485291)) (lf 53332287348761) (lf 3457325)) (node (node (lf 5436088337) (lf 1130514566271811592) (lf 5436088337) (lf 5436088337)) (lf 12148162708) (lf 1013431976714764448) (lf 3449251)) (node (node (lf 5972959257) (lf 1130500274231050272) (lf 5972959257) (lf 5972959257)) (lf 12953567408) (lf 1630363545496207434) (lf 116558702215196)) (node (node (lf 123708011454621) (lf 5534653800828964536328) (lf 123708011454621) (lf 123708011454621)) (lf 1827025) (lf 16577781975) (lf 112162266251316))) (node (node (node (lf 4630585349) (lf 131956428636256) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307602444) (lf 8560262112390119358490) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1117015867454570708) (lf 3547567)) (node (node (lf 46731190542357) (lf 1130512367516958732) (lf 46731190542357) (lf 46731190542357)) (lf 9076653868811560468630) (lf 1892455) (lf 85772107743256)) (node (node (lf 972865490711117960) (lf 1130496976098770982) (lf 972865490711117960) (lf 972865490711117960)) (lf 1459208065340948484) (lf 1957999) (lf 7084360466799689891884)) (node (node (lf 15235080355) (lf 8781587002582412951560) (lf 15235080355) (lf 15235080355)) (lf 16175079633) (lf 3195139) (lf 7527136373262611120182))) (node (node (node (lf 1188963496839159812) (lf 9150566961834990714964) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 7449468971) (lf 8560289153779092930622) (lf 7449468971) (lf 7449468971)) (lf 15101305045) (lf 3342673)) (node (node (lf 117110136283269) (lf 1130517865612050452) (lf 117110136283269) (lf 117110136283269)) (lf 4228276267) (lf 131407143526567) (lf 112160387203096)) (node (node (lf 15944730714125) (lf 1130531061228175402) (lf 15944730714125) (lf 15944730714125)) (lf 15503909063) (lf 132507192074417) (lf 7527136367765052981292)) (node (node (lf 1482917) (lf 8559955859918876213260) (lf 1482917) (lf 1482917)) (lf 12544308436063486623812) (lf 3178765) (lf 8855392018564662329398))) (node (node (node (lf 112160656171140) (lf 138000118751274) (lf 112160656171140) (lf 112160656171140)) (lf 16174817457) (lf 14967070935) (lf 3342697)) (node (node (lf 117657945956498) (lf 1130491477735243802) (lf 117657945956498) (lf 117657945956498)) (lf 1564735) (lf 197920146980969) (lf 6641602571436743295004)) (node (node (lf 2214846487) (lf 1130534361507938372) (lf 2214846487) (lf 2214846487)) (lf 44535388872717) (lf 2056371) (lf 112161729380396)) (node (node (lf 11879637157) (lf 7969759128750899150860) (lf 11879637157) (lf 11879637157)) (lf 119311441748167) (lf 3522845) (lf 8855392024062220468288)))) (node (node (node (node (lf 1161964990027153412) (lf 136353669906516) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11544125602) (lf 7969714098252183502870) (lf 11544125602) (lf 11544125602)) (lf 66526426865689) (lf 3309873)) (node (node (lf 1812127763) (lf 1130531058946473992) (lf 1812127763) (lf 1812127763)) (lf 4228309031) (lf 1892579) (lf 3219847)) (node (node (lf 119307280507029) (lf 1130517866417356832) (lf 119307280507029) (lf 119307280507029)) (lf 1597507) (lf 925805) (lf 136349911810076)) (node (node (lf 123158188531868) (lf 7453115184498247565320) (lf 123158188531868) (lf 123158188531868)) (lf 1958091) (lf 8121032793) (lf 136351522422836))) (node (node (node (lf 4630814725) (lf 1884262) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 7969786163542802956324) (lf 97318390243469) (lf 97318390243469)) (lf 1117015867454554264) (lf 3227975)) (node (node (lf 117108257235091) (lf 1130525561656688652) (lf 117108257235091) (lf 117108257235091)) (lf 4362526745) (lf 65427989127239) (lf 7822194189957278826520)) (node (node (lf 50029725442067) (lf 1130514568285077542) (lf 50029725442067) (lf 50029725442067)) (lf 14295867589) (lf 16108085478) (lf 8043591158634331406380)) (node (node (lf 1351717) (lf 5903624713299868942348) (lf 1351717) (lf 1351717)) (lf 6107603027) (lf 3285391) (lf 116560447045686))) (node (node (node (lf 145137145610249) (lf 119861129461846) (lf 145137145610249) (lf 145137145610249)) (lf 1450033) (lf 14832803997) (lf 3539285)) (node (node (lf 7822230218758660702340) (lf 1130493676490096662) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1414164371881738282) (lf 135805189808295) (lf 126454038577176)) (node (node (lf 88521223397525) (lf 1130514568956166192) (lf 88521223397525) (lf 88521223397525)) (lf 6107537483) (lf 1085498367919390896) (lf 105564659515436)) (node (node (lf 12148056197) (lf 7231799293808627335180) (lf 12148056197) (lf 12148056197)) (lf 119311307415701) (lf 3162383) (lf 8486484158687564480566))) (node (node (node (lf 253969) (lf 138003608412254) (lf 253969) (lf 253969)) (lf 450611) (lf 53332690018337) (lf 3285391)) (node (node (lf 1253401) (lf 1130500273828397082) (lf 1253401) (lf 1253401)) (lf 12886466742) (lf 16175145191) (lf 7527046286976412385308)) (node (node (lf 4228112411) (lf 1130531063107223622) (lf 4228112411) (lf 4228112411)) (lf 114912724082829) (lf 1126035161941164210) (lf 8855419034664868462636)) (node (node (lf 15637815463) (lf 8560081960708442816524) (lf 15637815463) (lf 15637815463)) (lf 122609976533143) (lf 3277089) (lf 117660629778496)))) (node (node (node (node (lf 1335443) (lf 131955757547606) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 7453340372176197894166) (lf 1417261) (lf 1417261)) (lf 119311441764505) (lf 3178809)) (node (node (lf 14161191059) (lf 1130485979237498892) (lf 14161191059) (lf 14161191059)) (lf 34638307581975) (lf 15504007331) (lf 3441021)) (node (node (lf 88520954912905) (lf 1130496975964553252) (lf 88520954912905) (lf 88520954912905)) (lf 6644359235) (lf 7584194605) (lf 9150503880653881835548)) (node (node (lf 2885984291) (lf 7969669054559328321544) (lf 2885984291) (lf 2885984291)) (lf 1071978771065159878) (lf 16712007896) (lf 116560312827956))) (node (node (node (lf 13221568645) (lf 8855392030659290234956) (lf 13221568645) (lf 13221568645)) (node (lf 1062944631225090188) (lf 7010528451209908797478) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1558297154224275530) (lf 3195211)) (node (node (lf 99516339658901) (lf 1130491477332590612) (lf 99516339658901) (lf 99516339658901)) (lf 8120705077) (lf 56631493189671) (lf 8043591147639215128600)) (node (node (lf 10404368998033204142098) (lf 1130531060959739942) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1630279) (lf 62129856913457) (lf 9150395803058917769260)) (node (node (lf 11611185315) (lf 6493920523659648335884) (lf 11611185315) (lf 11611185315)) (lf 14295916739) (lf 3482023) (lf 131953610063926))) (node (node (node (lf 42334217805837) (lf 8855473103149164445786) (lf 42334217805837) (lf 42334217805837)) (lf 11216124835161333678124) (lf 53332690034719) (lf 3277151)) (node (node (lf 10256632915856673923090) (lf 1130507970141470742) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 499757) (lf 9076843046387410583718) (lf 8855355973274968883224)) (node (node (lf 121506840682645) (lf 1130531061630828592) (lf 121506840682645) (lf 121506840682645)) (lf 14698520779) (lf 679987) (lf 126455380754476)) (node (node (lf 1324114369164140578) (lf 6051225687487578062860) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 990910679573102740) (lf 3293455) (lf 131953610063926))) (node (node (node (lf 1140957193) (lf 1130488177992351752) (lf 1140957193) (lf 1140957193)) (lf 12282388643) (lf 1585320401054597152) (lf 3457393)) (node (node (lf 18143619768329) (lf 1130514567479771162) (lf 18143619768329) (lf 18143619768329)) (lf 35738356260913) (lf 2040041) (lf 98966515908636)) (node (node (lf 6375858207) (lf 1130531063375659082) (lf 6375858207) (lf 6375858207)) (lf 8707854109071898132676) (lf 8121147495) (lf 131952938975276)) (node (node (lf 15637717129) (lf 7969687075554907602964) (lf 15637717129) (lf 15637717129)) (lf 9076770979996205891734) (lf 3195173) (lf 131954281152576)))) (node (node (node (node (lf 1089541) (lf 126458467762266) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 7674755344256643710998) (lf 24741897609229) (lf 24741897609229)) (lf 136904298930389) (lf 3359035)) (node (node (lf 12013756563) (lf 1130494775330652172) (lf 12013756563) (lf 12013756563)) (lf 135801968320663) (lf 129757943185572) (lf 3383707)) (node (node (lf 720660063086346376) (lf 1130514568150859812) (lf 720660063086346376) (lf 720660063086346376)) (lf 15235326147) (lf 16175177901) (lf 8855473069064303984668)) (node (node (lf 11208532131) (lf 8191210127429340741640) (lf 11208532131) (lf 11208532131)) (lf 1513271052884082704) (lf 2056413) (lf 126455917625396))) (node (node (node (lf 11074183301) (lf 119860458373196) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 8560262118987189125158) (lf 4228259887) (lf 4228259887)) (lf 9224371956382669815962) (lf 3490125)) (node (node (lf 117110136316053) (lf 1130500273425743892) (lf 117110136316053) (lf 117110136316053)) (lf 1405189058732654616) (lf 65427854647335) (lf 8043600154838469885976)) (node (node (lf 14631002258) (lf 1130512369530224682) (lf 14631002258) (lf 14631002258)) (lf 1468229559387742274) (lf 13577312605488510992464) (lf 7822239236948668891180)) (node (node (lf 12148056227) (lf 7453151215494289850380) (lf 12148056227) (lf 12148056227)) (lf 14430134419) (lf 3227913) (lf 8043699250522946633782))) (node (node (node (lf 9887797121271134814221) (lf 131956831289446) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 11216124835161333661712) (lf 1576312102422495262) (lf 3457383)) (node (node (lf 10256777044239291965458) (lf 1130522263792844822) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 4362575901) (lf 66528037642343) (lf 8486484142194890063896)) (node (node (lf 990879889489084556) (lf 1130517868430622782) (lf 990879889489084556) (lf 990879889489084556)) (lf 44535388921925) (lf 2023635) (lf 8043699245025388494892)) (node (node (lf 15503515811) (lf 6272631652368769122316) (lf 15503515811) (lf 15503515811)) (lf 48934106488855) (lf 3277079) (lf 123158187999296))) (node (node (node (lf 2214731785) (lf 1130496974085505032) (lf 2214731785) (lf 2214731785)) (lf 3557072917) (lf 123709890961569) (lf 3473779)) (node (node (lf 5972893719) (lf 1130534358689366042) (lf 5972893719) (lf 5972893719)) (lf 4362575905) (lf 7315480619) (lf 7896026204447548293148)) (node (node (lf 87046201075363972919820304) (lf 1130534362313244752) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 8707854107422429315212) (lf 7986798647) (lf 105565196386356)) (node (node (lf 127554490237064) (lf 7969786154746709934100) (lf 127554490237064) (lf 127554490237064)) (lf 53332287348821) (lf 3227943) (lf 126457528238156))))) (node (node (node (node (node (lf 286739) (lf 123159530176596) (lf 286739) (lf 286739)) (node (lf 368683) (lf 7969903248337021779988) (lf 368683) (lf 368683)) (lf 66526426882073) (lf 3178801)) (node (node (lf 5436219409) (lf 1130517864806744072) (lf 5436219409) (lf 5436219409)) (lf 99517749035156) (lf 1013431976714698912) (lf 3473785)) (node (node (lf 5972893705) (lf 1130507970812559392) (lf 5972893705) (lf 5972893705)) (lf 12953567392) (lf 1630363545496207402) (lf 117658213859356)) (node (node (lf 123708011454617) (lf 5682227753418909384712) (lf 123708011454617) (lf 123708011454617)) (lf 1958097) (lf 16577781943) (lf 116560312827956))) (node (node (node (lf 1409392645) (lf 136354475212896) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 8560262115688654241824) (lf 97318390292645) (lf 97318390292645)) (lf 1008925627905638552) (lf 3195205)) (node (node (lf 46732801155093) (lf 1130514566540247052) (lf 46732801155093) (lf 46732801155093)) (lf 4362526773) (lf 57731273482311) (lf 6641602569237720039448)) (node (node (lf 1269787) (lf 1130500274633703462) (lf 1269787) (lf 1269787)) (lf 117111747289283) (lf 7584211047) (lf 98967589650476)) (node (node (lf 12013887651) (lf 8781623031379431981064) (lf 12013887651) (lf 12013887651)) (lf 132506252353741) (lf 3219847) (lf 7822284278442500816950))) (node (node (node (lf 1188963496839159812) (lf 126458065109076) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 4228243495) (lf 8781623064364780814404) (lf 4228243495) (lf 4228243495)) (lf 15101305037) (lf 3391829)) (node (node (lf 6641530511650192507012) (lf 1130534358286712852) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228276251) (lf 127008828350631) (lf 116558433779736)) (node (node (lf 18143888187405) (lf 1130534359763107882) (lf 18143888187405) (lf 18143888187405)) (lf 126458200121538) (lf 132507057856689) (lf 8043645201829859950636)) (node (node (lf 1351813) (lf 8781316788803793485836) (lf 1351813) (lf 1351813)) (lf 12544308436063486623764) (lf 3195149) (lf 8043744286519220420662))) (node (node (node (lf 112161729912964) (lf 138000521404464) (lf 112161729912964) (lf 112161729912964)) (lf 131954281685164) (lf 123160269373654) (lf 3441003)) (node (node (lf 963870386017198226) (lf 1130493676758532122) (lf 963870386017198226) (lf 963870386017198226)) (lf 4362592311) (lf 16175145191) (lf 6715389547731715719196)) (node (node (lf 4228128799) (lf 1130514570432561222) (lf 4228128799) (lf 4228128799)) (lf 12249124497688531386380) (lf 1859795) (lf 8855392013067104190508)) (node (node (lf 11208532105) (lf 8560054939110678544396) (lf 11208532105) (lf 11208532105)) (lf 122610110881943) (lf 3178785) (lf 116561118134336)))) (node (node (node (node (lf 1204357) (lf 1736788) (lf 1204357) (lf 1204357)) (node (lf 1409195) (lf 6272640665065582018582) (lf 1409195) (lf 1409195)) (lf 66526963769369) (lf 3326257)) (node (node (lf 10134659219) (lf 1130534357481406472) (lf 10134659219) (lf 10134659219)) (lf 4228309015) (lf 1859779) (lf 3375485)) (node (node (lf 88520954929289) (lf 1130525562998865952) (lf 88520954929289) (lf 88520954929289)) (lf 4765294659) (lf 893005) (lf 1277980)) (node (node (lf 123158188531864) (lf 7674476113383164837896) (lf 123158188531864) (lf 123158188531864)) (lf 1827015) (lf 13872496543863466164312) (lf 1474612))) (node (node (node (lf 9463472261) (lf 136355548954736) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 8560081973902582349860) (lf 130304007577741) (lf 130304007577741)) (lf 52232909905947) (lf 3260743)) (node (node (lf 99516339626131) (lf 1130534357749841932) (lf 99516339626131) (lf 99516339626131)) (lf 8120705079) (lf 57731273252903) (lf 8043555118842196099096)) (node (node (lf 6107144219) (lf 1130517866820010022) (lf 6107144219) (lf 6107144219)) (lf 13758931077) (lf 1974385) (lf 8264952087519248678956)) (node (node (lf 10773132750418740527108) (lf 6051198665889813790732) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 6107619411) (lf 3293443) (lf 117659958689846))) (node (node (node (lf 10268778629) (lf 123159664394326) (lf 10268778629) (lf 10268778629)) (lf 62126769446957) (lf 14832738461) (lf 3359067)) (node (node (lf 7822230220957683957892) (lf 1130494776001740822) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1414164371881738266) (lf 9076870068535266394310) (lf 131951596797976)) (node (node (lf 88521223397517) (lf 1130517867491098672) (lf 88521223397517) (lf 88521223397517)) (lf 6107521091) (lf 1085498367650955440) (lf 116559775957036)) (node (node (lf 1368103) (lf 7453160222693544607756) (lf 1368103) (lf 1368103)) (lf 990910679573217476) (lf 3211535) (lf 119858981978166))) (node (node (node (lf 385041) (lf 1130480481410842632) (lf 385041) (lf 385041)) (lf 12282405043) (lf 53332689952801) (lf 3309935)) (node (node (lf 18143619768341) (lf 1130507970409906202) (lf 18143619768341) (lf 18143619768341)) (lf 1564854) (lf 16712016103) (lf 7822194192156302082076)) (node (node (lf 6375596059) (lf 1130534361642156102) (lf 6375596059) (lf 6375596059)) (lf 112713566560397) (lf 991349) (lf 9150566939844758159404)) (node (node (lf 15637733513) (lf 8191210129628363997196) (lf 15637733513) (lf 15637733513)) (lf 9076798002144061571270) (lf 3293473) (lf 8265123235300205346880)))) (node (node (node (node (lf 1597587) (lf 136353804124246) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 8781505945485701529622) (lf 26941055131685) (lf 26941055131685)) (lf 136904298930391) (lf 3211577)) (node (node (lf 10403111059) (lf 1130488178260787212) (lf 10403111059) (lf 10403111059)) (lf 65425170161703) (lf 15906709701) (lf 3473789)) (node (node (lf 119307817394325) (lf 1130500274499485732) (lf 119307817394325) (lf 119307817394325)) (lf 13356277955) (lf 7315497005) (lf 8855392004271011168284)) (node (node (lf 3422855203) (lf 5903651732698609958920) (lf 3422855203) (lf 3422855203)) (lf 1712209) (lf 2056411) (lf 8486466143189543338036))) (node (node (node (lf 10000375941) (lf 8043744298613848326220) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693858444) (lf 7969759143044550311974) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 9224371956933029675210) (lf 3293515)) (node (node (lf 117108525703317) (lf 1130493676355878932) (lf 117108525703317) (lf 117108525703317)) (lf 8120606745) (lf 65428391780423) (lf 8855247886883911794712)) (node (node (lf 10470252690) (lf 1130534359494672422) (lf 10470252690) (lf 10470252690)) (lf 179226167271490) (lf 62129856716849) (lf 98967589650476)) (node (node (lf 12148056227) (lf 7010429357724455305228) (lf 12148056227) (lf 12148056227)) (lf 14295916691) (lf 3514795) (lf 136351656640566))) (node (node (node (lf 9887652997286160605188) (lf 126458467762266) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 11216124826914795126800) (lf 53332690001951) (lf 3318163)) (node (node (lf 10256777031044749778962) (lf 1130512368188047382) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 499741) (lf 9076870068535266164902) (lf 112160387203096)) (node (node (lf 121506840682637) (lf 1130534360165761072) (lf 121506840682637) (lf 121506840682637)) (lf 14698504387) (lf 13651122103079349665842) (lf 131952938975276)) (node (node (lf 1324114369164197927) (lf 6051252709085342334988) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 1761367) (lf 3326223) (lf 136351656640566))) (node (node (node (lf 2214731789) (lf 1130491476527284232) (lf 2214731789) (lf 2214731789)) (lf 12282388627) (lf 123710025212065) (lf 3482023)) (node (node (lf 2214797335) (lf 1130517866014703642) (lf 2214797335) (lf 2214797335)) (lf 4362592305) (lf 16712081641) (lf 8855247889082935050268)) (node (node (lf 1318945) (lf 1130534361910591562) (lf 1318945) (lf 1318945)) (lf 8117504253868195217548) (lf 8121147479) (lf 100067638165556)) (node (node (lf 15637815433) (lf 7969732111551181389844) (lf 15637815433) (lf 15637815433)) (lf 9076798002144061472918) (lf 3227941) (lf 136352327729216)))) (node (node (node (node (lf 872488965) (lf 131956025983066) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 7969930271034297679894) (lf 26941055082509) (lf 26941055082509)) (lf 123709622493337) (lf 3391803)) (node (node (lf 7748434236364146507923) (lf 1130496974353940492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1107989974220161190) (lf 127558517031076) (lf 6346382606463792283672)) (node (node (lf 972865490711134356) (lf 1130517866685792292) (lf 972865490711134356) (lf 972865490711134356)) (lf 13624729795) (lf 1941709) (lf 126454307012636)) (node (node (lf 11476967587) (lf 7453367386077380771848) (lf 11476967587) (lf 11476967587)) (lf 12396716473473078755344) (lf 1941725) (lf 131953475846196))) (node (node (node (lf 13221666949) (lf 126457528238156) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 7969786166841337839658) (lf 7449485359) (lf 7449485359)) (lf 15101305051) (lf 3178833)) (node (node (lf 99516339626117) (lf 1130507970007253012) (lf 99516339626117) (lf 99516339626117)) (lf 4228358187) (lf 108203214782563847118798886) (lf 9150404799263056248856)) (node (node (lf 1286173) (lf 1130514568553513002) (lf 1286173) (lf 1286173)) (lf 14430036163) (lf 13577312605488510992432) (lf 7896026213243641315372)) (node (node (lf 12148121765) (lf 7674512144379207122956) (lf 12148121765) (lf 12148121765)) (lf 14698569923) (lf 3260681) (lf 8486421108292781178934))) (node (node (node (lf 112711552835717) (lf 136354877866086) (lf 112711552835717) (lf 112711552835717)) (lf 12953460909) (lf 123710025195735) (lf 3178857)) (node (node (lf 118209782161559) (lf 1130525562327777302) (lf 118209782161559) (lf 118209782161559)) (lf 4094074925) (lf 197919610052710) (lf 126454038577176)) (node (node (lf 990878240020267148) (lf 1130525565012131902) (lf 990878240020267148) (lf 990878240020267148)) (lf 59928820162635) (lf 2023603) (lf 8265060173910305767468)) (node (node (lf 15503646887) (lf 7969732107153134878732) (lf 15503646887) (lf 15503646887)) (lf 52232641470535) (lf 3293463) (lf 126456722931776))) (node (node (node (lf 3288473609) (lf 1130500272620437512) (lf 3288473609) (lf 3288473609)) (lf 93091568025196665124454420) (lf 123709890896033) (lf 3252619)) (node (node (lf 18143619751945) (lf 1130493677161185312) (lf 18143619751945) (lf 18143619751945)) (lf 4362477601) (lf 7449894955) (lf 100066027552796)) (node (node (lf 87046201075363972919787536) (lf 1130531064717836382) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 8707854109071898083468) (lf 16712130791) (lf 8043645206227906461748)) (node (node (lf 127555161342088) (lf 7453367392674450538516) (lf 127555161342088) (lf 127555161342088)) (lf 66526426882133) (lf 3260711) (lf 131955086458956))))))
set_option maxRecDepth 524288 in
private def p21589 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x166c44a816b02e6225c4568ac7029a0e140c088930a9a22a407985370dc12b4e54886d5048a027c54b82eb05de0bc4145829b15ee2b4c44a8b03042e226c0f38b1110dd2c0e1228b0311520e0428088a695a70bc45694af79142234c1228b1710fe079c57b891715162b1c0a6808915e622f258bc01f00ea03e45754af783ce2bdc535c03114d52b4e10c807915a52bee1c4896a8dab027c56f820f152224e444f86d500f208fc17582ef05e20a2c14d88d115a62c4410f887d03ce245236ac09f15be083c44f8939152216742cd82eb05de0a6c54b88d115f605cc563814d1286060445d838501e615344a0838b0a6e0dec49f83610da92c56044808d151623aa589c08d15b92c4603f80f900e62c3e2e685d10b4616ac2dc85db161b011400080d49607021c581425984b201ca585c07900522c2602b82530b8e1a343044b078cfe176a582c08305fe2a8a328c5db06a719fc2e8409f86a62aa454882eb05de0bc4185829b029e027c10a8650960701cc29b82598baa0964306c5b10c1919463288afb12aa0e2c580816b0a022362580c50111e925564aa88f902e623224aac16b02de237a328c28b0ca223b449c88d3011a25541c48aff8a0225324aac94b03ce07a443f895501f212a406a85d90bba168c2d685b90c5e2bf60258af9800a0ce2328cad30ca20e0c0f38abc8ca301fc2cd859703ce07a40ef887511062af42a5888d0702194429a84a910a92b4e11f8aa2957b021c03f8886813f067401c859b0aca158c2b0806715ea027c00d81e90652126a1a9caa91522166c2b2823115a60bac17782f105160a6c141830b029e2bd455e83530e6e09f42b28563013e22f445888b3047e05ac0468aa3010e01fc57985630ac221c4462802f07020e0c033801b06e20c821a9caf906a52af655e8af915f6085c476816b11a52bee475816b11a12be6466816b11cd2af62cd823106162bd42b2828305e22bdc55e835295ef23b448b88d3117a02345794af582a62a6a579c27d01e60aec06a8af10c292af610b88eb11a202345798063003a00dc01788bb157a21f2579c153030222ec13e80f30d710d4e2cd82310aca158c48b88cd11ce24540468af300ce018c0a9809f00360d4c280891c95e7007401b802f116e21e455ec0f315792bc634585d895d701140398aa5954a16e2570c3e301b92b4e0ed82ee9523166c5698ae115862a441188aa98342084a548cad315d62b0c56a891115522b84491828b0536238c07b8a9101aa17642d185b903d6223c0118aef80fa0112561cae1124624dc0c98ad3042a2b0c03680711552244456a895705de0bac573c28b05e22b9a561cad315862ba44ab4aeb84be0ba2574c25f05d52b0e5708923126e064c56982150b3615942b18559049a08ec11882130022005454588fd15c6020c043807f122225f4447838514ba0bbc151838315860fbc0724ae3847601cc55185d105e216ac17485fd0516074255ccab90bf12b0e076810f11c62a44148816b15852b8657580ed15c22b8c488814f11fa0bbc1458ad3045a255c115894704722ba42d185d90bf22aac49b829b11c62a44576c16b01a92ba65708ad3045a255c574888f00fe08ac4a38239042a181c12982f105d52bae1758ae115c624440a788fd05de0a2c569822d12ae2ba4447807f0456251c11c821505e22bac2d185f915462aac0b589370536238a0a7c14f158d2bae03f85b90c0e094c178818902a6231c080c02102020112574c2ef15c200e4571891103ce15942ac8ab505452b9e1298a6d03a12b9634585f895c705dc5708ad3045a2a5a570c2eb15a6097c56fc59b046608dc0cf821295bb03542ed8ad98b5625962e8807286db0d6c1c4836f06da25bc4b2897d061e2b641c5898095b71a2c3144ad982de01cc2e685d10b4616ac31f862d0736114c19b4ad78d1a173a56ac30105d52b4e3ac820f040e251a568c28b05dd2b3e17582f1159b05ec565c07315932a942f34ac78b2e04e2562c08f01c52b0e06a8ac183a22afe2ee866d0bfd2af603f8abb81aa01142ec8ab98d1616e255bc02f156b043c0284a91811202345484ab38b621802558c60100e616c42ea4aaf8b2e2a9a554c59702c605945544aad80e22aae0cc81d09553238c47e8aa7812e04f2552c68b0b992a8e1298aa18c0e2a7e2d185cd00e52a760f9830a953700dc0314a9992de0e244bb46758a7e16d62da8674952f0c2c1754a95806a0142549c38312dd2a4654588fc951f0e5c1ba4a8d838a0a0a545c59702792a262b2855905452a1e2cd8a8584ca2a0e2a58689870e15420d2c44b079d068e0d181a50ad916de2db86889503037c1514149825e0522308c6930c2129fe137828494fb160420d859294f70ec420a8a79889a02dc1e845e38bc61926342864889d713ac2bfc57f0b2129de0c2848894eb15843274a73801e005c1994a71833e0832537c445031529b62fc868b0c0d29ae08a805094d318bc533c66d0bb92996087818894c70e4c2a44a618ab6159c1f94a5f821e062a52ec11b00a119461c28a5a87ef1a2c32843f187ee15741f84a5b910a10c44454a59838a128a52bc3bb077a15ac52ac28314a707340de801a8c9f113c2d04435869a143c21a85990c9e294634e868e949f166430286770d2d29361da83b70035292e13682e705a20b323d7c7af08061ec22c7c56f0b1d) (ReplayFast.packedGroup 6 0x8ec49241af955e15842ac82530c1619fc2fb85fd0b7a043c4458aab11d2150c26a81f5122606540288a6b003a22e413e81ae8a87150c12c488b924a24f40eb81d1095e064c4a281f5122916f6129860b0cfe17f42de888b1556074443e8b1580060122445c8e907262a8c0b789328a8705bc1c9893284ab093411582eb05e20bbc14581df053614b42978a870a860e441c981e903de2af412a825d0c1619fc2d485db162a08e44454b15928624f458a8ae182e62b82445c39307220e3412c895502e62a2c4b5888b124225cc0448195004622ce189800c84ab2af4468823904aa182c46688730cfe008c2de8048828f02445454145828a051c4498141112d051e0a381431165051645a88e5028a226245bc8b701de233212cc52d0a5e09625aac90b02ca2362596cb2d1192058c4654b439206058c0b288eb155e234255bcb43156e227a5a9c93f071224f25a8c20f042608540c88ae2969f2aac0eb84bb12792d36039835315552d2e33f85fc9693234445d887d168f03c406a4b4580fe01e44374b43843e086448a4b418cfe16f259fc50112592cf6039865101b91a7604380728c3b1a7430e496d895612ec4b64b3b8902063a599c08300fe21da596c16502d62392115c22b013e16b255bc2171135297e01080448b5b15942ac825185460bba115c09f045609422d1c92d0976259a128c251155e2a442d6823f013e166c2d18a5f152e2adc4968b2d0a4e2ccc59b4b398d1a171a59bc59710b2081c0988b359542095a596c08716592cce1c0854c965b0e044974ab79522027c557825114be2a5c2d185ad047e12ac55b8389071e2cb44ba8973042e05bc48e81f5110a01fc03985d10b5716ac2fe8ad115552ade54884bb0332259c1038ab696630e044b44ab7952212ec29383810b5a166c2cb854d12d22164043813115c52a5e47488f509760e244794a5f8b4629462808a908d2b2c7452f467b8aae1664528867a8b4f1a542cc45a3955e094454885ad047e027c49288eb097624f41c4838f156e24fc4a1816f086201cc2e685cf0ba2168c2d385ab0c0e178431a85fd152e2cc40e8828b05d20bc4293825a9663085425d893d071224fc003800b032604d41a88915027e015444f8b258072018a54bc23f00e617342d186070a4e095a128caaf152216b411f809f04a22c94115892511d62adc1c7894302de2a5c0398aa30ba20bc42d582e90bfa2cbe14581d6956f020c03f8079120621f455b889e952f0e3c4a1816f155e085454b807300fe01e443e889f0ed72c743b54a978ba216ac2fe8ad103ad08ae107822b15be00bc028810f152d2c961288a910b5a027c5924b2d871e0e2455788f5125a25cc0b7819915c6020c03f80791216221455b88a6965700bc0284b29956218221a9c3530bf92c9e0c2830a964b14041c78389155e08fc47a892d12e618240b785fd0b561744039808716370e0c4b8425184a2081c58d4b2389e6152a58dc59b04a2080c38e809f0ab2158426c877084a3027c54885ad047e09441158925127a21f403f8b1b0c52227a590c5cd0d16171258dc25116352c7e1b888558076019a38ec1c1046108ae107822b15bd0946128821305d60044028810f0615094604f85590ac213645578a910b5a08fc2cd892511d62c74128871d0a9607d411889150326074c2fc85a30c0e1dac44f8079043e095a3b5c02f00c5094611f859b0b2e14d44a281f5046224540c981d30bfa16ac2e8871f025204bc03982510ed51c762cb8855025e1c7258ec59d15f20144087810b02b52be62ce802f0062057a314c01f0b6201240e985b90016168c31483388b6718cc03985b30bad16c62fc86010b4616c42dc863115f12c6e04f822b0ab2158426c8aaf152216b411f892510fa01fc58d8aaf11d60bbc145838503ae250c2fe816f15b12c6e2cd854d163108ae107822b03f12c6655e823f0b2e23ac49e894110fa14dc42a8131162f01cc2e685d10b4616ac2dc862d15f32be40244b038cfe18b257bc22b041d2ad630086570c611b8611f85970dc214dc42a820704ae181c2d185cd0bf201cc304813111d11b8649789690c1218042d8863106720c4c1c589708dab064410946098332074a2d6c09f15221b5430485ad15ee24e4581802f0dc2253c0428ab512092c0e57b893910fe0204370894e8b5b182403686d51522027c493824911a62bdc49c8199160621fc03e8905029e0a4447681d1011a17fc2d685dd161703e406a4b03813e249c54886d515ee24e40cc88d30c1201b4124802f16060a440a781d111da17fc04685ad0bba03540768050960715942ac82a306160ba257fc31307c60cf2304c09f124e2a4436a8af71272066412485650ab20bbc14582a303a22abc2fe88ed0b561744304807295ef15942ac820f04560bac177821300220a8c1858ab503f12b4e00a8212923f053c48246d585de027c54886d5123e253a544c94d0712252a48fcadf041e24e4370c38115fd1b564938adf041e24e40cc8249051607442fe85ab0ba2228403d807315122abc476860982de1b8204fca91013e2b7c36a8ad305d60bbc14d860911a605cc370c95307162bfa304c30b05e201b412286e10432094c30485a70b8e247c1c28955158e05341c0813f00ae009c28088c2923f166c2a687750a6e14d446d897b02d607a447b891f158e04fc58546e18616)) (q (ReplayFast.packedGroup 6 0x5f64ac817d15aa11bc484472192520bac56a82f112021426081817a862b175432b866f0ba219fc2fe862d048a066425d831503b22b4443444b1848a24bc4ae819909760bbc14581d882fb25641758ad505e205f4484436f85920a5e459829706de2aa449d82ef05d6027c145829b05e22b544688903011a04bc458436f8a1222cc14b866917a20db4107836f172e08fc12482eb04be249a1b7c597042600641ac835b0702083c10a85590712158426c816f00e6173434585c517b62ea41b78229096119a654889628a130a5c5e88389116605bc4a38925127609241b68ad90bfa0924177828b169d12de1c0894e896316742cd837f0a9a01840978720852f2f44459836d052e2aa45a98381085e10c4554894102de2e0c03985d50cae19bc2e8867f0c5a1734345863f128e219416382c1062a12c425b84a90aae251433e86770cd207b449c8537073a143c2844315862a14a21b6c07f00ea02045df8381129e08a4454429791660b945cb859717a20e240b780730b9a1a2c2e2829706da083c109801906b20e040978bd497b7007c02d4bd586b6085403985cd0d1617142ac856109b2166c02e8ba9045201842a687218e42149c38f4ba9913a229425d8b1686db22cc0b782e5172e01cc2ea86570cde174433f862d085e2d4c4328925097614a416382c1062b143419c833b062a2ea214bc597128e083c10982150032067c1ac892306b60db4011805b115d066e03985d50cae19bc2e8867f0bfa2e3c0eb852903360a5c298867a95c701f403f8ae312152f46459843112ee2f4449f824502de2f54039807d00fe242c4a68ad517b30b244ad4bd783da133a5eac8b3086225dc5e8893f048a05bc2e8867f0bb617f4164895b05de0a2c555892d17aa027a5e8c43117a201fc03a894d0452229a5eac29b15aa2eec5d0890a97a70a344964bd1916610c44bb816f1552084c49680150322067c124891d00e6008c2e685d10d1619fc2dc85fd008a0744076828b01c60bbc5dd829512b52f3e03f8b1694db096c5368aaa97970c4c19c4bb180fe01d44504b8d8c7e0e72571cad5129922ce098812f02662b8c5d888df1166257c17782eb05160bc4458890f171a2b5455489531796250a5d8c38d17612f3610b81ae97632ec42188ae3026604bc0988bbb12b60bbc175828b05e222c448585ad15aa2aa44a6893f179708e45884ae3826604c457188b312be0bbc14d8933070e0bbc14582eb12f202045e3cbcb178e250a5e5c20f16a2097c4a948b38592250c554838d042624cc4b98191033e091c490802311662f261c389789167020403985cf0d1a0e442d288b312d52b8e1c3813108622ec4571838d12b625c404082ef05160a6c4968bc784822d32571c387071a24fc4ad89711552083c1758081042624b410a819115c6097c4a64bb1859204c41c38431071a24fc4b88aa90102084c496819f048e2474039802317612f164c083e311c52f0e2b18559066a0fe42cb88d1128621361f1884c97830e044bc4b9f92be25742188b9e977f250c4a08431070224fa5dec5d700e52eee46f843111b12ee64c08431153116a633f85a8976b2e0c5da4bb792b2257c1c4843112b52d4e5a9843112852ed649d824512c52ece0398bb18b9a1a2c2dc80488283240c0a088ba975f03c40234bad86b60e6a5d5c0f101ad2ea61f0867a974f150c47e4ba5858e0b0433d4b8384862e0a5d1c3e3167922c607a88b0974303d45b74b9f8702256a5cecb85047a24ea5cdc0730b9a1a2c30382ff04b52e6659488ea972f2e5c124824b12512e5e49b824712c52bee57d8972972b0f841ef867a9727165c49f843110ad2e4625d8608971f2ac40e94b8d8b5a257a2e5c0570b9618025bfc2e716fd1fc62cb87f097170f5c23484669713008c0224b87928e089c4914b85848608e44a44b838496251a586c2fb04b52aee147895a8bbf11bc1d040078bbe195c30081d1000e000c55d45df8b82177c5864b8186a6075a5bfc5970f9d2b260398ac902fd2df64a4829511a52b5e006807315ae16925bccb7911f9089e0cf822696f70f9c0724b798592251a319c6230c6508a6114820e96ef2c840394227844e08425bac5610ab22d625b9c07500ae011c5b8cb410b912dbe04680d496db166c583c2130469187e349861e916301f40b2817b01aa04e658385ea81ff165c09c859d151602440b08053155e17dc45880ff11952dae1eb846711f12da62b28559053d172e32b85ca964b08b45924b6795aa23b22d7c6570b5d2d962cc86810d261a42552caa5008d1a16007802f02c204ea2dbc5b70c951a0e342868296c717540394b6191de2abc46a4b5f9192051c45846478d26191a5aec0b505092d6e109893a8dab2aac0e886d511d52d66268839109a92d5e01880509603084455ec01515152a1e0c8821094b707b424e4915851a23a245cc21d043224640f889488d1f165c347488b8b2e007c01088a3117e1a3e0488151027518de55785650ab2093411582ef05d60a8c0ef830b0a5a053c54381e9156d17de07a80f1116a053c44945bd8d1e16622a1cb0111d5095652d8874835f0bbc1078255049a08ac2b2855905160a8c17582f106160e445578543035e01e404385bd071a0e1c1c98abd125e22a447b897912e225a4555802f00ce0c4c218860106b6195c31b83508b7b0e1c4a045438472) (q (ReplayFast.packedGroup 6 0x5bc0b1890e90d309045554865894a12bc296854512f51c8634686348dc300ec03245d9924a08a444e45318976215a233c8a3045224ea1b6c11101c904b6096859710410bd62b28559053e03a20bec17d095e24cc1f188ce82fb25fc1f188e0828315942ac8141053e03aa0a0c16d002a02240478213026a0b240a0412d82fa0bd4096807d00fe020414b853115aa0e14486435380e6194406b4297870a2572099c29b05dd04b617a817d071e0e4c099895904560bd40be838f02662564177828b072619a456a890902c6040c0968aa9053624f41b688d6825b05f41c7813305ea256456a890902c60bbc14583930cd20e2c4958249025a01cc1a98b4e82670bd40be8393070a04cc4ae822b05ea05f41c2813312ba0bbc14583930cd22b54486816302060a5c554829b1282236c1b6c24516250a5e099817d070a0bd44ae8ad5121a058c1c98669071624bc12484bb025a2e3c0cc894082670bd40be83930cd20e2c14b813306da027c280895a86db05f41c983850b3604cc2a682f50cd20a5c1c5838f024e15842ac84d90a0225342d186e082670db40be838b05ea04bc099846712b60bbc1758ad505160a6c178890b11622362233c2f502fa0e4c3348297048a04c403985d10cfe18b42e6868b0c7e165c1898bcb066e0f5c23384690a4e0e821b6c2f502fa0e4c3348297048a0e2c098812f00e617342e8868b0cfe179c31685fd0e42066425d8bcb03b22b444ad429782fa0e4c17a836d052e2aa404f893a852f05f41c983850b360db42a682f50cd20e3c09385610ab213642ec8131052e08fc12489268bb3010c49c892509762c621b6c17d07160bd44328aa9127e24ec18982ef05d62b54145829b05e2240c5a188d101f2023445880d5027e050c0a085d90bba227c01b868b0cda019431f862f06b60db2432c2f502fa0e4c3348131025e21a42f98865045224ec4928ad50492240c0818ace90cb0bd40be83930cd20e2c44f8865113921a617a817d072619a41c5893f125a2196124812c8be7007c189836100b217242e3867f0d1a18b4320836c8a630e144a74509915208a44a044b9928e08a445742f585ea020403a807f02fa0e144a788a904520b244a0425382da094a25bc38f072625ba259c00500910bd616482f489630e141c9897c86db165c19b8b8b07350bd60be838b05e90c565b8805a85eb0bd4125816d02fa01cc2e685d10d1619fc31f862d062a2aa449f834b1552165c189838506da250449c853707422e2c19b436d95522f2c25481ed12890c5617a817d062a0db40be816d049601cc1078213042a06440cf838f0b9a1a2c2f9891b004606c21b6c24b02da0a5e03982970b9a1a2c2dc8213033e244c0118048852f12ec1098191171d04b6039817d044e08a41078213042a0644096838f12ce173c34685a50b9a1a2c2e2891b114a008c14b412d80e6173c34685a50b9a1a2c2e2836d00460b1c496889d062604b21b6c5cf0d1a16942e6868b0b8a247444d8313003e04b60968056862b092c0b680730ba219fc316893f124a0c541a5c38f12790c5625d8bca85eb05f41c9894715520b945cb816d00e6173434585b90092007c01188af15ee248a149c23d048e249a129c08d03370a5459e417d916605f40cd838912d6094c14982c912be0bd40b1890f15aa08aa17ac981048a01cc2e8867f0bb60bd4499809f05de2b54145829b121e2e8446f42f5848a0664163c4bb171d0a4e0408bc084a722cc0be898103360e244b58943155224cc12484bb058e094c4af816d05250b1e1b6819a85270e2458b896a833705f40cd807d00fe01d44878953115a2b544af82290525066e459817d130225cc093819b12be094c4a18245058e24cc04f82ef15aa0a2c14d890f020625545898bba858f22cc0be898104a6250c122822b15aa0bbc487828b02c62d32129caa9041e24cc10982ef05d60854124819105160bc40e886010bf2195c34585d50c0e01cc129816312a62b54487419b82fa066c55482938592250a0cdc8b302fa26040cd85011285066e0be8933116626040b6824b00e610cc436831512a60884298816d04960b1c160819b097212cc33d4221849601cc2e8867f0bfa1734345860710da096c59a82f5042a08440c8819f171e074449084b909660a4c110867a862b173c34685a50b9a1a2c2e2817d0452083c10988ad042a064400f829797b6015c1a5812d825a00320bec8b317a20a5c18a82c902fa01f40408b9f085e027a0bec29711662f4418a82c90cd209140b780730b9a1744345867f0c7e18b40be809f176e0c345cf417d91660a5c5e882c902fa19a2186c597061a0dbe2cb836e82fb0e040b7824500e6173434585e7025e05f44ae82eb085e0bc4284417d80e6173434585e7071205f403985cd0d1618fc2e8867f0c5a165c58b830d8a4e0e841ce845306b60cdc186835886df0ce419d830d08a62eb41ac431597a20dbc18a807d00fe02045cf84b7085f0e0456a890c862b0a5c459836f0cd209145e8838902de01cc2e8867f0bfa0c542178865070212c2432c16f0cd2091403985d10cfe17f45c8859b072e15343348245124e14dc59b442f8456256218ac8b302de0a5c1b78669048a01cc2e8867f0bfa2f441c4838110ca05bc12280730b9a1a2c2f3842f025e0b2c16183150e4121962588968862b173434585e7062a) (ReplayFast.packedGroup 6 0xd8425288f1112e00ec033821505ee09620bec12d0b2e05f40cd88ef16c219a409e888b012222fc07884b7048a14044ad838107162e7c4af817315d512de0cd8ba086df04b45d3419b83360dbc55484b712fe2b64280866f1636259a25bc17d155212dc5578597027a005448d85610ab20cd45eb454391a222c448144b7825a23dc47e83810a850dbe096819b072a2e440be8597172e0dbc4bf84b1155e04f400a80890122084c56c8501096e19be1c48b30896f13fc5cf838312cd12c647b838311e50e560968597070a12c41c588f712e204f42808015042625021b7c55902fa158419a84d9033604b42b1836f070225f447b892f12f212ec55788db07f20f8c428436f825a2e440be8b970b2e15942ac8395155e04f415280150112024410984ff00fa01d41b7884d0a02242c0a788a686df15642b0833509b213ec1b74395825a23f447485430452084c44b819100ea0b1a0cdc17d025a165c2b08559033612dc5c88b2115522e0c4578aaf027a0054048891b072a0e245eb4395894a2aa45c1812d172202041cb839509862cfc03985cd0baa1a2c32b85b90cde2d2428089750a6614a25a4c08111c62d1e5d488c6967f166c1cb8549128e25142998830964304b40cd84b7172205f45cb8b20896f12dc1c7838b178214044b34b218102165c4578aaf027a00540448091042613fc1c4892b11ae230414a80f115b913fe02180730ba219fc2ed8b210a0224b446c84ff11852c8647188c709fe24da021c043124a234414a80730ca22d22457c081025a23cc47e83890a8623d41138229041e239c44b821500e6008c1b08b2100b521960408b8110c72364461824b804203c4575419b8ab205f41258aaf00ba165c09e80150ac20cd45eb891a80bb165c09e8015042602440448aaf0aca1564152805d0716066c314c17111c623642e2c50111a1066e5c18081033613ec03985d10cfe176c59f84bb11c6231c27fc295168d066e19a85590ac213640408b81125a0afc46c405d955e15942ac82a5066a158426c8597027a00541098b830112005c563813f01020e5c0968b91072a0d641ad84ff03362f0c03985cd0d16171431f839d073611bc103805d0c52149c426c911029e22ba314c59710ad13fe19a85590ac213644c0893311be12ec15f419b9706020403985cd0ba21a2c33f863f0c5a0e6c186845311c6066c49b44fb928e12ec492436f924a234415fc2950fa5092e040812d10c623f4125836f155223ac2a184ff09f60e2c5c888f900e617342e885d30d1619fc336863f0c5a1954186845d057e0b145ca436f825a23f412583350102165c2b0855909b223a425d85090a860e2c1b788568a1304b41148629112d0dbe09688fd11d212ec19a824b01020e5c5c8839511f201cc2e685d10d1619fc31f862d06dd05f61c38b9f02fa04b45b088ef0b2e04f404888bf01e2222c1c683930722256c4af895906262f220bec509070e04b42cb85590ac60e4c1c8886502fa23dc4b18aaf109a236a432c12d07262e441c88387173e2f0412180730b9a1a2c2dc8bae82fb04b41c98391071a14242cb85590ac605f447a8973155e2364426c3f9109905f60be8aa9025a0e4c5c88387173e165c4328aaf027a00540448091123612945e58b810c5e090c336894311a222ec2ee8bd187c62eaa48dc5650ab20a840f1486582fa2aa4096839317220e1c5cf88eb04862e2c5c0835b06ba0d8425288f1112e14b401d891a82fb04b41c98b91071a0e1c5cf859702fa24b447a8973048e21920bec12d07262e442cb8bd1155e04f400a821302fa090c5edc247124905f61898387173e2e0403984a50ba214b433f85450c5a05f419b4bd1825a0e4c5c88387173e23a41238b81094a12bc296854511f514261c38b9f0a1204b45b088ef0b2e04f404888bf01e2222c1c683930722256c4af8bd112b114261c38509173f04b403e807501022434454814f11ed1426096839317220e441c6850904860e1c2cb80730b9a1744345867f0b72176c5d78b9f11ee258c557813d11b602240488bd587c62eac4624baf825a165c4798aaf027a235c04888c1175300845d74b9f825a165c5cf88f512e62abc09e88d9011202441f18bab11852e8e096839317220e342cb8b9f11ea25cc4968865955e04f446c8089052a2e8a284c3870a122194554812d11d62abc4688597027a024445d80f100420e341c983911752250c5e08bd1869e2f261f18047066e2eb656d85b8974304b42cb88ef174224ea432c509025a0e341c98391175a2f045d48b91048e2192284c07501021422432c12d00e6174433f862d173e23dc4b18865155e2bfc46d4bc1825a165c4798ba112792eb6096859711d22e844924ba9825a165c47a893f17432b4c09e4b9f869a2e2a5c8c17102ea237c55788f897172e0403984a50b9a14b4345852f17192e062d98bca96d32da418287f196fe1fc259fcb3f126d2d3e108821516692a1e10a8a86969b083c49d4b378a6e216258cc95307c6234a42cc59710b12c4e103825895ef2b641648a9392ba0e0c4ac497f92fe2a4c4be4ad992820e0c49e497f870e0e444b4497b92ba0e144af496387262f2209cc13902fd248e104807281af0f8c06b434b8696250a48ec16d02de257a48dc26100cd244e081804511c3000c0e848b38976226a44ec25f041d226e5c0807290db)))) (q (q (ReplayFast.packedGroup 6 0x2ab429786010a5a195c1c884a50c622f2c4794043804201b40388025025a15942ac8ad500860bbc1518aaf11d223940b488f9071e23cc1c98a9106de12ec2844021804a00840be814701fe0e3404f40ff804a00840be814705de0a6c14582eb05e22aa42cb8ad503362b1c09e80ff027e02241c68543048a2a420cdc021004a05f40a382ef05360a2c554812d11d6232407c8b0f124505f6012807d010205f4217819a828f00840218101804a0e341154043804a04b42b2855915aa0bbc14582a3155e23a44728103009a16e434585f90daa09241c688fc804300942cb804315520bac17782f105160a6c0108b9f15c605f4563813d033604fc0448ad5070e29442a14021804a010c177829b05d62aa40808251158e051c09f82090616053c56f8259004203c631b81ae804322f449c88a1004203c41028b7284b3234c11c88d08413165c128813d01122b1c09f802505de0a2c17582f115aa08242a14251825a082447541018086165c128813d011201cc01282ef051617342e8868b0cfe16e42ed8b0b004a0bbc14d812d02022d7a07fcac7027e00940a38ad501fe2b3c03988b500422a92128c02500860bbc14d828b155204b41b788c901f2094458888ec84a30094177828b05d60bc4096859715aa0e1c47288f700e617342e8868b0cfe179c2ed817f01b611a42378b6a808700942b28559008605f4125caaf04a105f603f807d004a04b45b388e4808700942b2855900860bbc0be8aaf054505f6012812d11ea23a411d8241049223b447588fd15aa089c114820f070e23944738897042a23dc081802317120d8418a40438086017655785ad0049010e021812d11da23a4096802500e62d442e885ab11d5010e012812d0aca156456a82ef05160a8c55788e911ca01cc2e685d10d1619fc2dc85fd12250096096859702fa0094477894916c22abc09e819b002a005c04480910086256c1c4835912b20e341c0838b06b6084c5da866912be05cc27f4043825a00945b088ef0b2e04f404888bf01e205f40cd888b008624a4554893b0cde14043348aeb02e60e4c4af4043825a00945b088ef0b2e04f404888bf01e22b1c09f817d0336222c52f85bb0d1a171c021817302ca257c4838297029e228c1b08058808705f40128949025a2d844778597027a024445f80f10336297c2dc868b0b9a08ec039402582fa04b40128043155219bc1c6805d0b2e0e241a4812d0ab2166c2b1824b15322a24479807f155e04f400b835907020e2c1ad807312d2153457d83f90b9a14dc59b868b10a618fc229839e8497165c1c485590ac60c3412c8ac7027a066c00b808901220d641c0838b06b60fe425b824b09ff01cc2e685d10d1619fc31f85db09fe236c5ea897889ff14dc1ce424b91c6092c46344b7827e234c58c88bd12720084078820716e61da403088a084b304b412c430d825a2abc12cc8ed00fe01cc2e685d10d1619fc31f862d025a23f4476807f0b360e041c588f70a9a23e41868b3680870094096804300bb0e2c5c8404382fa0a4c2cb802507120d240968043151223cc495807f155e04f404884b6808705f4012838d071215942ac856300862abc152805d07020e2c46d892f12f20fe414a819f87c61f2a021c293071a0d2409688fd11da23a454b807f173204b447e8349152e2194474402580860094554836f155e18a4021802515520dbc2cb813d012205f40cd8aaf1706218c021802515520dbc2cb813d012205f40cd8aaf170601cc55485c50b9a1a2c2dc819f0a022ea445d419f8b9a1a2c2dc8b46804b0964021817d025a2e5c0128aaf033e05c45c8838f11ad067e0218b9702fa096427f8025825a23f41b788ed11e623a4012838f1721009603f812d00e617342e8868b0cfe16e42fe802511920a5444d81d10a4e06445a7402580fe2b4c09685f317120114473801d004a067c00d831711e117ce07680e305160e5658a81d084b3010c0be88af15520dbc557819b118218a41b78597027a02445578b831186218c5c180730b9a1a2c2f385b9155e17142cb813d01222b1c09f8385072a09642f985010bee213417d817a91870dbc2cb813d0122022455788c300e6174433f85db0b8a23142808bc51756231a462c8bb17a2250a2e2c5c511c5230e46c88c312e603c41f183529183253449c850112ad22be021817d025a2e5c45788c1172201741ca48c182fa010c5cb88af09ff165c09e809101120054557819b042613fa457c3350ab2158426c812d0b3623f447688e9097622bc5c883850a9a23dc29b885c915f12ec09688ed00fe0a3444d4865842606442d8c5b103a512de46b88c1052a03c4003447988f20fd20cdc07d00fe247c5d8404382fa04b42cb838707260e445cf8b9103362abc09e80150122084c337804311ae092c460404382fa165c0cd813d002a084c3378091155e04b41c98b91070e010c48d84a5096d19be5c28b9d127112de4328bcf129d09665cf88bb17522342021c59702fa066c09e8091155e04b41c98b91070e2e7c14980730b9a1a2c2dc8259008623645d488c284b32e7c46d8ba91189010e189817d052604b41c98b91070e2e7c2cb819b027a00541098aaf0112024402180730ba219fc31685650ab20a944328ba3066e12945bf8b131631066e096839317220e1c5cf839111da23d447b88f3047a2e2c5c0835b06ba) (ReplayFast.packedGroup 6 0x83c10a8229044e080c2b285590b3605b402d8335071e0e0c12c8071054a066c0fb8549008625d4496897712e214cc255885c8087166c2a4859d06f60bd40a3820900860a5442c892f0a6624d2104c2550a4e1f520a3c937052a051a0cdc5610ab2066a0a3c59712fa12e45dc83610f7901c6012821300b60e3c00a82290b3a15942ac829f01c6042c087815f060e051403886fe80b705b40cf8b97004a08a42ce85970aca15842ac859b09b20dbc152820908a20e141bd805b10d624b446c89770b4625c445382950f9a1efc03d82c104a60ebc21a405b8b361674114837b041e085410985590ac213640c8820300b60c540a3859b0b3a0dec14a88db112a235c1b084bb107d0c56114820304aa10bc2ec8315125d09562cb82550f9910be25d8969114a0c561b087c284ab0d343df405b91c625f425c8b8712de023402d42098aca15640b6836f054a067c2b084d9041224b446c89770b460afa104c025044e08a41078215033e05b4104855903ee0dbc2b282a504aa010c18a42558ab2158426c859704aa24dc4958933126a10c425487cc84ab158c2ac83f90b2e09543e687c712da2f144b74255886226044b687d2841300844428209070a09521b7c559004a084c00a820f042a08a411382030b3a15942cd830d070a0dec12c829f01c603ac0858113021e118c0af81450dfe0a342ec8931125e2404238871106c22f4a186c19f004a084c12882558ab2158426c80210b2e21ec447888304aa14c20cfc025042608a4010859d0aca15642cd8563070e0dec1c98391033e23e447988ef11ea21d447488f7112e09441b082a511920fe414a83e30f75067e01283910726166c2ce8229070e0dec10982030042165c2ac8563033e22044ad895d08ce257c4ac825106c210c446a83f907c620da0cfc19f070e00941078215042608a4113839304b20944186892d11b2259c4b888a712e6091c14a808d06970f8c03d8b3c861b0e4c2ac8565054a08a41c382130322083c10a822705ea02341868431062b097c3f8430d92f225ac49088ad00b70c4c014836100f6016c00685a90b910bd62cd859d06f6165c5dd88db112a0d8441e4259804208244424251802a15942ac8563053e038c075811307dd0826010887b110e21e4437824700520d8403d820596ee016a012c025033e2e9c0b6895b013e24ea0cfc19f11de0e4c5c8419f872624720bec28d028d010e2188bbb052a24ca012c025008605f404f895a82fb010c01282c9174d051e14788ce804b010c5d385650ab20094152893b124a234414a8147066a0e3c0be419b83ee13420bec59716a61f3a0a3c5610ab224f426c84fb0fa5010e2b28559004a0a9402188ef072223a446482950ab2158c1c988f307f2067c47c4043804a010c1c885650ab20a942cb856307260fe4164895b125225644af88d507c610c414887c6808715942ac82a5127624fc49288d1052a0e4446885970ab2158c1c9893d07f2250c1f184310f8d00960218025174d05061468936804b010c0128bd90592027e28086688087010c01085610ab20e4404f8875025a07dc0be409f872600945ec809f0592257a096cb1d14c9027e0218025086205043468653013e051c1eb812d08b105f613284d50a59051e08782f4828310c41c88393070e167431a809f021e0b244ae895906260d441ad8361114600bc0338a5d04be120c0c7409f80420b244404043870e01b402188f7013e2392021c387004a01b402182c901ff2574042890681e3008443b8085110d009647580f101fe0092096c4690d2903fe010887d127e251c492893b00da15942b085590b3603fc039812d08a20e3c1c2834b09b2250427d81f7053e15244a2828d0a661f42096c02110fa043c4a1812d066a2bdc03d8b2b113d04b62b08559127a136427d8b9281ff008443e810f0ba2174c33f866d0c5a195407f834b062613ec19e83d70203014400780e481ff10c422e83d705e9009607888eb120624fc03685610ab20094039808512822b641c2838309f6250c26c8b92804b174433f862d004a0d2c18984fb067100962e9866d0caa173c34685e1127610c4012845c81e324fc475893b004221f42b285610ab20e4c1c88943086207dc14f84d50fe20994296409f810a010a036c06d04860904494406d97b624ea021c393070e01cc021830700da027c48a88ee813f0e4403985d10cfe17f41c9802100e22204494895903ee1824257896080e30a2c3f88bd308620a34499406d80e6174433f85fd00da1b54474406d80e6174433f85fd072615942ac829f155624a4496893308621fc202ecb750a59010e2e9866d0caa173c34685e1127624fc47589411286240c218846f08b200961eb814080430094010804305d60bbc178828b053601740368ad5165a0e2c038406d82020176012804305d62aa402e806d0616053c56f80f100860094036809f05de0e4c14d802111a605cc4a9406d80ba009402182ef05360a2c17582f115522b5407f807107262a4202ec02500860bbc14d8aa9004225541c9836e8087010c080805d00d903fe0108b430a022d52038c597027a0224563813f155e008403888b102e6243a038c8cb02d2237a036c043004201b40388025025a23a447680ff041e084c10a82eb05de064457340ff825a23d4010806d00e200941b788eb05d60bbc178828b14da)) (q (ReplayFast.packedGroup 6 0x864580887c813f2abc010887f166621cc43b817105f6027c43880ef158e04fc566409f804221f443f859b0d1e21bc119808b84321d32038c08b01de0352021c025155e00842cb85650ab2010c55481e503d60a84440888510e621f443c807102e2090c280828f029e223c563813d01e6053404482f115e621c2038c04315520094010888510fa01c4280888e80e3008443b816715522abc2cb8391070e01c4252891b002a04f2021c025155e049c01085970aca15641528043029e2b1c09e814d002a084c04f8b61110224a445188bf127607c445c828512322db414880fe813f165c09e801504262b1c0a6814f155e15842cd809f03e207dc24e40ff84fa1c8a079c597027a02240938aaf0b3a166c1c3837b07260e445c880f111b225c445389730696259a078c0f10fe1027e010859d0b2e166c43d888510e621c443e809f052a14040c080f3111e1af41c3834d06f61aea04fc7f1004216742cd887b110a21cc43e8295069a14043e1888f00db0e1c1bd4043804a049c010804316c222044ad8929120e05940f881f712322584148819300da080c580846704c201dc02e8b970cd212ac5c7406d925201b449d8aab0a0218043348657070e175407f807280b7027c3f84043804a2abc2b28559054a010c02d4141806216742cb8684826b0be45794131919e232c17c828d040e1ce204fc34d013e0a3c3e140f1869a1f0a04fc8cf11960be414687a480b72abc010859710f6221443b8873048e059c14a8053111e140443e8b01044e08a410a887910de01dc0148205069a1f3a029c021070e03c403985d10cfe17f402981d903220664109887c80a70084252852d0a8a0e4444684af11050096010859b004a2aa402988ef10ea23ac02d88ed03ce0c14473823105ee085c3a6405b80a6009401081eb10e9014e0128aa90042165c2b285590b36016c440895b1276014c4a481ef03ce1644182891904620a0c10b81310862257c1c9809e82631cb43b782b50e8d014e010805280b7009402d85610b3607bc0f3849c80b72aa402d412d825a243403d8898825b021403b88a880e3008443e80f11106090c5c0405383d62202012c05311d2009447788ed0aca156418282be80a70094010859b00a622044ad8929129208ec038812d026a0e1414b854d02621a742e883050cfe176c0a080ed021e23541488b6e826319a40988b36826b04b401088811252165c2b2855912be10c40a3829f060a07d45358919050622fc13e87790efe0a4415688d5021e1ad2096c393129224a44af8431060a0e1c48e8021110208ec4ae869d0b9e1744346867f0bc2176c09688d5011a0a4409a80d5027e03b40c4407180a6009403841478cd225242cd854b12c214d442c40719292241c0418163125208ec17f8aa3042a081c5a64053804a00840b6829300e2051c1c28053110a25344b8808700e6174433f85db060a0504076810f11b22f4c5b7414183122be4028405382be00942cd8147070a15342b28559060a05041048053053e0bdc3fa853704aa24ba029c203060a166c1c2859d0aca15644938867053e2da414687a905e613e41a685990d2e19dc30287c306f6014c111819b0e810826012815f060a15942ac88c1053e0b2412c892482830a4c0b68957126e25f404380730ba219fc2fe8b7902820bdc5518a8703a1051e01285650ab2094c0a3894d053e2f4c0cf414784a600942b285590412051c49982bf853e096617b8255851a1ea2129c025060909462938856833f0bdc3d4419b8fe204bc37f80610f8501c6012829302da01c44a6890b05f6020c129825080e30094184815f00e2067c0cd825505ee0e3c48889010ac2156426c825912110956149808305f605b4129c20f04430854551419b804a057c129819b04aa2da40418309028e0bec21982bf070605b44bc853704410afe2b0855909b225ac12cc4bb0fe509560a3898084a7051c487419f852605b44938957028e254c4828385071e084c4a7894b032202141634071804a0c240af859b118201c41c2854d0592251c481894105f614dc3fa4071859201c20afc025052605b40af820f042a094c1c3894d033e25c2129c02502be083c10a829302da0e4c1048b690862258c0cfc08705ee2a8a038c0250612067c038415f82be0946164893e833f0094164819e8413051c4a9419f872e2efc5b4419b828e24ca0afc02507260b244a1814788622da20a2c145129e24340418072828b01cc0438085120901c62ce84870b2e24e4481894312820bec218846f0fdd016e01082c910f9010e0fb81f10ac2166c24e4025804216742cd80250452067c02188f510ea23a447e889700b60cd41c181f7033612c41bd88fb06c212ac41f405b8086067c47e88e911de15942b0855909b223cc25d805b054a0afc464405b8ab2067c2b084d9008623f447488f511de0094114859d0aca166c1868385053e0dec14683148087067c010859b00862204334805b066a0e3c1c181f7176e2a4c2a489610a66216202dc0250406010c2338227123200a4494819f0cd2256c5cb82130322256418984bb00b62354046816b001a169434685cf0c5601cc57f807b12f5016e494819f0cd2256425d85590ac213640108881004a080c233895b04260054114859d0aca166c128829f070a038c1bd895d0216043c1b0815f028a1c4a021c19f004a) (q (ReplayFast.packedGroup 6 0xc2a2dbc5b704a5176610282508baf037c1d882cd87e60e3c1fa41a98a22081c16641a7834e06a42b645d5862612ec19e45d3848e05d44b245d181720a222e7c36106ba26e207dc9c101f626a221cc4390675173611d823f13f1172e01e80cc8b93082409a45c789520ce22e2c53704b516f604b80ea845f08bc03345af82aa16822d6c187088a155a2d5c385091116a60c3825f0615169622285a08b4711141e7459d8b060bea07fc3b901fd034604881368197034400780ca8b3314842d0455789120e14242454386320cca298c4f10b2914262b484a0840b081409a44ff8b02164a27dc58907f113e60e282888637159c24e849b00820c6c19944bf87620f4225cc32d094112de21f84b18b2e1682233c185060d1196248801a88bb09941854145828a19021e3c491078d10be28c85a085f713c42c8419b96ca163a0bdc6830ccd009e2178027052228e2084c4bf0336042202bc17b05f6015a22cc08100ea01fc4f4443d862610ee19c8439975a012221bc3e315fe29a406e443588920582219c02f00c910be0138a1487b7025c01543cb88ca0ee407843c984ce15140fe43c7891e006a1e2c3b9087e117c078414d8122053409b43718b1a138a15fc2bf06650dbe1d883ce85f30be40ea434f84de0a0a02cc44f00a5011e00f8365008e2dc402c434b8b86059c1d0415782ae168218ec075003e011218ac5bb028606c2186c0c901a2024c1414309811e03aa17dcb390bd10bd60078050859b0bd416642f9956a0cea15dc2bb10d10236148808c85eb18742de42f3953e2e32163cb4100910aee2ff814f05750b061488869157e023215fc31d063615b2152c0790052087c58442a18066014214fcab506710a5e11e8b0c85271134537427f8ae609fa12cc571079509562b883c884a715c41e342518ae20f12098c6930261092e33f8660846719fc30c42298c4a1882111c6250c25088631285e48413196c32c42058cb6192a0cfc65b0c79066e33b865c831319dc31d417d8c4619c20b8c6230cc9059e311864482bf195c331414f8cda186a0a3c66d0bd90516346862682871a342fa41418d36166209ac6990b3104c63488598825b1a5c2cc41098cfa155a046c08d15d903fe2cb843881e7165c21d40f18b2e10da077c597087900961a48024813f00d452e402180422222045c021110901ce010887e80e3008443e406d804221e202ec02110dd016e010888c80a7147c2d0404382122b12015c10f01c5001e1488006804f0a341478a10804b00342b2855904960034177800d05d6227401280270ab21594151876b15d20032013c00d0ab22b542ce85970ac2166c0ae8027071e0e4c26c8a91174e14044928903113e24f40a184bb0e360e141a6837b0e25009e2ce800d15aa0bac2cd802711ca23e44758ba7112e0e1c1bd88f7090e11bc1b0820704be1d7a013c00d15aa21b40138901121e240c44c8241086214045618387072204b4486890900e60d8418985d706a2188c31c4027801a00942ac82eb0516165c2b0802704ca07dc02e84d11522094442c402795aa21b41758431126622b403b8bc6804b0034175889d001a2b54145802110ea21dc0b1802110f621f4120850100a6223a006c00d0086253418285650ab2009455782a111b22aec0cf895a801b009409385650ab22abc15080430b2e00340a78ac7027a04fc0a6801500562d844a488a3117e01e4013805b155224ec28082190cd2015c1c885c903c6256433f8393094a18b457f895e80b70094006814f0056228c563814d117e009c0938b61008625242cb813d002a04fc494829116b608ec03c8aab0432172a015c00d004a053c2b28559155e0a8402183050b3603cc0158aa90466016c03681e7156e0a3c3a0406d804a2abc0218305001a053c2b28559054200ac554805b0b3a166c460828f00da03c202dc59b155208cc469889511a20bdc045402b804a049c2b28559155e0a840218305001a03cc2cb813d0112003c563814f0b3a166c2b1817d052603c41bd837d070a297454a8b910b260fcc076818300b603542ee866d0ba601cc0388079005622aa038c95312a20f6c3d787c880b715642c988d311ba00ae17b87af0fc1003601281270086027c0068b61120e25240b2802b12522aa40f3866f1276246410b8b048057049c5b0816504762c1410a8207160224ea006c0250086027c0068aa903ce19bc07f8a8b02e219bc04480910056016c47f88b505ee0a3c579405b82e20a3c02d402b82e2241448b88bd051e04d2006c0250aca156455782a100860c1404f800d03ea00aa02dc08305f62a8c03985d1040e19fc45d85db00e100ae557805b052605f40a0859d0b2e15842cd8ac7027a0224048816100c22c0424d837100a203b4015817101aa19440a2402b82622342006c309155e15942ac82a50fe20d3c14980ff0b2e04f4044809101de240447f88b5052a064c01581d1001a16bc30040ef8b2e04f40488ac7027e05c41498aaf028e020c17d80731546173410a868b1602179c0bd80ef116e085c45d4147924e22f448b8b7d03262b0403840ff955e232c46988cd02ce020c17d8aa3042a085c58088d0813f2abc010888110fe21cc079823d02e20c245998877013e0bec1108b0081e72b1c0a6813f029e2abc010887f10e62d144378871047a05c401380f316ee015a079c021042a) (ReplayFast.packedGroup 6 0xedc09e4691870a298a2bdc3bb064107362c487d481ff15ec40940af839a02ba039c7d907fe1f6a038c45f01fd0176039807100b9022e2c2869080db01b451f89eb043a28b2036c06d042e087c4f2406d93be0864514400d80e60034045806c90fb010424d41af85621b0a038c20f035e0864038487b8632006a43cc359091e0c64250473785aa0b4c39b408b841e022a422c56b05091c961c183910a9d0ebe1d78725108919062cb86408f631eb43d884090f6d02be5298871015d21de18b801a8f7b0c5c43847bb8f7a1eea057c0af050921d62c486908bdb17b424e4873815e006a3a9c75308121d3a438c27104e6006a435c32b10d521be13a82770035103e36586c7081e201a435c0c310d5102e205880c90db0bac006486b8c320a1c138801a90d31134526801b01620f42342c685056a1f72433c8330d3b1a744074865816a0a223eec7e10fb210243ee47c38f86163a15cc7a9012b0ae43604093812602542b64851888603c2409c57510a11f9e40987e690c70ad43934401901a1b4420088168f7f1efc3f148598e9e103435447518ea2101c3544811900a0ffc408485381c60fd2389c58f056a1c4a426c57710a5212e22485a090870c5c1a3483f856a1e7a2c9c4230b250ebe1d683af108520f622683d086ff0e2c1bf46638b0a15b42498662906f12540ee84d48be3059c2f848258f1e206e15587b88f7f0ad43c7468b8d160aac15a87a885b30b643df4813856a1e523fbc7a10fee0a9c3eb47f38b122a0223ac39908e91f46050825888e71f4423947f186922a3a3f7c3230fdb071424f47d5877615b23e9c5910b2a160421347d1841219e23e7c39910151f36246849e8f97060422e44e78a32139a3e4c51909451f1e008801906651e0627981c709451d2e19484a08e6b1d2c3c082db0e69102e20586d08d97102420686ca8f17143428887668dab12440dc84a08817102c41346858f161a143c346938cce1b543c643fd8f8e0ff4349880c8f8f201c41383ff10251f0e2bc85750fa5141e2b781308917122c29385068f7f1e0c16d87368f7b103c20186c88f771b2c20388128f3312440d5437f87121e621bec37f06f91c8e28c87228f5f10842ca47658a1e14443b247758a2214343ba474d856e0d4216cc2d905be1d323b0c50f0a2214343b0476d8a1a14443b647738a2214343b947a58a1e14443b1476b816e1daa268c58703be123427484d086cf0e6402a83668f37045c183479981c60fe23a5c2d905be1d2a345c68b0f051dfe2b7819a8b5b107c2d64779892206e424e47778aea20fa3b7c5850ad91c961d5884a8de71c9437282db0de51ba616c82e105be1ba23b5c18102c11da6204881a8d73029435c475f82be18c2232c4a3093a0cbc232474789e615422ecc5710bb115562aa827e8e830e9c243406b807201aa39cc55f0b211cb627985488e4b0b8c16e872486d3015409a819f06d11c8e279849a8e2715dc3f644e7891a139c24e4205840a096230dc61b07e11416282817b0d351c462bb85790f951bfe35c82b10ef50dfe1c0837e8baf06142eb46d58fee0acc37146cd84be08da35ec5590b411aee20c83ee8d6b0ad43f1469d881220a234dc4dd0c491a6620488248d2f123427484ce8aab155412946958152029c35246938806200a348c3bd0ad913ee1de80e109f50bce04382f281d303a4091468f8b1e15dc3cd41cb865e072c250468d85a20b5c37943fd88120ff440b468b855e1dea342c4090f1918a63bb82af0f19175e224862885ef08f417b45c5810e171221cc081087110de20a85d6829305cc21b407b85ae0522023c07b008d177e04285de852f020c14b45058a1a141233fc4bb0b6118860c286208c37186c02144ef89de15fa184c2910ced000e00181d481d303a418481248b63000c2d8467d81f2012a33bc19303a119c601e80ce8cdf11141e8457b8af615dc42f466d8a4e20b2334c6d109ba1b32333c6670efa0adc3614667856a0ae435946658326091c0e84663892a006a1a8c6c10d720aac371431186220d741a846618342083232ec10315dd0c9601683248cb706740f146378076018a2e4c4bb0c6d11d62e4847480af01dc02b40d782e6035a32cc44d097d195e2b383d28cab081c52546538abe0fe22ebc5890bad0026004833c81172f340384025804a022a328c9a306c6263a26bc48d0939134e2b3855b07e910ee26b855b09a5000e0058003087519362c085908c970eac12840fd81fa264a322c5830b21190622185a08a131424141463d891a1352315c1930c5618c40a18ab302be06cc0ea82ab09c1001e07c80068c77110c0b04639832618de12481d2858f0b1c32146358222063a17bc2f704b518b60b98b628c53057421a80910279189e15a87988c4b15d42c74623876216242b646218892121a30ec3b901e20e241fc418985c606222a1c59f006f05740ad803700cd0dae24e849b0082150a0c4c51700aa04b40c4836a8c3716241f7461984e602cc14345058a4e122c28246138206041c23a4609807601aa302c187060d180650b828d142515f62be848b0cf517f6177830489ff13fc4e8835d139913fe1b083631435105e20b84fe8bf309942fbc187061517d605e84f88bdb15a414145e9888a104425f45e5875a094a111c2230c99178609685b50a79177633a812c83530b540d445db83e2))))) (q (q (q (ReplayFast.packedGroup 6 0x26a44d5811307ce230212bc08503ee26d422b82570c8625940b4816502c6270c4d489ab012e0e6c37c85cd9382044c5bd439b8a6e16f212bcb03010a115c12b89c302d211bc54f863f0735095e18982570b7b0e4c4e344578476245a11ec1930476021c1c9838d138626f411e89ad02d211bc54f89650c7e2c0c1cd43dd85fe05fa1cdc39b1136173c1f183d9152a0c964d48113138108f611e863116062acc4b281d102e605bc14589a907b626aa11ec313064a0ce425789c482db26d40438023009216e456d8ae502da26c411d8193120207444e3828b07260e344e189bd153e226c0b9816f07ae26a42de89aa82db26d404380230092170c0b385b915b60f7425284b3138e0e4c1c689c3137a226c1eb83e307b226a44e0811111be230414d89ab136e05b411e43dd810e2f2c4de838d138e14dc22b83a083af008c21e410181d626a206cc89b120d0026292810107ba26a40fb89b50b9a03b448b823f09760a440eb85ff0c06299c319800901b117360288a951372040401989af122e0cf619e84bb0c622acc31c43dd938e04040878a95137207d402889af001e07dc0f7802b136a26c42e6828b067a2ad433b410187ae0f7408089a887bb0f741f189c1138607dc1c289b5121a26fa080c10f020124660fb89b4864b0c4c44d8339064a271c25d891783de26c2192c3d70726270c1ec83e3138226a408d80e5001e29720a2c30f06e200b44da80870a760e344de8695028a0c92315c081009100b617c89c1013e26e418781f1135e00b4315891583d626c21b8c2f91382027c4dc830f138e14cc47c42f985f20c4c4de838d05f20c4c4de89c709520dc419d83d911f90dc629984a906e10be617c89c70952171c29983718c62057c1b842f985f20cdc1ec89138726270a17ccb030c8618c4559839313860f64235890f136a07c44d781eb136212bc332819305f226dc145891186020bb2487c0870a760e82486c09f13720c3c335825713890a7e4e0809f1371095e14f825688af0ce45e5833b000a26f422b88fc91f312a447c85c6921705a4484c3851385241e1c089bc801712ec5818b4b0672002c2e449058cd62714480890383ea260a480c087049219fa47fc191033223ee10989b284af095c4c14005862626f418789b9000a08fc0438bbd02ce23ec47ec38b138523ee0438537074208fc23585df138226b404f8bb3130523e647b86308cd714dc11f84a911f219ac29448f98a6e12a412584de896726d429b808704ae271447c86310b8212cc2e348f9895223de0af84de84af08fc043867f136214dc0f489af004601242e0860d04ae085410b866113650a7e0f781f513620a7c4d748f584b60bfc4d648f3870a26fa19ec4bb061e0cf2478c0810a6e0d2c026447988f20fe2372c3d114f20342205c40f081503f607e899b01f2283207ec10701f91b6e16e86da8d4f1a9c47886ef014e1b92478c0a3014a1caa353c6ad0d3e02a435348ef8b9e28021b1c8ef140a0d8c4df48ef86ca0d744de423d847a2eca163c081058e1a5237cc47107411ae601f80ce8d2b0d741ce42dd8d2a1ae437c409d813a04da16dc2db05ba1baa3b7c3b10edd236e1d583ff04a5193e1d680a504a5152e130854a8257148c327407584be236a00fc01f09ca01d40b885c2825304a40958ad688cb147c23242798032005c13c48ed8a3e126a32bc44b065a195c25c41bb892206ec25c48eb88de05a40bf48e983260752473c185090923960fb830a91c7078c0fc402f805e049246fc0e3002a078a46ec181024904e6043813891b70704290823691b30704290849c91af112c19683ce90eb21d400d472d8a321cb2220c44101e105ae0b581631325235603f853b118905762cf815c91a70ec42c480df07e9229622688a4805f00bc03348d18bd2111420888cf807e0f3a466c0df0241232e22683d2851b0a3412381d6906f161441b84d5003501d603a80489193077c0fd48c781ee040c0828994827308fc55085c481ab059407b813901a9231611c825a918728d42808a3a9183025c07248bf84de00f414248bd895618e4301817109bd18ae257862b067122ee2d9833900162e3a451c5191145228624688a091732cac0fc48b7811e039a45ac0df024502f605e82888e73071439c828291630714457c5190bd922b6438801b01560a1226ac49306861352455c0c314fd22a62b5855f07e5229e2af8282914b29341e748a384ca2c8a450c4e90939227e2798a82913b0604181432586ba0c9244dc313066d0b3e03f8048853f064c14f426b84d60b4c167489984de2a32322c4f50c8916de1d585b70b1d1e0628e82630a951bce03282368dd3148432b84a0834f069c109468d85a61a322e2c23f0b89164e28c87808b071ba437941cb8a46072a25cc51f097101c621f807086f3160c2c9437786f2167c1bb4665851a199244bc23d16c6183417b429f89760a7c2e44895807e0cca447c0eb108309cc14245e3883e19ba03dc3ad014a094c2f1807a8a1f14342878840910314642798881038a17b2166c0e10599223607082a290eb21bc43a432f8a320cbc3c0488b89e6222628c8a84910f161c442c1df16b1220628c84f3150a2202221c4430795220e251849d091e0cca440c78f10ff1f8c15a883290d7027c0fe44c9899215b221ac1850869204e1d682548fb70cc443547d58766) (ReplayFast.packedGroup 6 0x7b44e24179936e026c4dd808900fe26a4015817307c604cc59e40ef81de026c4dd8179138e12ec03f89a902e60f8c099808902922cf20bcc179136a01fc4d48173013626ec1f181330112075c59e819705160a544d68911136d065e0eb807f135205cc04d89bb07c604cc044819682f301fc4d48173013626ec1f1813301120dc40bc8983001226b40cbc0f706a505e61b8807f135204cc0b980068293026c4dd807f1352022404089bf070a0e044e181491379058e48489be8137026c0b1802b136d058e568809a81df01fc14889a881370e3c4e1807f135205cc1c189bf010202240998add01da003c02882fc812f2384167402b805601fe56989b300fe26ec1c48391137a14044e3407f82c626c403f8ad31366066404b89ab0266224404d89c707260e344e189bd02de25945c78b03096a12f444d82c305960f7c27e867a8137066404b89ab0266172425d8603165218cc0b7833913860c4c1c589bc80ff065c4db81631362025c4d5809b0102075c4df89c707060e141c089bb138603bc4de84bb086205e44c1807f00fa26d44d6830108b227041ce881c82f326ac04089bf070226f41c289c308620e0c4e38009135a056404189b502f207dc21d4179801226b404189b5136202044df8383137612ec38d817903e21b7419289ae83af02041884197812e065c4d54163812e26ac0b1829b136e065e00a82c911f5058e04d8099002a224c0f181631376131c266856c82c7224c04d8099002a078c26289c7012e26ac099833502c6260c120819702de270c1c58385137a26fc0eb84b28483005404089bf070226f428088fa832f224c26281631306129458b4163938e0cd4004845503de26b44da89c502c60bfc0418b630c1a065a0ebc9bb03c607942528455135e075c4c14133848204cc4e38245155226ca06ec29d01b904ce1208089002a0e441c9838d1376270c4de813303c60a2c12189a907c62b8414eca691135090e00a82410266078c449809b053a0a6c4db81a7095904ce252838d137a0e4c4e18391137609040448015042626cc12189b705de04cc14581491351131626284c8848326c41208ad31365074e1c389c682fb06844e389b3071214044de4145895609240e9860302fa05120ecc01503b226a41a280ea83b312940ec81dd136107662708249010206444b28b4b05220762270c17309bf0e3c4e144ad848626ca19dc1e5135d0c964d88193137617243018633067612b44e183d907c60c92256c9b11376064c2e48b4b049200244d68385137e020417c89c10736259217cc081136226ec0c985c90c06059c00489ad0df214dc29982f8867712ec19d439d8a4a0cd421d89b1094a00244c18107094e18e41ce44a78c062b9431985b915f911660888b3a88ab07dc0f5843a87cf271408189ae873f0bc40408301135a05a4565809e86bf0d7c0f689b086bf12ec2de4085842e2cd2040c081010a0d7a1cec1f3135d0dc6041807f06bf26b40048982832f08fc0cb42fd81f2260a17cc919138906c607c89a8832f14d412d4145849214a2001c4af0005040e011862b0b82057c08189c70a6612a426f4103804618ac2e181670b722b6c040838d072626f44e18bcb11360f641f183df094a12b425383d7138226a40a2839d0bbe0d7c4d681110205051625280230c5616fc0a385bb028622442978539020604444d6809f05e20bf4133867b042a065c0d841039122237c460829b13562e944db409f8102040c4754087872e07bc0f681e9130626d422c89af00460e444dd862b0b7e051c0b68393135a270c081816905fe11bc0bf402d83d607bc4da866b138900ae14789a880130514015837105f2270404f89b9005626c400489c5095e0c3c19c8b030c860e1c1c689bf137a00b44da80870a761a52188c387137d0be60158009138a0c444df82f906e30e444dd4311870e00aa0b8c383137500ae00489c50056027c4e0858d1362271c2558311135e18e4301817109c10c46015809f138200244e289b1138e12ac12481f1136a14d41b8402b801227144d889c709560924188802b13820dc62c684e30cbe2b9447f81d28057271c1888009138a26c4015811b05410c464dc8009138a26c425585330a6a26fc4da81f1135e18e43018633070626ec18783e6853f1634270402b917a26ba004c02b001226ea087c383137d002600489c7028a26c40fa81f7135e043c4da4145873e079c0f581ef135e26d44e2831113760dc41c389bf028a0be414f4371938e0dc42548535137e0e1452e8381138627044de858d07b2226c3af84e2873f00cc01a89af137207ac0f789b5138a0c444dd830f028a26fc1c389c70a6a23e2188c383137e0e444e38533071226f41c789c309b607ac4da854f010e0c444e0809f06ee173c3ff43118b1a11ac1d0824b8c86092c272410f870e08f44df402b922e0e241c1838f0722271c48c824903ea26bc0c981cf137a270c4df80870a6e043c4dc85cf005607442fd860316961c840b38965062211541cf410f935e064c0e78a95021e00ac4d481d1156618b2486c4af095626ec17ac391138d00ae14589b1052226a4015810f05e90bce29b82f2920f26a431fc29b136d17fe55c804881eb03b407a80e3135104061eb83e302010f6e0b9816f02d226a44d589ad07b605b44c140db81f2036a1f3c339095e24521cdc16502c6)) (q (ReplayFast.packedGroup 6 0x26c40f289af009226ec25489c7070e03d2024c0050092260a00ec90d0005002e47480230bfd000e00189c7003a002c4d8401d80fa000c4e38005130600ac00e89bb013626fc1c089bd0626171c31985c303be07944d780230206012c06b80ed01c5026e0408103067500760158383068226fc04d801d003607840ec409b800a260c1c189bf0a66026c315407d800a260c06c89b103ca26bc03e8103137601261c18049137d01f6002898301ae01f407688df053605244db4103800a260c011843d137a0e0407ac103137d036600189c7001709240028983001616c44dd8383137e14cc0a281991366089c0c989ae801700144c1802b01ae04cc03e863101da2acc59780e2800700144c18387137e02041c8838d072626ec4de89c3179618c458186331566170c21e8023135e07944d88005130600ac2e98003009a26dc14580f505da002618089ac800b002404089bf070626ec00589b503e226bc0f589b1000a27140048081137e0e1c4e384ab0c72180c319802b07020e144de89c30baa2bfc1eb89a9064a0392004c00b136a07c44d781eb1362064c00289c50012092412389c7136e0e441c6890d137626f418983390c622acc56881d4801300144e2800b136a07ac4d88009135a03644e38391072626ec4e184af02d222ea06cc005138a002c4da81eb136207c44d78009135a12ac31c8b4b12ca05a44e1838507360e3c4df82f91381002e00589bf06e200144e28009135a0e1c4e38535047e0364303890b153d002e00489ad001626c417f81131352059407b816302be26ea0b1c005138a14ec1b88009135a058c0bf85ef0c1a23140b3c25d136608543304163801226b423784de82bf00244d68113135203dc0b282ff06e200144e2866b138e057c237891282bf05fc2f8890e822700244d6800b136200144e2853b0056057c08980e3053626dc0b18296822700244d68005138a14ec1b881131382163412586f8801700144e2853b0476002c4d4815f01b2058e3078167121d04161f580e481b30dc400488f4801700244d68165047600144e2853b06e22e6a002c919000a26a400489ad03ea26bc0b2837108ae07bc4d88291156219da002c00b07ae00144df81f5070e26bc4e380d91382044c1f58a95137607bc4dc833d1361036600289bf00160e144e180d907ae00244d6810508da07dc4da81630bce0fdc22d416386e20f7206cc009121626b2005c02b01ca03644df80058012002c4dd89ad04ae26f400289ad02d223f206cc00b1376044c4e080ed001226b41c289c302d211b41ec81f7136a0dc417f817f0bd62c0c06c400b801226b41c789c302d2043c002c91902be115c00489ad010200144dd82ff001603b4564413985de0c0a005c9ad010200ac07283eb138204145644005801226b412b89bd0016001409c415f801226b4015846f08e217344e1400b801226b412b89bd0056002c4dc803510f6064422b815f16062d2c19b83d701d60a2c0f781d11361057e04089648017115c040802b061e002c08980e507ae16cc19b400b801226b412b89bd01022704238810505fe07bc0bf89b10bd6002c09cc38d138d04264dd89b1027226bc0c98109138e24042e489831696002430589ad05fe171209cc23b010200ac48289c7071a0e4c4de89c3062604e445d8b63153e25942578ab30b722c0c4e2833702020a2c1ca8902827300ac0b48173135a26a400481111306226c31886331566170c2f9804c821308ec12683931386020411e8983004605b45d981691359021612689c7071a26f41c989c3062602040158891039e06740d089af136608e409c808512ca14ec58183370672140c08083e107be0f8c08489a9058a18fa09cc0fb07b500b64da83910712271c4de8139034200b209cc389137a0e3c4e18391138e0dc401581e301f6036c4c18009135a0bfc09c40fb82e605d448340db847e0bcc5d985cf003a21da024c38f1386020444981e5135e008c1c88389138e26f40f689c50a66012416385b90b8626e45788167062e0e8423589c1068e0f5c1f583e507d226a40d1817303c60a2c06d409784760dc40158b411696013404b80ed01f60a2c07140ef86e20e8429b82f480fb02044df8387070604cc4e389bb0c6212a40af807d053e270203ec07d135a02044df80ef08b1044601583d707b2039408889c081af02044df8909036226a404089bf070626ec099862f0c66299c2e180d70002012a077c371136a02044df8383137601f44d68301136e058c07789b082c712bc253828c829303bc4d88081137e0e1c4e384ab051a180c3198133810226fc1c389c7070626ec1c085c7062626f2077c371136a02044df81e503d60e1c1c189af13060e044e389bb004601f44de89ad0626171c31985c3009619f42808107135226cc4e081a1041a097c22c409b91ee170203fcaa9005b14044d9402b8056270c077809b137601fc4d4802d136200ac4e18133029205944d680090726260c33f89c6829301fc4d4802d13620a4401589c30b7a00b44d8809b137604cc459402d8056270c2de8149005a260c04d89bb096607940f683e6805b026c01689ba829300ac0b140ef810223ca015c02b15a203bc4d8807f135205cc04d89bb07c604cc0448b3d013605244dd402b81de26c404d89bb136e00ac0bc814981020dc44df89b5070e271c0a484a9032f) (q (ReplayFast.packedGroup 6 0xe043104175875602a40ba825284cf1b1c15887ac84c70eec331425d8e120b8c3aa425b8ed220120bec51b02f9095e12f88b90d9908ee11d87ac84970abc3ee4095812a0a220d1c1a30f71044616b870e820f0614088810684930abc3ec409f8492027c3d1424985ce1ee20ebc6a905621cea06bc0a701f2035c328835d06ca26320b0c0b7089a060c20f816109122c7c0eb42478f1a1acc2038788848b101c3fd4243952a07f2120c0c3108902960528286847f0b841718726847b0b6c38082e30e8506661c58198846b148c030823484770aac3c3422785aa0b443a141a3855e1f8a0d0c1a30341069619381a4844b02fc4394095812a1f843d182b105561b0c05a877c812b089431480b5012a1b4415687b6812b0abc04a422584f60ad43fb4223811e039206bc0d71315087e1778466843b072429085ec84330604185421785de0c1a10ac45f0c39081606181d683c31434293853c83b30b5416b86ea83af11341ea41d580aa00020e9c33301ab147c26b408381060bfc06a41cd8b120fd426985630ad607320e8ca4d07a507360e68874839f0f041df801a814f13fc05389cf06ca28720d8c6710d7212820b5c16b132e05944c8417b88a62062004c69b02f600220c9c19314c1069e01686a301521ada0acc1590c762a9a0d1c3d70f76209c20286d083431eec40b419986f618dc1ba419791ae159c25c41638732150200ec3b1003a10540b1816d062e0f3a051c2dd0db61c64051879483270e3c2694191832a064c51b418f94e61ae20bec3a70aa105e627a88d882eb088c13f4173826e01c20b8c55f0aca15ac0d34099813203aa0b7c13701e505b605680bb003505a627b854a82cf14643a3405d95be01720b1c41511a5057e2c284d481ff162c07f4149876223420a3c4f50e7103d607a8400828b00f400d80c70b960cac45240d381a6287a099c51f096102162898084822712341c984ce822311242d5410f889229da084c3230fa1041e22488e6820b162c4404103888e1d02080c52104be1c7207ec85f0a4e218207dc2e300aa293c11240f581ea101c206880281eb1b1c1ff86c881df0fd40478852819b00fc1e68a730199037627885190939036e20e859481b315c410240d793420d844cf40a789fe2862052c011002a032204fc2e70fc5026e1e381c9000d025e2cf82650e8d021e204877e810b0e6429e40818a3a098c2a8407f90e20a1a03ec49f0ad20a1a026c8bf069d012e01e8033024101262b785dc805b00b405280a70ded00b638b80a30f25000e00189ed13c2085c4f3402b918e03f200ec415097d002e171851706d10026286848a800f148425040058a42070445040038006290410e8a2e8007087c10c8a2a800300144c1802b0006001c4dd8009137e002c1c783911386271c0b48173135a26a400e800106da270423588f08003002c00389bb071e270c0b9800113510076005800713760e3c4e18173135200144c1802b01da041c07283eb1381000600489bf000e26ec00089b1000600144c183eb07da27044e1846b012e190c077400b80060dc400089b10476001c4dd8a9f0c0e00244df8391138e14dc12d82f100160bac4db400b800600044d8823b06e2001c4dd8a9f0c0e00244df8391138e14dc17b400982e2001e00089b1000e26fc0048003047600144c183710b61002625d81d2800f0cd40018109000300044df8381137a00044df838700fe271a000c00306e2093400289830012271429d8007005a26ec33589c7010a0e4c1c681e3138626f414580fb000226a414d8897136d00061f180dd1136000431985c30c55001e0028983138a000c1b8802b001626ec265838f07120d144e389c3137a077c0ee80eb000e036a005c4a5000a260c001853b06e219ac4e38393071a270c4de8bcb0c622c0c319860d0c86170c48785df009a11a44d680ed031e0bc446a8166801300244dd8003049a00144c184b3010e271a004c00306e200144c1802b098607a41c789af1386008c1c889c702fa08fc29b81e300fa0a2c07d89c11622035c575400782e626a2001c00b137e26d40048007000627140f981ed135e26c400e85b915ca18e417a401d800a260c011862a801726d41c180099376001c00189c5000a260c0f981ed135e26c40118009138e18e43018ae50c6616e432e89ad0c5626fc1c28381138626f457f85d5022226a2004c0051306008c0158387072626fc4e1808108720404145800a800f000c4e28005130600744d881f3135e001c4dd84bb0012271c1c383c9009626fa003c10f000e00144c18003138a07cc4d78023003a26c4252838f07120e444e189bd138e092402489b9062e0d1c1e58081000a260c0158bb302de04f44d540498a4e0b1a003c003138a07cc4d7801d1362001c02489bf001226ec040800513060e3c1c889c3138e09241cf89b70ba62d2c3324009800600744d88049137e0bc40028983138a07cc4d7802306be18ac4e185b90b7e2b940a38665013e00244db4007800a260c00189c503e626bc00e89b1009226fc0038267009708540254007810200144c181f3135e008c015852f0a8a271c12484bb13760e3c4e1807d1382026c575800701af03b408289a8813705a40b989ad135211f431a407d88d60d2c315404b8326008c18a862a80930e1c4e384bb02e100760cb8003800a260c00184a5003a) (ReplayFast.packedGroup 6 0x26c194816880ff0724291828700fe15a43a5407f83920a1c03f85690395075e16c877e83871e241ff87868357144439941a78166294c07b416990e20a0a0b2c34302bf10b442940c1818202c41e341518a2214343a4402d834e00b436c41398bca1db2042c527010904463b0810989720bcc32b40f781661192077c51d02d102ce247831081330a6404c40918faa1b9202bc899012206ac02b85f50166001416d82d50ea502ce02b81ab016603bc4328181153a0604432819f002a057c0f2813881df044404840b380ae06ac2fa858b01662d7405a818105b6109404c811e8167015c0cf8091002a124c2fa800b000a03bc11d858f0d02191c27487ed021213e202bc89900ae001404880b305aa2162059c05707f602cc24680f709d21fb207bc1c50c3213e40e18331044d02ce0d5805707f6001404881d7020e1eea02bc899035602cc05780170496162c02b858507760d0c429821f0859015e00281ab016602bc00c821104960bc4048800b0b16039421484e9148628840e2813f051228c410d82c3144a05340a88a2713e203dc0b2802900ad092e06c80b381660906274848d038a1fb427c803f061908ee16b82d50ddd03be2bb85790e7e0b8c37e40b39132071405983b10b0a0a0c144827104fe0d0c077822d879a0352113c58501de0d0c11d40e5916e210407340b3844e161c13781df14fe0a8c05980e4844f024400281d785aa075c16b86e683af0b5c158869e83a7030c32c41ab8122001411340d98186090446581c50fb5035627487cc817b030c120883c812713a406a4091800a002c2c584e9091a07143f684e709ae0c8c285851f1132024405e8a8d114e0a242b580a1112a0c5c34b85250126044c1778605060a1e6c183824d0c360ff406c409389d21a5c29280a109ae167c28584e70016024c08983870906045c17340d98ade04b433a824a812715bc09681d301b216d43bf824b0af214fc11687a6812313a40e284d71132166c285848d0fda002c04884f9151a229c049803f0ad606ac3de832b0d2e044c18683870c42038c20783f903ad06ae43881ab0035024644c8090812b125404a409181220ae2125c56f0b4e1dfc32485530af2094c3e2424990320ffc407423d8b160fec3dd866f01e908ee3de8a54845b093c39e422984fe294c144421d94860aec51e401590e200520ebc7110efd070e2b583b7076a29520dec2d305aa1cca0dac2d705aa1bc20d7c1bd00750056456801514a906a61168066833f070c2e840a98152236a091c125011e048a008c011036a1bca0c4c2c50fd1034613282010cb607fa04ec09d01a20a12057c0af014904d62b5827310a502961418289017e21c2048c2af035d00ee13880a48017136c193821d0076096c12483270b16002c11d81a88017096c3ba803b0496024426e832504b60c9c12a87ff064e00ec12d81c509b62a340eb8569047a1fbc00540918076096c12587750492162c193856f09b620ac3aa825d04ce1ff40a081350452067c048818903530ac418a4189849215bc136865503521f7c1728604812307142b7882307320d9c0c48349069a0c8c40e8a590fda01f42cf85670121099e1938255838a0954168425b864e136c458425584e62a32125c70909ba1c2a124c1050f6613743da423d90121374405403b8076075c19341dd84861f320d5c1dd041e06aa11dc1c510c9075e17a84f9151a0576195827104fd0326438809584fe0a1201dc005020a00ec3d68249007602540e281050192219413340c9812a00ec170848d09b61fb40e284d70a3e29cc3fc83230e9e04142b780c90e0a201c3e78188812b00ec082823a80770c9c0e2815d00760c9c082858b0129057619381c5007608f41708775064e136c3e684d70b3e147c3e38a7302ba15bc2d3864909b61f3426b851f14e61f1c2cf832305060a24453856b014200fc06c8255061a21ec3de83ad0122204408986ba80770c9c0e2824b064e0b842c584db0f9a135c191851f14e600ec3ba810510ca0a2436580a101b20b540eb424b864e0714082832705c21dd426d87cd09ae167c28f87c714e603240aec32305060a242b580a1007e21ec04881d90ade169c06c86491026096a005c56f05c6002c1258349069a0ffc34c881f078a205201dc03b00260c640c28865164e041c117842902ba0f1409e40c989b61f34144803f01920b6e177860484970b6c14440d5838a03520e9c58b04961ec201dc1d3112a00ec21a43278f1e041440d423f847e1bac16f86f485c3139c0e28335064d05d6170817482df10fc0b743358a56228a193c1050d150c9626e8756862b19a43674311865223b2187c3bd05990b4628f82d085eb071417a42c7876e0be2082c10509ba0b1c4164105820a20c2181c25f164d0bfe16a873085fb077c1a2863c85f3071c0dc801a82db29340b642f7830e155a173c4d70b3e0b9c24342f589b6127c03e82f3891e124413f42eb8aea1dc2173c38f022505b60b685e285bb123444242cd8b120b3216dc0a101b10b4626d84a306521192167c8630e8502063c0838701010b2e1c9872c85930e0c1bb42c7891a136c44342c5856a1e5a14fc2b50f390a763ce82b70dbd03ce0078066812305bc04880f28537165c1d9856c84ff031413f4297919e0f4214ac6270fd50a3641f87f481f7145c07d427f8166006a078c46101e2)))) (q (q (ReplayFast.packedGroup 6 0x14fc33986790d0608243e18045104e1b4430989a480670254052803b012a01bc12f824d008e006426d81f305120a0c52b80a10abe09cc0af876100fa1144053832310ce00cc022882f0396209a019c56f00661f0a053c28914ae0a0c2af807d04e202e44568569071615ea03ec07d07f100ee04a806f007602960e28099850607f413881e2807700641d885f503e60a241418169018a157c2b488710af60d5c01d4095803202641a18095038a0a2444a80d4812b02543b7827304e208a204cc09909d2071400c858505120a0c2b5827302be044c177879b07dd02660378019012a1dbc13982710452004c04c81e503e620da04cc019012a1dbc2c285f5026a08b4144408b838a027203ec10d07dd01be27c8a8d04e20a040fc81e3151a0a042748200808f0994023404d84961ef2023c0190616015c2fe834f14fe013413780df022e011a02bc18b0615011e2c482a3033a07340f48724807f010c42080e28043074c205802080770dfc00b83588063022c131801a80470d8c47789fe803300c400c8023051207c41858181054100c600c8023016a02fc028402b869e0bba00cc1470032008c0158467006210a445582ee805710942fa842a8033051c011801900560ca4057402b838a006401180bd0f8e29cc03780f5005600ec1a780e7020e00fc02b81e3048500fe1d4807c80570064011802b09320ca4052402b804601bc08381a10032136c05e849709320d3c14480a100561b44363803f0d9100ae00c8023017a01bc1a78a7301ce0a2408381a1004216bc01540198032008c0e2804680fb029c3684047893e01f4248848f04490066011806f1132008c1028099021e0ff40108059004602bc009801901ca081404c810f07fa00ec09f81c509d21424471822f0a5a02344d38a471492288c4f980f9008d029e40b87b7008a034a04cc023020e008c10283fd004200ec02c83a880df02d446e4045905e20041cc88268077008c01888810a3213c406c85910fa615644254031830202d407e4023804617d410d8023038a0a0c144815d00620e3401d81c500460a0c05381f900620e2422285650b4207f42a384db0ad6168c20e83fb0ad2157c26c8109008a20ca018c0e9014e07140fc803b0046111414185650b4207f42a384db00620a2406280630ad6168c20e83fb069e09c406482110ad217d40728619026e05bc190839109d20bbc1bb8027008b03fc2b780450b1d009e1bb809901ae009c148806e81af0ddc3e080d70d7d03a605381c50076008c22282830aca16840fe856b0b460e0c0e840a7838a0a0c2b4834f0bfa07b424f4099814e1c543b1883b040e04bc505403b80460714141828902ba071414185690ad6008c01d8065879e167c250403b804617d40a3842a8063008c0e48521050609c45838283051203142b484b900c9008e01181c5006211745358288806300c40e2803b069e008c132820109da238a018c023006203a40f881bb060a29fc17740318132008c457809900620a045464031850a157c2c880fd030e109401840fd82d60c1a074c289022a117204ec28304e2238a04cc4f3004500c653f803080df230c14786010a02283a01fc7110b6d00c64478120804700c401182a100dd008e011858b006203d40d78057038a13e444c830d007e142428f88e3001601de2b787c3008b1a0434385b5013100ce34086470d06096411d85a68063008c022807700660a0c1a7827100ae00c40f181fa806300cc144834f0232042c076800b0b160bc413d81eb04be083c01882db07f900ce076800b0b160bc413d803303e2079c2fb83fd084a06fc04e8015002e28f453880eb043a0a44510409d83ce03b4178827b051629c410e4077808a01dc144811511c901de0fa8045838a0a2405c834f0046002c2c5856f008a061c1fe807700ae00543e186810d0e16d403f83050133093412f8761026209740da85270a7d01fe28f83290a1101de02281c5050609c41a780230602015c4714045804607141a782db069e162c07440238046071414182890ad20114186803f093d01160e28023028e17b403f851f008a05dc0c383fd0e1a20bc406882710020b5c2b88474808b0d3c10b4031944228f4148821c8047051c0e2834f0512008c186842901ea039401882410da214b407e8a2301f2269a011c1c5069e0a0c1388289028e13a4011830b022a238a011c2f104f603b415e86170286067c1418271051207dc0f6825f041a018c0118117030e0ff40bf402385e209ec07682bd029e16fc11985eb0c2e050c141819108d2181404e809900ee011418e802313aa276c4ee82c1139506461fe842502ff03f42968a33134e064401181b281d31094074407b8eba1bb43ad807b0d5505ee410817b105105ae142809902390236336883080df0a24018830c808b0af430a814f15ca16fc32e8045063a01bc4eb89c90612276203bc16b057a18545788227011a01dc0bf405d80ba0c12125c03f00820a22046c985131202344c3422793262664046899684370a8402880c50511074624b8481061607cc30c82830ad615a4138822907020c8204ac569092602520e5c4730a8101fe3b9807f0a1d06ee08a85da82d312640ae828281770f1c4378622815b195c196844b0a3e0df401c81d10376018a055c5750aee1fa204dc657097202b405d83c680ff072403f80b90156) (q (ReplayFast.packedGroup 6 0x3c2017c5150a261d12001c003005700843df40298d1a1dfa011c5770aea0b1405540178b161a12006c29f0fc5002e2c1877e800f037c20c81208007001c12f800307f6001c005858b020e01c4107869d089a00bc3dd802b097e0cc419580b110de21a400683c70f32166c52d400b800e097c003824d00e20084005823f0eca005c02b808d009220c200bc265000d0036198832b0175001e00183fb00420214011844d001a148411b8051000e1eec00b84be800f14841188029000d014622680b7030202440ad400d889a000c1fd80710b1600bc59387bb0056162425f8331065602c443783c701760a6c2cd887900a20032017c0b7030200bc03e402380f6021400183fb00e2008405280230f7601b4149830a8047008400180a5047e0214038800b0b1615bc222806900fe024c3a8808b0a2e0154445802300ba050411080a7011a1782053c52d07f60e5c244808d048e05dc4f1827d02950296042800300e217dc21b80999052100c40c40858006162c43380030bee011a03ec44d0ed500fe07985d68007000c12f8071007e015e2c384e905b900fe2c5805711021d84001824d00e20084005856f007e1cdc03e403f806e00fc231862107020e0c22184fb027900fe2c588810ec21cdc01f4037830a112401b405780ae001403880570006008411f84e70ec20934005856f010a04b43bf85b5013215dc426883902c6213a04cc58709d20bf2042c05700e2021427481df03b902160388587030e13a4268838705cd015e001825f0042002c02b8761047e1dfc2ba882c80fb1dfc09685750eee16d442d816310b9015e1328002805311342d281850bee041c10980cd157a056a001c0710006008e27488c8800700840058003004611340148521046208dc55481f9165629ec05b889d030203fc0ad82e50b1e049c04c40298b16008c4408b270ec201f2011c07b0052008c02b40298046000c0388021001601fc0144023911601c400184370ec2002c011406d876212fc14b806c80ff17a40a483b1082201b616680c68007000c290807f0461000e2c5806d11021d84001807d8042002c2b78219012a1a0434385b5026201f40de402980521d84011c0ff00460b543bf406d80da01ee2908231046e2aa421981f880db002c0108003005201b4185402383b2008a036c7610ade05dc11f877f0aea1ddc42d847510b900a628c889e80470bac3bf4003964e01c4010800b0006142c29085f7047e00a4011803f81fe1dfa014c00b007d008e2c4817301c200a2001c0030942124401182130461008e00184b70bee01a443c84a1092208442b0802101961684185817708fa11fc03686a7004601ea03cc0df0832064a014c43f0429000e59380030a420212001c021031e1f1c005858b0c12029401484970422000c2fb80a68053029442186090042063c53987c705e2162c25b8879042204ec2fb842900da1a9c4fb800113f6280c4fe8a0713ea00a403c819504720c4c09482a4814f10a43538a08814b222c03887610042063c539800b013a05cc39b803e813b061c20c80df023d0266340861f04d61e3a04ac6250539024e35084070e0d022e12286c4810b1b8411b407f84261f1c36a407d85a601f403f808505fd001e226800701821ba203fc2d50e5101f616a872e80ef01dc39985170f2101de28985150e5101ce010878e80e30084412406f8ec21dfa032c58b0e9a1bfa02ec815080e1b3a026c073056a070a023c80f081a1b4a022c0390351010e02188350a2e1d9a021c5150a261d6a010c899004100fe2b785a70efe19242ba88570dbe211c327871e807707843f8850480671abc2f286ac80631084298402b87f60dbc0d04021828e0082013c1e303f90086419801503450066296822b03e607c402d4015802a006454681c509f2295c2af856914d62d5c08c810b07ea0134472849e802f054c1854015913200540108019020e1064057801707762a340718463067e194a010c019002a009c2b28b5d050a030c010864d05062a740a981f300b900862168020804f005401381c90a420a242d08155042d009e0a380270032005406c8181085a00fc546855f11520e3c09a4027861600540578013002e006452b802b034e009c05a8865023a06a40ac4027802a036400c8027014900ae27c8015015e123c00b801901b202d421681f3151a01fc2af8135009a0e242508443027a150a013c0170b0a059200ac0331132005400c8027005617dc185803f085e146423f847d08ee15341c883f080570994013c1c5002a0064015825f004d00ae141855f0ad60a24185809d008600c423c402780560a2454d828304e2082c00a855f0ad6006420b8605060e010c0a6847900e20d141c18389009a0e441c781e3013222a426d83fb06ee01dc0134015802a00ce2b28a8c802b051c44c80150076022a018c033007a0a040db80310982131c0ff40338402130c0fc4015802a00cc1c1804505120a145928273009a0ddc18f8a52808b00cc00a825f153607141c48283009a0b2200ac04500662a3400c856b0abe09cc0af819f002a071403f404580660714084403b812600ce44c8147006600ec0e2801905120a0c2b5855f04e2011405c833f11590116216838f158a0fca01dc1c500320ec42fa8095006601bc12f824d008e0ea414180990ad2013426d839100ca0fec0888831011a) (ReplayFast.packedGroup 6 0x176442440198e1e05d43c7401780421e8200ac00300ca1f5a002c00511120022002c0050006008c15980210ef5001600186c08003007400d86a5003a000436b8015088e16442ac80528003000400b80190009005e00b8001803a1ac40008015802a0074371400180360d6c034802100aa036c06580a3000100562c58005002a162c0018351003b007400a8025004e00a415487a08053009c01280030fad009e01382b700061bfa013c0150039009600d8003004a1bec00e857f01b6009400d80150196000c00480a301021cec13280d102fa2cac0ea87aa804b006c06d801d002a032c2bf80030552002405186f504ca0204068817d0e4e2cac0ea8784803b008400e402380061ea200ec01d00061dec1568782803b000c15482b30f51006e00e85910ab2112400d401d8006087c002401b885e0022008c4f10021005e2c8855b02f1004635e8590801b000c013400b8906002c00180970345002e29888328013000c039881b106613d403980090da6000c15487b88013002400a878f0b22156c46c80090f5e20c440780150f5e02a42c88581103215fc1d580030f7220b43ac82690a2a0b7c2be400980421f8c3c78003054e1ee2003c53109ee117408d80d0800b008434940038042006c0058003000a002400385210832037c0c1819300522362003c0090006105c005800506061a4a002c0090006002c2908005083201b40034005800a002400184170d250016004800b003a0042001c00b001200940e08003000a018403a866700da00b2002c00b001200940e08003003a0a34012800b00120704001801d000a04143338437002e00342ba8036803b0704290825f00ea017c00e8257004607e403683c701650096004802514fa20ca016c44f16da166200ec1db003900a645a81f703ea07bc11881710fe5008e2c480a48013006c012800b038200bc001809b005a16a40268005004604140198295031214340048203046a00a2019c00b03820014012802d0b5200bc001809b009a008c14681c10006111c04d81050b521484002858f0d02191c3f3800d0c960c8c01d402f804a0264016c8190c8a002c01781c1005900be418800b005e19141fe80b1020a15dc2c786810c8e14840e0880f0756094419184a10066158409580378a1a00a2019c5210daa0072017c645004a002c0e0809b005b000c41940118a42097c080801104250096322800b0d2600662908018803b084c080401983820404554825680170064043802d0016037c20c80b10006012c03681cd061e0cfc17c4019810e002c0168419061e01e405c400b803600640588025003202c4043802d001605840268057020a008c0eb400b803200b40588105010e002c00181c703720074026807d0d02191c0198077056a00bc03d40338b06141a00ec445083e05b4526832b079d002e00c802d01620414043805700460074026807d0d02191c167800b0a2a01ec3cf40258a1a02aa00ec41f00a100660168087003202dc036801d00b90066043802d0bf2021c058810500ae00cc59384670032000c01b81c70372073c02440198a3e01641d18a750032188424e838b03da07dc0124033810e00b405885ad0066092411f805701fe04140374033810e00b4042805701621dd411f856f01fe04140cd402d8162199c04380b5010e02c42c58033005a00e401b402d807e08fc058808700fe00cc00181ad020a015c023856f012a1a0430886470262010c03b802d0aa900fe0588033047e00fc00181ad020a162c02b80f501fe163c3bf8681008601dc01686110c8e155201fc087016200cc001823f0372071c03581ad020a15bc234828b149a015c07f87610efe0fec3a8823d0116024c2d181410142051407d805509320884044808f13a6020c0a54033810e111c0998032807300fc0464033810e02c42c580330786024401983c3016208fc0828057008e0f0c2b780950d02191c098802d027100ce04384470162041428f8033030a2c9c05b884b014e1af42b282a303d607b402d40338162021c01980390db20adc3c94033810e08fc05881050ade00cc03f80570f1604c43408047012900ce04380b1020a162c02b80ff007203d411f856f0b1e1a043238131005a145401982b70e5500e628f8447065a0df40568af50139003e031800f007203da00dc6451101001e03c830f003a037c20c81b1000e013c00d81cd062e12840fa849a817301b400e84190a3e02cc46688b5030606c2059c51f009e006c059832903ea128200ec445003902de20b8107083210440468463006e0e8c31040b584ca0e940b3409986f220ca043c8290f1e021c44586b50161021e04c80b1020a015c418882d0f1e1d642ba82b705be14543698087086e203a04cc099016100ee2c786870b6a00ea04cc10500ae03fc04c88310f1e1d6428a82df0efd02c63228832815f14642798779065e02cc00d40ab82a20ad40d5405180a2065c16388d6815315c42b98786805b1a9c28a802c814f2a9c111815a814b09dc446407f804201fa046c08d020d02761d18199090d01fe208810700fd0246083808d006e0e8c31084630851023622480f1077210a2042c3fb088e0bda036c27500d901f6389868e80f70ad438187eb01521f9201fc3b3009100de01b803f027901b60ed87f280bb061c20c809d116a0c3c02780ce80a30ed40d240498892))) (q (ReplayFast.packedGroup 4 0x662788519150500564f7899d003e2912008c5190021004e20987d2801713cc005400d808a21542514005800a0aa43c74005800a03b400a400581da13d400240098a5e0022003c00700061ee2003c269054e002428c800104f613cc00383c3001a0bec29887d30ab616041fd849d103206b43f187cb003100361558832800f00242798007111221fa003c00909e60aa41538519000e2a143614007801213bc0018031000e1f62005c51d01de098434440018a3212dc27980010006002c20c841f003a1464006855b093a126c2fc81a3084607043d280210e6a0ebc19183fb003500362fc8519001a0074005841f06d621b4005801d0a32107c18d800d0936008401483330ada000c13c400d8bf20034248848f0056002c211887f0016108c456878c801b164c246804109220094006400b804e008c009800b090a1114012801d005a1f2444a8124805b009c0058025007a0492014c87d0939009e011800b090a112400e84450a32220c0128123024a00843384025804600740058519004a13cc013849d0f9215842b4855b006a0afc222841f0909009e28c84f303e22a0a012c4f305422a543e440238a3213cc348401d8016040c1d382ca801713cc28c800b0902152423e8001030e0e34436842e80171464005847b14c5002e1d2800a8037) (q (ReplayFast.packedGroup 3 0x1654002800b10d6128a005c01904ca14640028001001619040c6400b803209942ce851909e2001417685910ab207c4005858b000214bc006801b02ae003a006c4f1003207c428c859d04ca002c2c580010a5e0034174801a800b001400c82650b3a0bb2002c005002202bc28c800109e200843bc80190b3a16542c8855b00521c8c06e81f1000a0044213887b0aba002c2c5852f00ce0074075811d019e21440bd8014803b0064132859d013d001627885950042108400286d2802313c42c8855b0e461574539801106aa1102008c01909e216442ad80dd03e21c8c2ce82650b160004297801106e6006e0bd809f0029) (ReplayFast.packedGroup 1 0x3001200044184003800a000c0384005800e005a000c00109e21464348400189e200042ca80050836004a002c51909e21de42ce84eb03c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21589 : (runProg 6 (evenMask 217) (s21589,get4 s21589 0) p21589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h63 h64 h79 h84 h93 h94 h100 h103 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4509 u36 36) u63 63) u100 100) u127 127)
  have u5 := (R (R (R (R Z4511 u36 36) u63 63) u100 100) u127 127)
  have u29 := (R (R (R (R (R Z5531 u36 36) u63 63) u93 93) u100 100) u127 127)
  have u53 := (R (R (R (R (R Z5704 u36 36) u63 63) u100 100) u117 117) u127 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s21589 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5661 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1022 84) u92 92),Z7147,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,Z2246,Z3505⟩,⟨⟨(R u7 Z341 7),Z5996,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1322,Z2498,Z3859⟩,⟨⟨(R u28 Z560 28),Z6300,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1640,(R u53 Z2735 53),(R (R Z4979 u36 36) u100 100)⟩,⟨⟨Z796,Z6708,Z796,Z796⟩,(R u103 (R u71 Z2007 71) 103),(R u121 Z3047 121),Z5350⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5686 u36 36) u63 63) u100 100) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1089,Z7288,Z1089,Z1089⟩,Z2284,Z3596⟩,⟨⟨Z440,Z6060,Z440,Z440⟩,(R Z1390 u92 92),(R (R u114 Z2611 114) u122 122),(R (R Z4739 u36 36) u100 100)⟩,⟨⟨(R Z596 u92 92),Z6392,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1706,(R u126 (R u114 Z2816 114) 126),(R (R Z5055 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),Z6858,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2055 u36 36) u39 39),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R Z5417 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5750,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),Z7641,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2382 126),Z3690⟩,⟨⟨Z484,Z6144,Z484,Z484⟩,(R u29 Z1450 29),Z2642,(R (R Z4812 u63 63) u127 127)⟩,⟨⟨Z653,Z6476,Z653,Z653⟩,(R u103 Z1803 103),(R Z2904 u64 64),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R u114 (R u84 Z903 84) 114),Z6897,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,(R u121 Z2128 121),Z3357,Z5462⟩⟩,⟨⟨⟨Z293,(R (R Z5872 u63 63) u127 127),Z293,Z293⟩,(R u84 Z1221 84),(R u103 Z2429 103),Z3795⟩,⟨⟨Z535,Z6228,Z535,Z535⟩,(R u62 Z1519 62),(R (R (R Z2690 u20 20) u36 36) u50 50),(R (R Z4902 u63 63) u127 127)⟩,⟨⟨(R Z704 u94 94),Z6596,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1928,(R u121 Z2958 121),Z5265⟩,⟨⟨Z958,Z6957,Z958,Z958⟩,Z2206,Z3443,(R (R Z5596 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5667 u36 36) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 (R u29 Z1038 29) 53),Z7168,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,Z2254,Z3546⟩,⟨⟨Z387,Z6016,Z387,Z387⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2506 u128 128),Z3863⟩,⟨⟨Z573,Z6324,Z573,Z573⟩,(R (R Z1656 u94 94) u128 128),(R (R u53 Z2744 53) u61 61),(R (R Z4997 u36 36) u100 100)⟩,⟨⟨(R (R Z805 u72 72) u79 79),Z6718,(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,(R u103 (R u71 Z2016 71) 103),(R u121 Z3060 121),(R (R Z5354 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5692 u36 36) u63 63) u100 100) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,Z7508,Z1105,Z1105⟩,(R Z2292 u100 100),Z3642⟩,⟨⟨Z459,Z6084,Z459,Z459⟩,(R u28 Z1397 28),Z2619,(R (R Z4772 u36 36) u100 100)⟩,⟨⟨(R u29 Z602 29),Z6416,(R u29 Z602 29),(R u29 Z602 29)⟩,(R u114 Z1744 114),(R (R Z2850 u39 39) u63 63),Z5197⟩,⟨⟨(R u65 Z856 65),Z6884,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z2082 u72 72) u100 100),Z3321,(R (R Z5442 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R (R Z5788 u63 63) u127 127),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R u7 Z1148 7),Z7845,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2390 126),Z3710⟩,⟨⟨Z488,Z6172,Z488,Z488⟩,(R u29 Z1461 29),Z2657,(R (R Z4840 u36 36) u100 100)⟩,⟨⟨(R Z675 u46 46),Z6500,(R Z675 u46 46),(R Z675 u46 46)⟩,Z1871,(R Z2925 u128 128),Z5244⟩,⟨⟨(R u114 Z908 114),Z6902,(R u114 Z908 114),(R u114 Z908 114)⟩,(R Z2161 u46 46),Z3375,Z5479⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5918,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,(R u57 Z1239 57),Z2454,Z3806⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z6244,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,(R (R (R Z1602 u79 79) u93 93) u127 127),(R u114 (R u84 Z2696 84) 114),Z4924⟩,⟨⟨(R u7 Z714 7),Z6636,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1949 u46 46),(R u121 Z2962 121),(R (R Z5284 u63 63) u127 127)⟩,⟨⟨(R u84 Z1000 84),Z6987,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z2223,Z3470,Z5620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5672 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z7221,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,Z2269,Z3564⟩,⟨⟨(R u65 Z418 65),Z6029,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u28 Z1349 28),(R u121 (R u114 Z2542 114) 121),Z3874⟩,⟨⟨Z579,Z6348,Z579,Z579⟩,(R u1 Z1666 1),(R u62 (R u53 Z2781 53) 62),Z5005⟩,⟨⟨Z811,Z6748,Z811,Z811⟩,(R u103 (R u71 Z2022 71) 103),(R (R (R Z3119 u92 92) u122 122) u128 128),Z5370⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5706 u36 36) u63 63) u100 100) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1124 u94 94),Z7562,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2310,Z3649⟩,⟨⟨Z473,Z6104,Z473,Z473⟩,(R u28 Z1404 28),Z2625,(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R u29 Z615 29),Z6436,(R u29 Z615 29),(R u29 Z615 29)⟩,(R u114 Z1758 114),Z2882,Z5203⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z6888,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,(R u121 Z2112 121),Z3326,(R (R Z5447 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R (R Z5810 u63 63) u127 127),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,Z1198,Z2401,Z3750⟩,⟨⟨Z492,Z6188,Z492,Z492⟩,(R u62 (R u29 Z1504 29) 62),Z2661,(R (R Z4847 u36 36) u100 100)⟩,⟨⟨Z683,Z6520,Z683,Z683⟩,(R (R Z1893 u5 5) u39 39),(R Z2930 u128 128),(R (R Z5249 u36 36) u100 100)⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z6912,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R Z2185 u122 122),Z3385,Z5500⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5960,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u121 Z1270 121),Z2472,Z3825⟩,⟨⟨Z548,Z6264,Z548,Z548⟩,Z1606,(R u114 Z2703 114),Z4934⟩,⟨⟨(R u7 Z722 7),Z6656,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1963,(R u62 (R u57 Z2971 57) 62),(R (R Z5306 u63 63) u127 127)⟩,⟨⟨(R u84 Z1008 84),Z7032,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2237,Z3475,(R (R Z5631 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z5679 u36 36) u63 63) u100 100) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,Z7266,Z1079,Z1079⟩,Z2275,Z3583⟩,⟨⟨(R u65 Z427 65),Z6044,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1379,(R u114 Z2602 114),Z3878⟩,⟨⟨Z587,Z6368,Z587,Z587⟩,(R u65 Z1692 65),(R u126 (R u114 Z2809 114) 126),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),Z6780,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2044,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z5387⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5724 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),Z7599,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2344,Z3670⟩,⟨⟨Z480,Z6120,Z480,Z480⟩,(R u28 Z1413 28),Z2631,(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z6452,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,(R (R (R Z1788 u3 3) u36 36) u39 39),Z2890,Z5209⟩,⟨⟨(R u114 (R u84 Z894 84) 114),Z6893,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,(R u121 Z2121 121),Z3351,(R (R (R (R Z5453 u36 36) u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5836 u63 63) u127 127),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1206,(R Z2423 u39 39),Z3762⟩,⟨⟨(R Z517 u3 3),Z6212,(R Z517 u3 3),(R Z517 u3 3)⟩,(R u62 Z1513 62),Z2665,Z4865⟩,⟨⟨(R Z699 u94 94),Z6576,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1922 u69 69) u117 117),(R u121 Z2954 121),(R (R (R (R Z5257 u36 36) u63 63) u100 100) u127 127)⟩,⟨⟨(R Z943 u3 3),Z6933,(R Z943 u3 3),(R Z943 u3 3)⟩,Z2194,Z3422,(R (R Z5588 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5976,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1282 u93 93),Z2487,Z3831⟩,⟨⟨(R u28 Z554 28),Z6284,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u28 Z1612 28),(R u53 Z2722 53),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z769,Z6680,Z769,Z769⟩,Z1973,(R u57 Z3022 57),Z5319⟩,⟨⟨(R (R u84 Z1017 84) u92 92),Z7106,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,Z2241,Z3498,(R (R Z5653 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5663 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,Z7154,Z1023,Z1023⟩,Z2248,Z3506⟩,⟨⟨(R u7 Z342 7),Z6004,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2501 u128 128),Z3860⟩,⟨⟨(R u28 Z563 28),Z6304,(R u28 Z563 28),(R u28 Z563 28)⟩,(R (R Z1653 u92 92) u94 94),(R u53 Z2738 53),Z4988⟩,⟨⟨Z797,Z6713,Z797,Z797⟩,(R u103 (R u71 Z2010 71) 103),(R u121 Z3048 121),(R (R Z5351 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5688 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1100,Z7289,Z1100,Z1100⟩,Z2287,Z3613⟩,⟨⟨Z452,Z6068,Z452,Z452⟩,(R Z1391 u92 92),(R (R u114 Z2612 114) u122 122),Z4748⟩,⟨⟨(R Z597 u92 92),Z6400,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1712,(R u126 Z2818 126),Z5193⟩,⟨⟨(R u65 Z851 65),Z6869,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u103 Z2058 103),Z3318,(R (R Z5431 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,Z5759,Z141,Z141⟩,⟨(R u7 Z1143 7),Z7683,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2384 126),Z3691⟩,⟨⟨Z485,Z6148,Z485,Z485⟩,(R u29 Z1455 29),Z2649,(R (R Z4826 u36 36) u100 100)⟩,⟨⟨Z654,Z6484,Z654,Z654⟩,Z1805,Z2910,(R (R Z5235 u36 36) u100 100)⟩,⟨⟨(R u84 Z904 84),Z6898,(R u84 Z904 84),(R u84 Z904 84)⟩,Z2136,Z3359,(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5890,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1223,(R u103 Z2432 103),Z3799⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z6232,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,(R u62 Z1520 62),(R (R Z2691 u20 20) u36 36),(R (R Z4903 u63 63) u127 127)⟩,⟨⟨(R u7 Z707 7),Z6600,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1931,(R u121 Z2959 121),Z5266⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z6958,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,Z2207,Z3454,(R (R (R (R Z5597 u36 36) u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5669 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z7176,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,Z2255,Z3547⟩,⟨⟨(R u1 Z389 1),Z6020,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1341,(R u57 (R u53 Z2518 53) 57),Z3866⟩,⟨⟨Z574,Z6328,Z574,Z574⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2772,(R (R Z4999 u36 36) u100 100)⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z6723,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,(R u103 (R u71 Z2018 71) 103),Z3071,(R (R Z5356 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5699 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,Z7510,Z1108,Z1108⟩,(R Z2293 u100 100),Z3644⟩,⟨⟨Z469,Z6088,Z469,Z469⟩,(R u28 Z1398 28),Z2620,Z4773⟩,⟨⟨(R u29 Z605 29),Z6424,(R u29 Z605 29),(R u29 Z605 29)⟩,(R u114 Z1746 114),(R u103 Z2857 103),Z5198⟩,⟨⟨Z859,Z6885,Z859,Z859⟩,(R u57 Z2086 57),Z3322,(R (R Z5443 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z5794,(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,(R u7 Z1149 7),(R u126 Z2391 126),Z3713⟩,⟨⟨Z489,Z6176,Z489,Z489⟩,(R u29 Z1464 29),Z2658,(R (R Z4842 u36 36) u100 100)⟩,⟨⟨(R Z678 u46 46),Z6508,(R Z678 u46 46),(R Z678 u46 46)⟩,Z1876,(R Z2926 u128 128),Z5245⟩,⟨⟨(R u114 Z909 114),Z6903,(R u114 Z909 114),(R u114 Z909 114)⟩,(R Z2162 u46 46),Z3378,(R (R Z5480 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5930,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 (R u29 Z1242 29) 57),Z2459,Z3821⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z6248,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),Z2697,(R (R Z4925 u36 36) u100 100)⟩,⟨⟨(R u7 Z716 7),Z6644,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1950 u46 46),(R u121 Z2963 121),Z5287⟩,⟨⟨(R u84 Z1002 84),Z6988,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2224,Z3471,Z5622⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5673 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z7226,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,Z2271,Z3570⟩,⟨⟨(R u65 Z421 65),Z6032,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1352,(R u121 Z2547 121),Z3875⟩,⟨⟨Z581,Z6352,Z581,Z581⟩,(R u1 Z1672 1),(R u62 Z2786 62),Z5007⟩,⟨⟨(R u1 Z814 1),Z6749,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u103 (R u71 Z2023 71) 103),(R (R (R Z3120 u92 92) u122 122) u128 128),Z5379⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5707 u36 36) u63 63) u100 100) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1126 u94 94),Z7563,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2313,Z3651⟩,⟨⟨Z476,Z6108,Z476,Z476⟩,(R u28 Z1406 28),Z2626,(R (R Z4787 u36 36) u100 100)⟩,⟨⟨(R u29 Z618 29),Z6440,(R u29 Z618 29),(R u29 Z618 29)⟩,(R Z1760 u100 100),Z2884,Z5205⟩,⟨⟨(R (R Z888 u20 20) u50 50),Z6889,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,(R u121 Z2115 121),Z3328,(R (R Z5449 u36 36) u100 100)⟩⟩,⟨⟨⟨Z247,(R (R Z5815 u63 63) u127 127),Z247,Z247⟩,(R Z1203 u20 20),Z2402,Z3752⟩,⟨⟨Z503,Z6192,Z503,Z503⟩,(R u62 (R u29 Z1507 29) 62),Z2662,(R (R (R (R Z4848 u36 36) u63 63) u100 100) u127 127)⟩,⟨⟨Z689,Z6524,Z689,Z689⟩,(R u103 Z1898 103),(R u57 Z2940 57),(R (R Z5251 u36 36) u100 100)⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6915,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R Z2187 u122 122),Z3386,(R (R Z5502 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z5964,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u121 Z1271 121),(R (R Z2475 u46 46) u64 64),Z3828⟩,⟨⟨(R u28 Z549 28),Z6268,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u28 Z1607 28),(R u114 (R u84 Z2705 84) 114),Z4939⟩,⟨⟨(R u7 Z723 7),Z6664,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1968,(R u62 (R u57 Z2972 57) 62),Z5310⟩,⟨⟨(R u84 Z1009 84),Z7033,(R u84 Z1009 84),(R u84 Z1009 84)⟩,Z2238,Z3488,(R (R Z5646 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5680 u36 36) u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1081,Z7267,Z1081,Z1081⟩,Z2278,Z3585⟩,⟨⟨(R u65 Z428 65),Z6048,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1384,(R (R u114 Z2607 114) u122 122),Z3879⟩,⟨⟨Z590,Z6376,Z590,Z590⟩,(R u65 Z1694 65),(R u126 Z2812 126),Z5031⟩,⟨⟨(R u1 Z827 1),Z6789,(R u1 Z827 1),(R u1 Z827 1)⟩,(R (R Z2052 u36 36) u39 39),(R u126 Z3197 126),(R (R Z5389 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5730,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z7604,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2346,Z3675⟩,⟨⟨Z481,Z6124,Z481,Z481⟩,(R u28 (R Z1415 u20 20) 28),Z2632,Z4802⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6460,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R (R (R Z1790 u3 3) u36 36) u39 39),Z2897,(R (R Z5210 u36 36) u100 100)⟩,⟨⟨(R u114 Z897 114),Z6894,(R u114 Z897 114),(R u114 Z897 114)⟩,(R u121 Z2123 121),Z3352,Z5455⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5846 u63 63) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1207 u20 20),(R (R Z2426 u39 39) u63 63),Z3763⟩,⟨⟨(R Z518 u3 3),Z6216,(R Z518 u3 3),(R Z518 u3 3)⟩,(R u62 Z1515 62),Z2666,(R (R Z4867 u63 63) u127 127)⟩,⟨⟨(R Z701 u94 94),Z6580,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1924,(R u121 Z2955 121),Z5258⟩,⟨⟨(R u84 Z945 84),Z6946,(R u84 Z945 84),(R u84 Z945 84)⟩,Z2196,Z3425,(R (R Z5589 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5980,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1288,Z2489,Z3833⟩,⟨⟨Z555,Z6288,Z555,Z555⟩,Z1614,(R u53 Z2723 53),(R (R Z4954 u36 36) u100 100)⟩,⟨⟨Z779,Z6684,Z779,Z779⟩,Z1974,(R u57 Z3032 57),(R (R Z5326 u63 63) u127 127)⟩,⟨⟨(R (R u84 Z1018 84) u92 92),Z7114,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,Z2242,Z3500,(R (R Z5654 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5664 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1027 53),Z7158,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2249,Z3531⟩,⟨⟨(R u7 Z343 7),Z6008,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2503 u128 128),Z3861⟩,⟨⟨(R u28 Z565 28),Z6308,(R u28 Z565 28),(R u28 Z565 28)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R u53 Z2740 53) u61 61),(R (R Z4992 u36 36) u100 100)⟩,⟨⟨Z800,Z6714,Z800,Z800⟩,(R u103 (R u71 Z2012 71) 103),(R u121 Z3058 121),(R (R Z5352 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5690 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1102,Z7393,Z1102,Z1102⟩,(R Z2289 u100 100),Z3620⟩,⟨⟨Z453,Z6076,Z453,Z453⟩,Z1393,Z2613,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R Z598 u92 92),Z6404,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1735 u36 36) u50 50),Z2825,Z5195⟩,⟨⟨(R u65 Z853 65),Z6877,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u103 Z2064 103),Z3319,Z5432⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z5766,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u7 Z1145 7),Z7794,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2386 126),Z3696⟩,⟨⟨Z486,Z6152,Z486,Z486⟩,(R u29 Z1458 29),Z2652,(R (R Z4838 u36 36) u100 100)⟩,⟨⟨Z657,Z6488,Z657,Z657⟩,(R u103 Z1808 103),Z2911,Z5236⟩,⟨⟨(R u114 (R u84 Z905 84) 114),Z6899,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,(R Z2157 u46 46),Z3372,Z5470⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5906,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,(R u84 Z1226 84),(R u103 Z2438 103),Z3800⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z6236,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,Z1553,(R (R (R Z2692 u20 20) u36 36) u50 50),Z4921⟩,⟨⟨(R u7 Z710 7),Z6628,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1937,(R u121 Z2960 121),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R u84 Z997 84),Z6978,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2217,Z3458,Z5614⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5670 u36 36) u100 100),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z7198,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,Z2258,Z3550⟩,⟨⟨(R u1 Z398 1),Z6024,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1346 28),(R u121 (R u114 Z2535 114) 121),Z3868⟩,⟨⟨Z576,Z6332,Z576,Z576⟩,Z1659,(R u62 (R u53 Z2774 53) 62),(R (R Z5000 u36 36) u100 100)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z6725,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,(R u103 (R u71 Z2019 71) 103),(R u28 Z3091 28),(R (R Z5361 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5701 u36 36) u63 63) u100 100) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z7518,Z1114,Z1114⟩,(R Z2294 u100 100),Z3645⟩,⟨⟨Z470,Z6092,Z470,Z470⟩,(R u28 Z1400 28),Z2621,Z4774⟩,⟨⟨Z606,Z6428,Z606,Z606⟩,(R u114 Z1755 114),(R (R (R Z2873 u87 87) u117 117) u127 127),Z5200⟩,⟨⟨Z864,Z6886,Z864,Z864⟩,(R u57 Z2089 57),Z3324,(R (R Z5444 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),(R (R Z5795 u63 63) u127 127),(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,Z1182,(R u126 Z2393 126),Z3715⟩,⟨⟨Z490,Z6180,Z490,Z490⟩,(R (R u29 Z1469 29) u61 61),Z2659,(R (R Z4844 u36 36) u100 100)⟩,⟨⟨Z679,Z6512,Z679,Z679⟩,(R u53 Z1879 53),(R Z2928 u128 128),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨(R u114 Z910 114),Z6909,(R u114 Z910 114),(R u114 Z910 114)⟩,Z2177,Z3382,Z5483⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5942,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 (R u29 Z1248 29) 57),Z2461,Z3823⟩,⟨⟨Z546,Z6252,Z546,Z546⟩,(R (R (R Z1604 u79 79) u87 87) u127 127),(R u84 Z2699 84),Z4926⟩,⟨⟨(R u7 Z719 7),Z6648,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1954,(R (R u121 Z2964 121) u122 122),Z5289⟩,⟨⟨(R u84 Z1003 84),Z6990,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z2233,Z3472,(R (R Z5624 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5677 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z7259,Z1076,Z1076⟩,Z2272,Z3581⟩,⟨⟨(R u65 Z422 65),Z6036,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1358,(R u121 Z2548 121),Z3876⟩,⟨⟨Z583,Z6356,Z583,Z583⟩,(R u1 Z1675 1),(R u62 Z2787 62),Z5010⟩,⟨⟨(R u1 Z817 1),Z6760,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u103 Z2024 103),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R Z5381 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5714,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1127 u94 94),Z7569,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R Z2316 u46 46) u61 61),Z3663⟩,⟨⟨Z478,Z6112,Z478,Z478⟩,(R u28 Z1407 28),Z2629,Z4791⟩,⟨⟨(R Z621 u5 5),Z6444,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1765,Z2885,Z5206⟩,⟨⟨(R u84 Z891 84),Z6890,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u121 Z2117 121),Z3335,(R (R Z5451 u36 36) u100 100)⟩⟩,⟨⟨⟨Z267,Z5829,Z267,Z267⟩,(R Z1204 u20 20),Z2405,Z3754⟩,⟨⟨(R Z514 u3 3),Z6200,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u62 (R u29 Z1509 29) 62),Z2663,Z4856⟩,⟨⟨Z691,Z6528,Z691,Z691⟩,(R u103 Z1899 103),(R u57 Z2947 57),(R (R Z5253 u36 36) u100 100)⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z6918,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,(R Z2188 u122 122),Z3388,(R (R Z5507 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5968,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z1276 121),(R (R Z2480 u46 46) u64 64),Z3829⟩,⟨⟨Z551,Z6272,Z551,Z551⟩,Z1608,(R u114 (R u84 Z2707 84) 114),(R (R Z4940 u36 36) u100 100)⟩,⟨⟨(R u7 Z725 7),Z6668,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1971,(R u57 Z3020 57),(R (R Z5311 u63 63) u127 127)⟩,⟨⟨(R u84 Z1012 84),Z7064,(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z2239,Z3489,(R (R Z5651 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5682 u36 36) u100 100),Z35,Z35⟩,⟨Z1082,Z7278,Z1082,Z1082⟩,Z2280,Z3589⟩,⟨⟨(R u65 Z430 65),Z6052,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1387,(R (R u114 Z2608 114) u122 122),Z3881⟩,⟨⟨(R Z593 u92 92),Z6380,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u65 Z1695 65),(R u126 Z2813 126),Z5048⟩,⟨⟨(R u65 Z840 65),Z6853,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2053 u36 36) u39 39),(R u126 Z3198 126),(R (R Z5411 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5731 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),Z7628,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2347,Z3677⟩,⟨⟨Z482,Z6128,Z482,Z482⟩,(R u28 (R Z1420 u20 20) 28),Z2633,Z4805⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z6468,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,(R (R Z1791 u3 3) u39 39),(R Z2899 u64 64),Z5212⟩,⟨⟨(R u114 Z899 114),Z6895,(R u114 Z899 114),(R u114 Z899 114)⟩,(R u121 Z2125 121),Z3353,Z5456⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z5867 u63 63) u127 127),(R Z271 u5 5),(R Z271 u5 5)⟩,(R Z1208 u20 20),(R (R Z2427 u39 39) u63 63),Z3789⟩,⟨⟨(R Z519 u3 3),Z6220,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u62 Z1516 62),Z2671,Z4878⟩,⟨⟨(R Z702 u94 94),Z6584,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1925,(R u121 Z2956 121),Z5260⟩,⟨⟨(R u84 Z947 84),Z6947,(R u84 Z947 84),(R u84 Z947 84)⟩,Z2198,Z3427,(R (R Z5591 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5984,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u28 Z1302 28),Z2493,Z3839⟩,⟨⟨(R u28 Z556 28),Z6292,(R u28 Z556 28),(R u28 Z556 28)⟩,(R u28 Z1618 28),(R u53 Z2729 53),Z4957⟩,⟨⟨Z782,Z6688,Z782,Z782⟩,Z1975,(R u57 Z3033 57),(R (R Z5340 u36 36) u100 100)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z7124,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,Z2243,Z3501,(R (R Z5658 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5665 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 (R u29 Z1032 29) 53),Z7159,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,Z2252,Z3545⟩,⟨⟨(R u7 Z344 7),Z6012,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1339 u94 94) u122 122),(R Z2504 u128 128),Z3862⟩,⟨⟨(R u28 Z566 28),Z6316,(R u28 Z566 28),(R u28 Z566 28)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R u53 Z2741 53) u61 61),(R (R Z4993 u36 36) u100 100)⟩,⟨⟨Z803,Z6715,Z803,Z803⟩,(R u103 (R u71 Z2013 71) 103),(R u121 Z3059 121),(R (R Z5353 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5691 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,Z7484,Z1103,Z1103⟩,(R Z2290 u100 100),Z3633⟩,⟨⟨Z456,Z6080,Z456,Z456⟩,(R u28 Z1395 28),Z2616,Z4768⟩,⟨⟨Z599,Z6408,Z599,Z599⟩,Z1743,(R u53 Z2826 53),(R (R Z5196 u36 36) u100 100)⟩,⟨⟨(R u65 Z854 65),Z6880,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2070,Z3320,Z5433⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z5782 u63 63) u127 127),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R u7 Z1146 7),Z7814,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2388 126),Z3708⟩,⟨⟨Z487,Z6168,Z487,Z487⟩,(R u29 Z1459 29),Z2655,(R (R Z4839 u36 36) u100 100)⟩,⟨⟨Z663,Z6492,Z663,Z663⟩,(R (R Z1815 u67 67) u100 100),Z2917,Z5239⟩,⟨⟨(R u114 (R u84 Z906 84) 114),Z6900,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,(R Z2159 u46 46),Z3373,Z5473⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5910,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,(R (R Z1232 u72 72) u87 87),(R (R Z2450 u79 79) u127 127),Z3805⟩,⟨⟨(R Z543 u67 67),Z6240,(R Z543 u67 67),(R Z543 u67 67)⟩,(R u29 Z1554 29),(R u114 Z2693 114),Z4922⟩,⟨⟨(R u7 Z713 7),Z6632,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1948 u46 46),(R u121 Z2961 121),Z5274⟩,⟨⟨(R u84 Z999 84),Z6980,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2222,Z3469,(R (R Z5616 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5671 u36 36) u63 63) u100 100) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z7215,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,Z2261,Z3551⟩,⟨⟨(R u65 Z415 65),Z6028,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u28 Z1347 28),(R u121 (R u114 Z2541 114) 121),Z3873⟩,⟨⟨Z577,Z6340,Z577,Z577⟩,(R u1 Z1663 1),(R u62 (R u53 Z2780 53) 62),(R (R (R (R Z5001 u36 36) u63 63) u100 100) u127 127)⟩,⟨⟨(R (R Z809 u72 72) u79 79),Z6726,(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,(R u103 (R u71 Z2021 71) 103),(R Z3092 u64 64),(R (R (R (R Z5362 u36 36) u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5705 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,Z7520,Z1118,Z1118⟩,Z2308,Z3647⟩,⟨⟨Z472,Z6100,Z472,Z472⟩,(R u28 Z1401 28),Z2623,Z4776⟩,⟨⟨(R u29 Z609 29),Z6432,(R u29 Z609 29),(R u29 Z609 29)⟩,(R u114 Z1757 114),Z2878,Z5201⟩,⟨⟨(R Z885 u20 20),Z6887,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u57 Z2095 57),Z3325,(R (R Z5445 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5801 u63 63) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1197,(R u126 Z2394 126),Z3733⟩,⟨⟨Z491,Z6184,Z491,Z491⟩,(R (R u29 Z1470 29) u61 61),Z2660,(R (R Z4846 u36 36) u100 100)⟩,⟨⟨Z680,Z6516,Z680,Z680⟩,(R u53 Z1888 53),(R Z2929 u128 128),(R (R Z5248 u36 36) u100 100)⟩,⟨⟨Z917,Z6911,Z917,Z917⟩,(R Z2183 u122 122),Z3384,(R (R Z5487 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5956,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u121 Z1265 121),Z2463,Z3824⟩,⟨⟨Z547,Z6260,Z547,Z547⟩,(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R u84 Z2701 84),Z4927⟩,⟨⟨(R u7 Z720 7),Z6652,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1957,(R u62 (R u57 Z2966 57) 62),Z5290⟩,⟨⟨(R u84 Z1006 84),Z7006,(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z2236,Z3473,Z5625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5678 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,Z7264,Z1077,Z1077⟩,Z2274,Z3582⟩,⟨⟨(R u65 Z424 65),Z6040,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1359,(R u114 Z2598 114),Z3877⟩,⟨⟨Z585,Z6360,Z585,Z585⟩,(R u65 Z1689 65),(R u62 Z2792 62),Z5018⟩,⟨⟨(R u1 Z819 1),Z6764,(R u1 Z819 1),(R u1 Z819 1)⟩,Z2030,(R u126 (R u121 Z3156 121) 126),Z5385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5717,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1128 u94 94),Z7574,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2342,Z3668⟩,⟨⟨Z479,Z6116,Z479,Z479⟩,(R u28 Z1410 28),Z2630,Z4796⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z6448,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,(R (R (R Z1787 u3 3) u36 36) u39 39),Z2888,(R (R Z5207 u63 63) u127 127)⟩,⟨⟨(R u84 Z892 84),Z6892,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u121 Z2119 121),Z3337,(R (R Z5452 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5831 u63 63) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1205 u20 20),Z2408,Z3756⟩,⟨⟨(R Z515 u3 3),Z6208,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u62 (R u29 Z1510 29) 62),Z2664,(R (R Z4858 u63 63) u127 127)⟩,⟨⟨Z693,Z6532,Z693,Z693⟩,(R u103 Z1908 103),(R (R u57 Z2948 57) u61 61),(R (R Z5255 u36 36) u100 100)⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6932,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,Z2189,Z3390,(R (R Z5508 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5972,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u121 Z1277 121),Z2484,Z3830⟩,⟨⟨(R u28 Z552 28),Z6276,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u28 Z1611 28),(R u84 Z2710 84),Z4949⟩,⟨⟨Z758,Z6672,Z758,Z758⟩,Z1972,(R u57 Z3021 57),(R (R Z5315 u36 36) u100 100)⟩,⟨⟨(R u84 Z1015 84),Z7091,(R u84 Z1015 84),(R u84 Z1015 84)⟩,Z2240,Z3491,(R (R Z5652 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5684 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,Z7283,Z1088,Z1088⟩,Z2281,Z3591⟩,⟨⟨Z436,Z6056,Z436,Z436⟩,(R Z1389 u92 92),(R (R u114 Z2610 114) u122 122),Z4734⟩,⟨⟨(R Z595 u92 92),Z6384,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u65 Z1698 65),(R u126 (R u114 Z2815 114) 126),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),Z6857,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2054 u39 39),(R u126 Z3207 126),(R (R Z5416 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5746 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),Z7639,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2377 126),Z3689⟩,⟨⟨Z483,Z6136,Z483,Z483⟩,(R u29 Z1449 29),Z2635,Z4811⟩,⟨⟨Z652,Z6472,Z652,Z652⟩,(R u103 Z1802 103),(R Z2900 u64 64),Z5213⟩,⟨⟨(R u84 Z901 84),Z6896,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u121 Z2126 121),Z3355,Z5459⟩⟩,⟨⟨⟨Z292,(R (R Z5868 u63 63) u127 127),Z292,Z292⟩,(R u84 Z1219 84),Z2428,Z3793⟩,⟨⟨Z529,Z6224,Z529,Z529⟩,(R u62 Z1518 62),(R (R (R Z2689 u20 20) u36 36) u50 50),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨(R Z703 u94 94),Z6592,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1927,(R u121 Z2957 121),Z5261⟩,⟨⟨(R u84 Z952 84),Z6955,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2200,Z3428,(R (R Z5593 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5988,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1313,Z2495,Z3854⟩,⟨⟨Z557,Z6296,Z557,Z557⟩,(R u28 Z1623 28),(R u53 Z2732 53),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z783,Z6704,Z783,Z783⟩,Z1976,(R u121 Z3046 121),Z5344⟩,⟨⟨(R (R u84 Z1021 84) u92 92),Z7146,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,Z2245,Z3503,(R (R Z5660 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21589 ok21589)
