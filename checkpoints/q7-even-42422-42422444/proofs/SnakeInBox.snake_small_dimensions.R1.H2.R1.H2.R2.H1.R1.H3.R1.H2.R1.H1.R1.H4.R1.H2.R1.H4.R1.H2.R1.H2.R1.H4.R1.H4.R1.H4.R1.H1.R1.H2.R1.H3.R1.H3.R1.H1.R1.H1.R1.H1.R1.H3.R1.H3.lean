import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s39342 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506491) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 8633850937998068514856) (lf 6644097059) (lf 6644097059)) (node (lf 15235326147) (lf 9150666026733141884986) (lf 15235326147) (lf 15235326147)) (node (lf 15101304993) (lf 1130534361910591562) (lf 15101304993) (lf 15101304993))) (node (node (lf 95118293049477) (lf 3342703) (lf 95118293049477) (lf 95118293049477)) (node (lf 26940786647049) (lf 8043591158634331406380) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 125358687682646) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129454227497) (lf 7010555469509138186272) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 99516071190661) (lf 6863008534118911098904) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449485359) (lf 100067638165556) (lf 7449485359) (lf 7449485359)) (node (lf 5704933395) (lf 1130488177992351752) (lf 5704933395) (lf 5704933395)) (node (lf 16175177905) (lf 1071975465952804952) (lf 16175177905) (lf 16175177905))) (node (node (lf 981886983952629915) (lf 7822194192156302082076) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 991287) (lf 8412670160794827784246) (lf 991287) (lf 991287)) (node (lf 123709622509721) (lf 1130525562998865952) (lf 123709622509721) (lf 123709622509721)) (lf 2056413))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 7896026211044618059816) (lf 125905424130211) (lf 125905424130211)) (node (lf 125907840311491) (lf 125358016593996) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442787) (lf 8191147077034557440008) (lf 15772442787) (lf 15772442787))) (node (node (lf 81605370723245044590002182) (lf 3391869) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768366002312) (lf 8043618180232095678508) (lf 96768366002312) (lf 96768366002312)) (node (lf 1495237412451287052) (lf 9150621008329054142554) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411962059) (lf 792723701350400036) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14429708441) (lf 7896161310237346398232) (lf 14429708441) (lf 14429708441)) (node (lf 16040583343) (lf 8412670159695316156468) (lf 16040583343) (lf 16040583343)) (node (lf 12544308436063486623764) (lf 1130488178260787212) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2007251)) (node (node (lf 121506840682645) (lf 8855247889082935050268) (lf 121506840682645) (lf 121506840682645)) (node (lf 94905178124558541550665770) (lf 119858981978166) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909840411) (lf 1130511269750145062) (lf 52232909840411) (lf 52232909840411)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 9150539916047970631720) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736550504384708614) (lf 8486484175180238897236) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61029942616163) (lf 666609717644263436) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 10805715085) (lf 8486204919017992585240) (lf 10805715085) (lf 10805715085)) (node (lf 837765199746654370) (lf 8265105209906579554348) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6375989319) (lf 9150639026026098540640) (lf 6375989319) (lf 6375989319)) (node (lf 15906676941) (lf 891803992664358950) (lf 15906676941) (lf 15906676941))) (node (node (lf 48930482233353) (lf 119856968712216) (lf 48930482233353) (lf 48930482233353)) (node (lf 797232803100295312) (lf 8412724202890844700724) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775721031) (lf 137998105378828) (lf 52232775721031) (lf 52232775721031)) (lf 2023543)) (node (node (lf 12819112095) (lf 9150422815860589019164) (lf 12819112095) (lf 12819112095)) (node (lf 4094074909) (lf 128655075131446) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 1071950177655177258) (lf 14832853205) (lf 14832853205)) (lf 3277083))) (node (node (node (lf 11342585993) (lf 3506533) (lf 11342585993) (lf 11342585993)) (node (lf 819750800968704162) (lf 8855464068462118993960) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1777861) (lf 8855491114249139077204) (lf 1777861) (lf 1777861)) (node (lf 135805726941351) (lf 8191210134026410508308) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1728659) (lf 7822194189957278826520) (lf 1728659) (lf 1728659)) (node (lf 11068316686594672459788) (lf 126455380754476) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1974479) (lf 128658296356966) (lf 1974479) (lf 1974479)) (node (lf 1080995317913796814) (lf 7969903263730184568880) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 50031738724379) (lf 128653061865496) (lf 50031738724379) (lf 50031738724379)) (node (lf 16376045716) (lf 9150666023434607001652) (lf 16376045716) (lf 16376045716)) (node (lf 53332287348821) (lf 1130507970409906202) (lf 53332287348821) (lf 53332287348821)) (lf 13872496543863466164312)) (node (node (lf 123705863954589) (lf 8855464061865049227292) (lf 123705863954589) (lf 123705863954589)) (node (lf 516145) (lf 8486484160886587736122) (lf 516145) (lf 516145)) (node (lf 123710025195679) (lf 1130522266477199422) (lf 123710025195679) (lf 123710025195679)) (lf 3162411)))) (node (node (node (node (lf 548875) (lf 3350935) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 6715425583125804515368) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 9150539935839179931724) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 122054045925470) (lf 1859683) (lf 1859683))) (node (node (lf 918820095555379332) (lf 3482023) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288670217) (lf 8633886968994110799916) (lf 3288670217) (lf 3288670217)) (node (lf 120410416439491) (lf 9150639020528540401750) (lf 120410416439491) (lf 120410416439491)) (node (lf 13282196222757368004648) (lf 792721502327144480) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 117108525670533) (lf 8412535036313332006936) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228243495) (lf 9150422829054728552500) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 1130500272620437512) (lf 14295916739) (lf 14295916739)) (lf 1007735)) (node (node (lf 18143888236565) (lf 8633850931400998748188) (lf 18143888236565) (lf 18143888236565)) (node (lf 991285) (lf 116560447045686) (lf 991285) (lf 991285)) (node (lf 123709622493337) (lf 1130494776941264932) (lf 123709622493337) (lf 123709622493337)) (lf 1941725))) (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (node (lf 99517413531813) (lf 8633895973994342301736) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758931077) (lf 126457528238156) (lf 13758931077) (lf 13758931077)) (node (lf 57731139018789) (lf 5682263784414951669772) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1433759) (lf 3506557) (lf 1433759) (lf 1433759)) (node (lf 90067113590792198824411146) (lf 8855274919476792344620) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 128657491050586) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234498250) (lf 8781623046772594769956) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14429905055) (lf 8855392002071987912728) (lf 14429905055) (lf 14429905055)) (node (lf 62125695672361) (lf 9150539922645040398388) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510599237843) (lf 738667312957390860) (lf 121510599237843) (lf 121510599237843)) (lf 2056419)) (node (node (lf 990879889489084556) (lf 7822239228152575868956) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 137451705688234) (lf 8855446061760190873654) (lf 137451705688234) (lf 137451705688234)) (node (lf 12765696388194831515674) (lf 1130525563401519142) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260681))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 8412679160297501147176) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430036163) (lf 8486511196778003169364) (lf 14430036163) (lf 14430036163)) (node (lf 65427989127207) (lf 7969714092754625363980) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 11879456905) (lf 6641584554839210524696) (lf 11879456905) (lf 11879456905)) (node (lf 1053944579064422562) (lf 8412697176895033917484) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695943) (lf 136354475212896) (lf 1695943) (lf 1695943)) (node (lf 1957999) (lf 7305766430581369323562) (lf 1957999) (lf 1957999))) (node (node (lf 10268876937) (lf 8855446045267516456984) (lf 10268876937) (lf 10268876937)) (node (lf 1080961229026295952) (lf 9150593965840568942644) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12618104419557713788998) (lf 1130491477332590612) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 7986798679)) (node (node (lf 14966579355) (lf 8412670146501176623132) (lf 14966579355) (lf 14966579355)) (node (lf 4228341807) (lf 8043699252721969889338) (lf 4228341807) (lf 4228341807)) (node (lf 15101305037) (lf 1130514568956166192) (lf 15101305037) (lf 15101305037)) (lf 3440925))) (node (node (node (lf 221195) (lf 3309929) (lf 221195) (lf 221195)) (node (lf 1035927981531652258) (lf 9150620980841263448104) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118760544960648) (lf 131955623329876) (lf 118760544960648) (lf 118760544960648)) (node (lf 1108016365720846502) (lf 7969714100451206758426) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 46731190542357) (lf 8855211858086892765208) (lf 46731190542357) (lf 46731190542357)) (node (lf 130303739125925) (lf 131952938975276) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679505) (lf 9150666053121420951658) (lf 1679505) (lf 1679505)) (node (lf 1076488969238724782) (lf 1071953475720249392) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85232590957989897477251082) (lf 6346436651858344083484) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228309031) (lf 8855274924974350483510) (lf 4228309031) (lf 4228309031)) (node (lf 53332287348761) (lf 1130522264061280282) (lf 53332287348761) (lf 53332287348761)) (lf 136905708437720)) (node (node (lf 123705863938193) (lf 9150620974244193681436) (lf 123705863938193) (lf 123705863938193)) (node (lf 499745) (lf 9150593969139103825978) (lf 499745) (lf 499745)) (node (lf 1008928926708908190) (lf 1130514570298343492) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8412526037910170271784) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 9150566957436944203852) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 138004682096744) (lf 15504023779) (lf 15504023779))) (node (node (lf 139275) (lf 3408249) (lf 139275) (lf 139275)) (node (lf 97318121824421) (lf 6863008545114027376684) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053955576194228418) (lf 136353804124246) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 61030076801067) (lf 8191210140623480274976) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 7822122132367603810436) (lf 100065759117336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 8265060178308352278580) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 1130522262853320712) (lf 14430134419) (lf 14430134419)) (lf 1007699)) (node (node (lf 10478020867438799962132) (lf 6715425576528734748700) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 991257) (lf 8486466144289054965814) (lf 991257) (lf 991257)) (node (lf 16711950553) (lf 1130512369127571492) (lf 16711950553) (lf 16711950553)) (lf 17248952545))) (node (node (node (lf 10000343173) (lf 3490125) (lf 10000343173) (lf 10000343173)) (node (lf 125906229469349) (lf 8486340035802906968104) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377247941) (lf 131955086458956) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604255219358924836) (lf 6272559594774731063308) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 1187857) (lf 1080956277062172683) (lf 1187857) (lf 1187857)) (node (lf 96218878664867) (lf 9150503889449974857772) (lf 96218878664867) (lf 96218878664867)) (node (lf 13758931085) (lf 8486529217773582450784) (lf 13758931085) (lf 13758931085)) (node (lf 9224444022773874507946) (lf 7969786164642314584102) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 117659959279768) (lf 8412679151501408124952) (lf 117659959279768) (lf 117659959279768)) (node (lf 91882494582086001678942224) (lf 8634040095779488186420) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307415701) (lf 1130500272888872972) (lf 119311307415701) (lf 119311307415701)) (lf 991349)) (node (node (lf 2214846491) (lf 8855256896282189807644) (lf 2214846491) (lf 2214846491)) (node (lf 499771) (lf 8634103147273783115830) (lf 499771) (lf 499771)) (node (lf 122610245001371) (lf 855777395541000234) (lf 122610245001371) (lf 122610245001371)) (lf 3244301))) (node (node (node (lf 9740061023700435124228) (lf 3408225) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120685952352403462) (lf 8486484150990983086120) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044291) (lf 8486529211176512684116) (lf 127008023044291) (lf 127008023044291)) (node (lf 65428391780391) (lf 7969849200743446724620) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1450129) (lf 8264898033328603856920) (lf 1450129) (lf 1450129)) (node (lf 26941055131661) (lf 9150593961442522431532) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 126459138850916) (lf 14966972619) (lf 14966972619)) (node (lf 13503516619794991923246) (lf 8781505956480817807402) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14563877001) (lf 8855464059666025971736) (lf 14563877001) (lf 14563877001)) (node (lf 3959873587) (lf 8855464075059188760628) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 1130514567077117972) (lf 135804250415303) (lf 135804250415303)) (lf 16712130775)) (node (node (lf 1318945) (lf 116558702215196) (lf 1318945) (lf 1318945)) (node (lf 105015911309471) (lf 112162668904506) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832738461) (lf 1130525564072607792) (lf 14832738461) (lf 14832738461)) (lf 3178789))) (node (node (node (lf 24740957921293) (lf 3441003) (lf 24740957921293) (lf 24740957921293)) (node (lf 57727112241189) (lf 9150666016837537234984) (lf 57727112241189) (lf 57727112241189)) (node (lf 50032947060803) (lf 119861129461846) (lf 50032947060803) (lf 50032947060803)) (node (lf 9076870067985174806694) (lf 792718203792261146) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 99516071190675) (lf 7822230218754297856024) (lf 99516071190675) (lf 99516071190675)) (node (lf 1062946280693907620) (lf 7896026217641687826484) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1974497) (lf 137998105485324) (lf 1974497) (lf 1974497)) (node (lf 1657386792662138928) (lf 891817186803892286) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 102814874558611) (lf 8633832917002489233436) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505322663) (lf 7896125297933001785398) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865689) (lf 1130493677161185312) (lf 66526426865689) (lf 66526426865689)) (lf 1007707)) (node (node (lf 1008894837821505688) (lf 9150666010240467468316) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4765294659) (lf 125356808634426) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 1130534361507938372) (lf 53332690018337) (lf 53332690018337)) (lf 3522861)))) (node (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 9150395800859894513704) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758931139) (lf 123158993305676) (lf 13758931139) (lf 13758931139)) (node (lf 15772475619) (lf 6494001586253917896712) (lf 15772475619) (lf 15772475619))) (node (node (lf 647185) (lf 3506553) (lf 647185) (lf 647185)) (node (lf 792726454291169416) (lf 9150404810258172526636) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1679437) (lf 123159932829786) (lf 1679437) (lf 1679437)) (node (lf 13355992209000575549482) (lf 8781650066171335786528) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 7822230220957885309060) (lf 8265060162915189489688) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226795) (lf 9150503893848021368884) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 666609718516678668) (lf 1744981) (lf 1744981)) (lf 679987)) (node (node (lf 88521223397525) (lf 8264952078723155656732) (lf 88521223397525) (lf 88521223397525)) (node (lf 33539064422427) (lf 8265123229802647207990) (lf 33539064422427) (lf 33539064422427)) (node (lf 9150593986187843240088) (lf 1130534359360454692) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 3473749) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 112161460944936) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 8486466160781729382484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099004218327990436) (lf 7305577262904345001996) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 2214731785) (lf 1080992560946429959) (lf 2214731785) (lf 2214731785)) (node (lf 129205167038635) (lf 8412670155297269645356) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 125359358771296) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 7305766428382346068006) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214797333) (lf 117657945423896) (lf 2214797333) (lf 2214797333)) (node (lf 97318390276241) (lf 8265123228703135580212) (lf 97318390276241) (lf 97318390276241)) (node (lf 9002984002601856041108) (lf 1130512367516958732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2040053)) (node (node (lf 6375596059) (lf 8043618171436002656284) (lf 6375596059) (lf 6375596059)) (node (lf 499765) (lf 8855473083357955145782) (lf 499765) (lf 499765)) (node (lf 9224371956933029609626) (lf 1130514568553513002) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260687))) (node (node (node (lf 10268778629) (lf 3375461) (lf 10268778629) (lf 10268778629)) (node (lf 127005338443943) (lf 8634085125178692206632) (lf 127005338443943) (lf 127005338443943)) (node (lf 13356277897) (lf 8634112170965712289876) (lf 13356277897) (lf 13356277897)) (node (lf 131407143526599) (lf 1071933684510949388) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1220755) (lf 92369177608216) (lf 1220755) (lf 1220755)) (node (lf 26941055082509) (lf 9150611975841031946284) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 131956697071716) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058063) (lf 7305766433879904206896) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 972865490711117960) (lf 8855473066865280729112) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4094074901) (lf 9150620987438333214772) (lf 4094074901) (lf 4094074901)) (node (lf 16577716439) (lf 1130493676758532122) (lf 16577716439) (lf 16577716439)) (lf 16577650871)) (node (node (lf 6509830173) (lf 8412724189696705167388) (lf 6509830173) (lf 6509830173)) (node (lf 105015575691422) (lf 116560715481146) (lf 105015575691422) (lf 105015575691422)) (node (lf 12913153249393756454942) (lf 1130534360165761072) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227943))) (node (node (node (lf 81000834017446539126980612) (lf 3244399) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2751782921) (lf 6862999537914772619308) (lf 2751782921) (lf 2751782921)) (node (lf 99739700883462732043010058) (lf 123159664394326) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642343) (lf 7010510433512864399392) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117110136283283) (lf 8412526029114077249560) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 8486322028001467220020) (lf 1433647) (lf 1433647)) (node (lf 1080987069697327248) (lf 138001997799494) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 132507192107185) (lf 8781650082664010203198) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120409073901723) (lf 6641602571436743295004) (lf 120409073901723) (lf 120409073901723)) (node (lf 450613) (lf 9150503894947532996662) (lf 450613) (lf 450613)) (node (lf 136903762043093) (lf 1130507970812559392) (lf 136903762043093) (lf 136903762043093)) (lf 2056379)) (node (node (lf 1335331) (lf 6715389554328785485864) (lf 1335331) (lf 1335331)) (node (lf 6644359235) (lf 126456320278586) (lf 6644359235) (lf 6644359235)) (node (lf 193520556769312) (lf 138001997692998) (lf 193520556769312) (lf 193520556769312)) (lf 3424565))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 8855211866882985787432) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 131953878499386) (lf 13624729795) (lf 13624729795)) (node (lf 15101272225) (lf 1130525566756962392) (lf 15101272225) (lf 15101272225))) (node (node (lf 112710479093893) (lf 3408241) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727649128485) (lf 8264952087519248678956) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410282221763) (lf 8634112172065223917654) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500738601) (lf 7305703374689027883040) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117108257235077) (lf 7527091320773662916632) (lf 117108257235077) (lf 117108257235077)) (node (lf 3154468903) (lf 8043618184630142189620) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 1130491476527284232) (lf 6107619411) (lf 6107619411)) (node (lf 17248952497) (lf 1071978764487688286) (lf 17248952497) (lf 17248952497))) (node (node (lf 981886983818403986) (lf 7895981168451274506268) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120623129) (lf 8486457137089800208438) (lf 8120623129) (lf 8120623129)) (node (lf 16711885015) (lf 87969185464352) (lf 16711885015) (lf 16711885015)) (lf 2105581))) (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 99517413499043) (lf 8264961092519480180776) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182403) (lf 8634112166567665778764) (lf 125908377182403) (lf 125908377182403)) (node (lf 8634112179769926238370) (lf 792708308187611144) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (node (lf 96768365985928) (lf 8412553061706957799468) (lf 96768365985928) (lf 96768365985928)) (node (lf 182524098150412) (lf 126458467762266) (lf 182524098150412) (lf 182524098150412)) (node (lf 131407411962027) (lf 7969849213937586257956) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14429905049) (lf 8265096191712208519192) (lf 14429905049) (lf 14429905049)) (node (lf 8781505959783715651750) (lf 8486457135990288580660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974708232082422267924) (lf 720652914045222924) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2056439)) (node (node (lf 121506572181645) (lf 9150395794262824747036) (lf 121506572181645) (lf 121506572181645)) (node (lf 94905178124558541550665754) (lf 8412724203990356328502) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 50033349713947) (lf 1130512369261789222) (lf 50033349713947) (lf 50033349713947)) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 116559507521576) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736550504854511622) (lf 9150566961834990714964) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 57731273482279) (lf 8781316788803793485836) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 11879456909) (lf 8855139800492854706200) (lf 11879456909) (lf 11879456909)) (node (lf 1053937981860438178) (lf 9150548925446248644652) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 7449731143) (lf 128657893703776) (lf 7449731143) (lf 7449731143)) (node (lf 15906676909) (lf 972868785957175334) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972959257) (lf 8412724187497681911832) (lf 5972959257) (lf 5972959257)) (node (lf 1080961229026328744) (lf 8486511179185817124916) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232641470535) (lf 1130534357749841932) (lf 52232641470535) (lf 52232641470535)) (lf 8121147495)) (node (node (lf 14966595743) (lf 102265050841116) (lf 14966595743) (lf 14966595743)) (node (lf 4094009373) (lf 9150666024534118629430) (lf 4094009373) (lf 4094009373)) (node (lf 14832853197) (lf 1130534359763107882) (lf 14832853197) (lf 14832853197)) (lf 3293467))) (node (node (node (lf 11342651529) (lf 3539301) (lf 11342651529) (lf 11342651529)) (node (lf 1035923583082487970) (lf 9150611973642008690728) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1613961) (lf 9150639019429028773972) (lf 1613961) (lf 1613961)) (node (lf 131407143297191) (lf 7010483408616565243930) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161240211) (lf 7895981166252251250712) (lf 14161240211) (lf 14161240211)) (node (lf 97318390292645) (lf 9150638997438796218412) (lf 97318390292645) (lf 97318390292645)) (node (lf 16175079631) (lf 9150666050922397696102) (lf 16175079631) (lf 16175079631)) (node (lf 1080995317913796782) (lf 8191327243009885143088) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 50031738740763) (lf 9150666008041444212760) (lf 50031738740763) (lf 50031738740763)) (node (lf 134152566636692) (lf 131953475846196) (lf 134152566636692) (lf 134152566636692)) (node (lf 66526426882133) (lf 1130511268944838682) (lf 66526426882133) (lf 66526426882133)) (lf 1153058410315284696)) (node (node (lf 123705863954585) (lf 9150611967044938924060) (lf 123705863954585) (lf 123705863954585)) (node (lf 516129) (lf 8634058113476532584506) (lf 516129) (lf 516129)) (node (lf 122610245099679) (lf 1130525565012131902) (lf 122610245099679) (lf 122610245099679)) (lf 3195179)))) (node (node (node (node (lf 286739) (lf 3408193) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 7822230227550390878248) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 116561923440716) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 138003608305758) (lf 6913040483) (lf 6913040483))) (node (node (lf 918828891648401540) (lf 3359091) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7046832169) (lf 8855247897879028072492) (lf 7046832169) (lf 7046832169)) (node (lf 129206509461699) (lf 128657222615126) (lf 129206509461699) (lf 129206509461699)) (node (lf 13282196226605860044840) (lf 7231979448788838760480) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 117110136348821) (lf 8633895965198249279512) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 102266661453876) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1130507969201946632) (lf 14295916691) (lf 14295916691)) (lf 974947)) (node (node (lf 18143888236557) (lf 8855211860285916020764) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120606745) (lf 8043744286519220420662) (lf 8120606745) (lf 8120606745)) (node (lf 16711885013) (lf 1130496975964553252) (lf 16711885013) (lf 16711885013)) (lf 1153058959936815324))) (node (node (node (lf 2483134469) (lf 3375437) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552453) (lf 8855256902879259574312) (lf 95119098552453) (lf 95119098552453)) (node (lf 15369674949) (lf 9150639015030982262860) (lf 15369674949) (lf 15369674949)) (node (lf 13134604255219359170628) (lf 5903624713299868942348) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 1695903) (lf 3539325) (lf 1695903) (lf 1695903)) (node (lf 90068884478223274941366282) (lf 9150422824656682041388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 9150666044325327929434) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234498218) (lf 7010528451209908797478) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 100066162573458) (lf 9150539907251877609496) (lf 100066162573458) (lf 100066162573458)) (node (lf 3288702993) (lf 116560312827956) (lf 3288702993) (lf 3288702993)) (node (lf 119311307530389) (lf 1130493675819008012) (lf 119311307530389) (lf 119311307530389)) (lf 2056403)) (node (node (lf 990878240020267148) (lf 8264961085922410414108) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 137451705688218) (lf 9150593966940080570422) (lf 137451705688218) (lf 137451705688218)) (node (lf 121510733439179) (lf 137999850209318) (lf 121510733439179) (lf 121510733439179)) (lf 3293449))) (node (node (node (lf 1122313) (lf 3539291) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 9150548923247225389096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503777987) (lf 8855446078252865290324) (lf 15503777987) (lf 15503777987)) (node (lf 57731273252903) (lf 720652913172807692) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187977) (lf 6715371531134182948888) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 8486484153190006341676) (lf 1417261) (lf 1417261)) (node (lf 1827023) (lf 8634112179761805312100) (lf 1827023) (lf 1827023)) (node (lf 62129856929895) (lf 7969849217236121141290) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14563877013) (lf 9150593950447406153752) (lf 14563877013) (lf 14563877013)) (node (lf 1080961228892078224) (lf 123157382692916) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441748167) (lf 1130493676355878932) (lf 119311441748167) (lf 119311441748167)) (lf 7986798647)) (node (node (lf 1564831) (lf 8486457122796149047324) (lf 1564831) (lf 1564831)) (node (lf 4228341791) (lf 8486421110491804434490) (lf 4228341791) (lf 4228341791)) (node (lf 15101304989) (lf 972874284387729456) (lf 15101304989) (lf 15101304989)) (lf 3490077))) (node (node (node (lf 352267) (lf 3342697) (lf 352267) (lf 352267)) (node (lf 1384489) (lf 126455112319016) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 136353669906516) (lf 1663051) (lf 1663051)) (node (lf 1071983720075411622) (lf 7010510430214329516058) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 46732801155093) (lf 9150359763266782461976) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318390243469) (lf 136350985551916) (lf 97318390243469) (lf 97318390243469)) (node (lf 16175079629) (lf 131957099724906) (lf 16175079629) (lf 16175079629)) (node (lf 1974385) (lf 7969876249829001691198) (lf 1974385) (lf 1974385))) (node (node (lf 85232590957989897410068490) (lf 6641584557038233780252) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638307680295) (lf 9150422830154240180278) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426882073) (lf 1130525562596212762) (lf 66526426882073) (lf 66526426882073)) (lf 140754200461528)) (node (node (lf 123705863905425) (lf 126454307012636) (lf 123705863905425) (lf 123705863905425)) (node (lf 401441) (lf 123157785346106) (lf 401441) (lf 401441)) (node (lf 1008928926440472734) (lf 1130522266879852612) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375405)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 8486313014205142695976) (lf 55528088969251) (lf 55528088969251)) (node (lf 11953868503918561476612) (lf 119860458373196) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15772459235) (lf 5460866824533992112136) (lf 15772459235) (lf 15772459235))) (node (node (lf 139271) (lf 3424633) (lf 139271) (lf 139271)) (node (lf 92919941079177) (lf 7822239236948668891180) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053962173398221003) (lf 8486511200076538052698) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 61030076604459) (lf 855771897110446112) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7822230220957885309074) (lf 8633913979596758794264) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819243183) (lf 8412634130898297126964) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 1130525561388253192) (lf 14698569923) (lf 14698569923)) (lf 1007667)) (node (node (lf 10478020867438799962124) (lf 6862999529118679597084) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8120508441) (lf 8855401025763917086774) (lf 8120508441) (lf 8120508441)) (node (lf 15101272217) (lf 1130514568150859812) (lf 15101272217) (lf 15101272217)) (lf 141303889133792))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130181) (lf 8633913988392851816488) (lf 125905424130181) (lf 125905424130181)) (node (lf 117111747289221) (lf 136353133035596) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 6493920523659648335884) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1140957193) (lf 12214255623) (lf 1140957193) (lf 1140957193)) (node (lf 102816082665643) (lf 112161729380396) (lf 102816082665643) (lf 102816082665643)) (node (lf 14832738445) (lf 8634103170363527299168) (lf 14832738445) (lf 14832738445)) (node (lf 16175177963) (lf 792724800862027814) (lf 16175177963) (lf 16175177963))) (node (node (lf 117659959279762) (lf 8486466127796380549144) (lf 117659959279762) (lf 117659959279762)) (node (lf 97318524526761) (lf 8855401024664405458996) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510330671253) (lf 855760903269236748) (lf 121510330671253) (lf 121510330671253)) (lf 958565)) (node (node (lf 4228128799) (lf 9150404801462079504412) (lf 4228128799) (lf 4228128799)) (node (lf 4094124085) (lf 8855464076158700388406) (lf 4094124085) (lf 4094124085)) (node (lf 120410684874907) (lf 1130507971483648042) (lf 120410684874907) (lf 120410684874907)) (lf 3162383))) (node (node (node (lf 9740061028098481635332) (lf 3440993) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 100616656707747) (lf 8634058103580927934504) (lf 100616656707747) (lf 100616656707747)) (node (lf 1035945575865442498) (lf 8634103163766457532500) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 61029808136231) (lf 8191210129628363997196) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1204243) (lf 8412471985918548705304) (lf 1204243) (lf 1204243)) (node (lf 33538124898341) (lf 123156845821996) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714443) (lf 9150639028225121796196) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090855) (lf 972870984980430890) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 88520954912905) (lf 9150611964845915668504) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 9150611980239078457396) (lf 1482805) (lf 1482805)) (node (lf 16577667287) (lf 1130525562193559572) (lf 16577667287) (lf 16577667287)) (lf 16712130743)) (node (node (lf 2214830105) (lf 9150548916650155622428) (lf 2214830105) (lf 2214830105)) (node (lf 105015844192430) (lf 8412670162993851039802) (lf 105015844192430) (lf 105015844192430)) (node (lf 8265136760400524181660) (lf 96765278486576) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3309861))) (node (node (node (lf 42334217805837) (lf 3457387) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670247) (lf 131952670539816) (lf 3288670247) (lf 3288670247)) (node (lf 58829979623499) (lf 8412724221582542372950) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243941) (lf 7969849208440028119066) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117108257235091) (lf 7896017195049270280216) (lf 117108257235091) (lf 117108257235091)) (node (lf 1062946280693907596) (lf 8043600170231632674868) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1843345) (lf 137999045009434) (lf 1843345) (lf 1843345)) (node (lf 202317723713584) (lf 7969903271426765963326) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 120407060603027) (lf 8855193845887406506012) (lf 120407060603027) (lf 120407060603027)) (node (lf 16577454263) (lf 8265060179407863906358) (lf 16577454263) (lf 16577454263)) (node (lf 66526963769369) (lf 1130494776672829472) (lf 66526963769369) (lf 66526963769369)) (lf 1007675)) (node (node (lf 1008894837821505680) (lf 131951865233436) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5033730115) (lf 8634112156672061128762) (lf 5033730115) (lf 5033730115)) (node (lf 193520556818520) (lf 1130514570432561222) (lf 193520556818520) (lf 193520556818520)) (lf 3178801)))) (node (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 98967321215016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295802051) (lf 8486529206778466173004) (lf 14295802051) (lf 14295802051)) (node (lf 15504007363) (lf 7969741112153366380552) (lf 15504007363) (lf 15504007363))) (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (node (lf 96768366002340) (lf 100067101294636) (lf 96768366002340) (lf 96768366002340)) (node (lf 42336231399437) (lf 9150612001129799385178) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355992209000575352874) (lf 1071944679627227168) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 12282175635) (lf 8412634115505134338072) (lf 12282175635) (lf 12282175635)) (node (lf 16040452267) (lf 112162266251316) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369477) (lf 1103463281961631756) (lf 48933972369477) (lf 48933972369477)) (lf 111830139851395718072385586)) (node (node (lf 88521223397517) (lf 8412526031313100505116) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576115739) (lf 8412697182392592056374) (lf 34638576115739) (lf 34638576115739)) (node (lf 1794139) (lf 1130496976098770982) (lf 1794139) (lf 1794139)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 3490133) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 7896161319033439420456) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 8855401042256591503444) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 7453151215494289850380) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288473609) (lf 6198808653873847435288) (lf 3288473609) (lf 3288473609)) (node (lf 102816082649251) (lf 8486457131592242069548) (lf 102816082649251) (lf 102816082649251)) (node (lf 5302214727) (lf 8634112177562782056544) (lf 5302214727) (lf 5302214727)) (node (lf 16175177957) (lf 7969849215037097885734) (lf 16175177957) (lf 16175177957))) (node (node (lf 1677893641) (lf 8265123213309972791320) (lf 1677893641) (lf 1677893641)) (node (lf 132503030833321) (lf 8634058110177997701172) (lf 132503030833321) (lf 132503030833321)) (node (lf 9003002017000365523092) (lf 1130514566540247052) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007269)) (node (node (lf 6375858207) (lf 8264979100320919928860) (lf 6375858207) (lf 6375858207)) (node (lf 499757) (lf 9150620988537844842550) (lf 499757) (lf 499757)) (node (lf 9224362949183415074970) (lf 1130522265135022122) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293455))) (node (node (node (lf 11342520453) (lf 3391845) (lf 11342520453) (lf 11342520453)) (node (lf 127005875314855) (lf 9150593959243499175976) (lf 127005875314855) (lf 127005875314855)) (node (lf 1777863) (lf 8855473099850629562452) (lf 1777863) (lf 1777863)) (node (lf 131407143526567) (lf 7969687075554907602964) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10403094675) (lf 6641602569237720039448) (lf 10403094675) (lf 10403094675)) (node (lf 11068316686594672508964) (lf 125355869110316) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1695949) (lf 136354743648356) (lf 1695949) (lf 1695949)) (node (lf 132507192058031) (lf 7969849220534656024624) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269787) (lf 9150620972045170425880) (lf 1269787) (lf 1269787)) (node (lf 3557072917) (lf 126455917625396) (lf 3557072917) (lf 3557072917)) (node (lf 16577650887) (lf 1130494776270176282) (lf 16577650887) (lf 16577650887)) (lf 1117028512710705334)) (node (node (lf 6509830169) (lf 9150593952646429409308) (lf 6509830169) (lf 6509830169)) (node (lf 860289795624386718) (lf 9150548933142830039098) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12913148743045081579550) (lf 1130511271360757822) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260711))) (node (node (node (lf 81000834017453136398098442) (lf 3260783) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7046766631) (lf 7527082324569524437036) (lf 7046766631) (lf 7046766631)) (node (lf 99740291233317385855918090) (lf 8486529212276024311894) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129454243881) (lf 7969741125347505913888) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 86321931657349) (lf 8855247886883911794712) (lf 86321931657349) (lf 86321931657349)) (node (lf 3288719403) (lf 8633895980591412068404) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 138002266234954) (lf 1728595) (lf 1728595)) (node (lf 17248952559) (lf 1071961172301643838) (lf 17248952559) (lf 17248952559))) (node (node (lf 120409073868947) (lf 6715389547731715719196) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120623157) (lf 112162400469046) (lf 8120623157) (lf 8120623157)) (node (lf 119311441764505) (lf 1130511269347491872) (lf 119311441764505) (lf 119311441764505)) (lf 208915397509180)) (node (node (lf 2617548835) (lf 6862963506918730334248) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 8855491099955487916090) (lf 13356277955) (lf 13356277955)) (node (lf 15101321433) (lf 1130534361642156102) (lf 15101321433) (lf 15101321433)) (lf 3506485))))) (node (node (node (node (node (lf 548869) (lf 3244351) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 9150359772062875484200) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 136351925076026) (lf 14161600707) (lf 14161600707)) (node (lf 17248821409) (lf 118755511042136) (lf 17248821409) (lf 17248821409))) (node (node (lf 112711552966797) (lf 3441009) (lf 112711552966797) (lf 112711552966797)) (node (lf 2751766537) (lf 8412526040109193527340) (lf 2751766537) (lf 2751766537)) (node (lf 129206375243971) (lf 9150621006130030886998) (lf 129206375243971) (lf 129206375243971)) (node (lf 66528037642281) (lf 7969786161343779700768) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117110136316053) (lf 7822239225953552613400) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 8633913994989921583156) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 1130494775062216712) (lf 14430150867) (lf 14430150867)) (lf 1153054011731837104)) (node (node (lf 981886983952621714) (lf 8412490002516081475612) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 434217) (lf 8855392018564662329398) (lf 434217) (lf 434217)) (node (lf 14564384921) (lf 137999447556128) (lf 14564384921) (lf 14564384921)) (lf 2105565))) (node (node (node (lf 1409359877) (lf 3244363) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 8412535045109425029160) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295867589) (lf 8855473095452583051340) (lf 14295867589) (lf 14295867589)) (node (lf 1876069) (lf 7969849198544423469064) (lf 1876069) (lf 1876069))) (node (node (lf 1433745) (lf 3441021) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 8486340038001930223660) (lf 1400875) (lf 1400875)) (node (lf 13758980293) (lf 8855491117547673960538) (lf 13758980293) (lf 13758980293)) (node (lf 131407411765419) (lf 7969903257133114802212) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12282224787) (lf 8412670144302153367576) (lf 12282224787) (lf 12282224787)) (node (lf 1450033) (lf 8634031088580233429044) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 720652914447876108) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2023651)) (node (node (lf 720662262378037388) (lf 98966515908636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 94905178115550791936065562) (lf 8486511180285328752694) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696389844703002698) (lf 1130514568285077542) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3178761))) (node (node (node (lf 73735) (lf 3391835) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 8043744278822639026216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 119860995244116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616135) (lf 7969687071156861091852) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187981) (lf 9150287705672744402968) (lf 1187981) (lf 1187981)) (node (lf 1053944579064430763) (lf 117659287601196) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7449862223) (lf 9150666047623862812768) (lf 7449862223) (lf 7449862223)) (node (lf 15906480301) (lf 792726999885283370) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893705) (lf 8486511163792654336024) (lf 5972893705) (lf 5972893705)) (node (lf 8855234388183685070992) (lf 8634085131775761973300) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 65427317907527) (lf 1130488178797658132) (lf 65427317907527) (lf 65427317907527)) (lf 8121147479)) (node (node (lf 1302683) (lf 9150503880653881835548) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 131953610063926) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 1130507971886301232) (lf 14832853149) (lf 14832853149)) (lf 3375389))) (node (node (node (lf 756688309946753156) (lf 3424615) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1035927981128999074) (lf 125355600674856) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 14564237449) (lf 128657088397396) (lf 14564237449) (lf 14564237449)) (node (lf 135805189808295) (lf 7231844337501482516506) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1220629) (lf 8264916047727113371672) (lf 1220629) (lf 1220629)) (node (lf 97318390292621) (lf 128654404042796) (lf 97318390292621) (lf 97318390292621)) (node (lf 1843405) (lf 131956831289446) (lf 1843405) (lf 1843405)) (node (lf 1080995317913600174) (lf 972874283515314224) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 85231410240267290920763402) (lf 131951596797976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1499191) (lf 136351522422836) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 1130512368456482842) (lf 48934106603545) (lf 48934106603545)) (lf 140754200477940)) (node (node (lf 88521223381137) (lf 125354795368476) (lf 88521223381137) (lf 88521223381137)) (node (lf 4228259873) (lf 9150566947541339553850) (lf 4228259873) (lf 4228259873)) (node (lf 1008928926708973774) (lf 138001460822078) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244331)))) (node (node (node (node (lf 548883) (lf 3440961) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 7896017203845363302440) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 9150548943038434689100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 1071978764957499486) (lf 7181475939) (lf 7181475939))) (node (node (lf 918828892453732493) (lf 3424627) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 57727649128457) (lf 9150395803058917769260) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314768067) (lf 9150666042126304673878) (lf 129207314768067) (lf 129207314768067)) (node (lf 1925227) (lf 7305766425083811184672) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283269) (lf 8855256894083166552088) (lf 117110136283269) (lf 117110136283269)) (node (lf 7449600047) (lf 7822338320538517733428) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 1130512367248523272) (lf 14698602707) (lf 14698602707)) (lf 974931)) (node (node (lf 15944730714125) (lf 9150359765465805717532) (lf 15944730714125) (lf 15944730714125)) (node (lf 335897) (lf 8265105215404137693238) (lf 335897) (lf 335897)) (node (lf 14564368537) (lf 1130500274499485732) (lf 14564368537) (lf 14564368537)) (lf 17249018097))) (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 125905692598437) (lf 9150404808059149271080) (lf 125905692598437) (lf 125905692598437)) (node (lf 14295801989) (lf 128656551526476) (lf 14295801989) (lf 14295801989)) (node (lf 13134604255219359170596) (lf 6051198665889813790732) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 1695919) (lf 3383707) (lf 1695919) (lf 1695919)) (node (lf 90068884532267570048622602) (lf 102266124582956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14832738501) (lf 131956025983066) (lf 14832738501) (lf 14832738501)) (node (lf 9224444023324234301610) (lf 765703203097755686) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117658348617874) (lf 116558433779736) (lf 117658348617874) (lf 117658348617874)) (node (lf 7583703085) (lf 8265105214304626065460) (lf 7583703085) (lf 7583703085)) (node (lf 117112149942421) (lf 1130494775330652172) (lf 117112149942421) (lf 117112149942421)) (lf 1859795)) (node (node (lf 990879889489035404) (lf 8412535038512355262492) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1126004372998013082) (lf 123157516910646) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 121510733439131) (lf 1130534359494672422) (lf 121510733439131) (lf 121510733439131)) (lf 3326217))) (node (node (node (lf 79790579942186610048679940) (lf 3277151) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 117659019165736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503843527) (lf 9150593983432754987092) (lf 15503843527) (lf 15503843527)) (node (lf 61029808365607) (lf 8781442889593360089100) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 11879587985) (lf 7822176175558769311768) (lf 11879587985) (lf 11879587985)) (node (lf 26941055131685) (lf 9150566939844758159404) (lf 26941055131685) (lf 26941055131685)) (node (lf 1958095) (lf 8855473108646722584676) (lf 1958095) (lf 1958095)) (node (lf 110620845065368920025317422) (lf 8191210146121038413866) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805780617) (lf 123155503644696) (lf 10805780617) (lf 10805780617)) (node (lf 3691421747) (lf 8486529193584326639668) (lf 3691421747) (lf 3691421747)) (node (lf 14564384979) (lf 1130496974890811412) (lf 14564384979) (lf 14564384979)) (lf 7986667575)) (node (node (lf 1826975) (lf 8634031075386093895708) (lf 1826975) (lf 1826975)) (node (lf 11732412989545260630046) (lf 8633995063081749282874) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832804045) (lf 972874284790382640) (lf 14832804045) (lf 14832804045)) (lf 3522845))) (node (node (node (lf 614411) (lf 3359083) (lf 614411) (lf 614411)) (node (lf 2751782949) (lf 9150638995239772962856) (lf 2751782949) (lf 2751782949)) (node (lf 50033081294923) (lf 8486484176279750525014) (lf 50033081294923) (lf 50033081294923)) (node (lf 1108012517094375590) (lf 747682207518474266) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 46732801187861) (lf 94568200896536) (lf 46732801187861) (lf 46732801187861)) (node (lf 130304007577765) (lf 7527091336166825705524) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101173905) (lf 136355146301546) (lf 15101173905) (lf 15101173905)) (node (lf 62129856913457) (lf 7453376422963449479230) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 102815008792731) (lf 6715371533333206204444) (lf 102815008792731) (lf 102815008792731)) (node (lf 65425170161703) (lf 102266795671606) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769429) (lf 137999044902938) (lf 66526963769429) (lf 66526963769429)) (lf 2056315)) (node (node (lf 725166411895472272) (lf 9150638988642703196188) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1441185969645944864) (lf 8634103149472806371386) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1004422578034032798) (lf 1130525565414785092) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3440941)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 8633886966795087544360) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940561512599404548) (lf 8855446073854818779212) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369789635) (lf 7010429355525432049672) (lf 15369789635) (lf 15369789635))) (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (node (lf 97318121824393) (lf 8412535047308448284716) (lf 97318121824393) (lf 97318121824393)) (node (lf 1053962173263995074) (lf 8634085152666482901082) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 58830516477995) (lf 972865487422292000) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7822230218758660702340) (lf 9150422813661565763608) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040468655) (lf 8486421107193269551156) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 137997836943368) (lf 14698569875) (lf 14698569875)) (lf 811091)) (node (node (lf 10478020865789331144716) (lf 7527082315773431414812) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1531963) (lf 9150548930943806783542) (lf 1531963) (lf 1531963)) (node (lf 136904298930329) (lf 1130522264732368932) (lf 136904298930329) (lf 136904298930329)) (lf 3187075))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 102265856147496) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 8265105231896812109908) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099008066820260036) (lf 7010429357724455305228) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 2214731789) (lf 1053962166686400519) (lf 2214731789) (lf 2214731789)) (node (lf 102815948431523) (lf 7896161321232462676012) (lf 102815948431523) (lf 102815948431523)) (node (lf 15906480269) (lf 8855464099248444571744) (lf 15906480269) (lf 15906480269)) (node (lf 15906726117) (lf 8781442903887011250214) (lf 15906726117) (lf 15906726117))) (node (node (lf 1253401) (lf 8855401009271242670104) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 9150548929844295155764) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834406084) (lf 1130507969470382092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 958549)) (node (node (lf 6375612447) (lf 100066027552796) (lf 6375612447) (lf 6375612447)) (node (lf 4094124077) (lf 9150611981338590085174) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675210) (lf 1130511270018580522) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211535))) (node (node (node (lf 9740061028098951421958) (lf 3490145) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127004935774371) (lf 119858042454056) (lf 127004935774371) (lf 127004935774371)) (node (lf 1630405) (lf 9150611997831264501844) (lf 1630405) (lf 1630405)) (node (lf 65427854647335) (lf 855760901994168332) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1812111379) (lf 8855193843688383250456) (lf 1812111379) (lf 1812111379)) (node (lf 24741897609229) (lf 8486529189186280128556) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 128658162139236) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090831) (lf 8781650071668893925418) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 119307817394325) (lf 125354526933016) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187621) (lf 125356405981236) (lf 3557187621) (lf 3557187621)) (node (lf 135804653068487) (lf 1130534358286712852) (lf 135804653068487) (lf 135804653068487)) (lf 16577781975)) (node (node (lf 53328528777241) (lf 8486484144393913319452) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015844192414) (lf 8486457139288823463994) (lf 105015844192414) (lf 105015844192414)) (node (lf 1826911) (lf 138000521297968) (lf 1826911) (lf 1826911)) (lf 3162407))) (node (node (node (lf 80999653353768227677749252) (lf 3539307) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26940786663433) (lf 136350717116456) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979639883) (lf 8855446079352376918102) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500755045) (lf 8191210137324945391642) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516339626131) (lf 8043591147639215128600) (lf 99516339626131) (lf 99516339626131)) (node (lf 1062944631225090188) (lf 8264961099116549947444) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1974417) (lf 137999850315814) (lf 1974417) (lf 1974417)) (node (lf 202317723664432) (lf 8191327250706466537534) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 120409073885339) (lf 9150341751067296202780) (lf 120409073885339) (lf 120409073885339)) (node (lf 16577388711) (lf 8412634131997808754742) (lf 16577388711) (lf 16577388711)) (node (lf 123709622509781) (lf 1130496975696117792) (lf 123709622509781) (lf 123709622509781)) (lf 2056427)) (node (node (lf 1008894837821472912) (lf 136349911810076) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5033746499) (lf 8855473085556978401338) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315872) (lf 1130522267014070342) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211569)))) (node (node (node (node (lf 1597603) (lf 3260743) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 6863008542915004121128) (lf 95119098552483) (lf 95119098552483)) (node (lf 15369543875) (lf 8855464088253328293964) (lf 15369543875) (lf 15369543875)) (node (lf 15504007331) (lf 747672311913824264) (lf 15504007331) (lf 15504007331))) (node (node (lf 647199) (lf 3219847) (lf 647199) (lf 647199)) (node (lf 792726454291169416) (lf 7527109346167288709164) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 182524098199620) (lf 125358956118106) (lf 182524098199620) (lf 182524098199620)) (node (lf 13355992207350703931434) (lf 7969759141945038684196) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 14429659283) (lf 9150503878454858579992) (lf 14429659283) (lf 14429659283)) (node (lf 12819226791) (lf 7896161325630509187124) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 666609718919331852) (lf 46734814781461) (lf 46734814781461)) (lf 2023669)) (node (node (lf 86322065875085) (lf 8486313007608072929308) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576050203) (lf 8855419040162426601526) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905995) (lf 1130500274633703462) (lf 52232909905995) (lf 52232909905995)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 3539285) (lf 11074183301) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 8265096200508301541416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027664488512300269574) (lf 9150548947436481200212) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1099008066820014244) (lf 7969660049559096819724) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 3288604689) (lf 6346382606463792283672) (lf 3288604689) (lf 3288604689)) (node (lf 129205167055019) (lf 9150539918246993887276) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989323) (lf 9150621011627589025888) (lf 6375989323) (lf 6375989323)) (node (lf 16175177933) (lf 855775195645329446) (lf 16175177933) (lf 16175177933))) (node (node (lf 48929945329673) (lf 8855419023669752184856) (lf 48929945329673) (lf 48929945329673)) (node (lf 132503030833297) (lf 9150566944242804670516) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834291348) (lf 1130525561656688652) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2007253)) (node (node (lf 10805829787) (lf 8633913981795782049820) (lf 10805829787) (lf 10805829787)) (node (lf 499741) (lf 126456051843126) (lf 499741) (lf 499741)) (node (lf 9224371956382669815962) (lf 1130525563669954602) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326223))) (node (node (node (lf 92919001391241) (lf 3424613) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875298467) (lf 123156577386536) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630345) (lf 9150621005030519259220) (lf 1630345) (lf 1630345)) (node (lf 127008828350631) (lf 7010483405318030360596) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161191059) (lf 6715389545532692463640) (lf 14161191059) (lf 14161191059)) (node (lf 11068316686594672508940) (lf 8855473077860397006892) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 15101190349) (lf 8855491124144743727206) (lf 15101190349) (lf 15101190349)) (node (lf 131407411994831) (lf 8191210149419573297200) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 50029859676187) (lf 126454038577176) (lf 50029859676187) (lf 50029859676187)) (node (lf 93091568025196665124454420) (lf 9150639001836842729524) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571270) (lf 1130496975293464602) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2039929)) (node (node (lf 87046200935750735069642768) (lf 123155772080156) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4228358193) (lf 117660227125306) (lf 4228358193) (lf 4228358193)) (node (lf 123710025195735) (lf 1130512370872401982) (lf 123710025195735) (lf 123710025195735)) (lf 3309863))) (node (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727112241161) (lf 7822230229749414133804) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 8634103164865969160278) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500754985) (lf 6494019613846566944800) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 99516339658901) (lf 9150395792063801491480) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 8855256909476329340980) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 138003608412254) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363505) (lf 1071964470836527172) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 837756402579759250) (lf 6862963500321660567580) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 450601) (lf 7896161326730020814902) (lf 450601) (lf 450601)) (node (lf 15101272279) (lf 1130512368859136032) (lf 15101272279) (lf 15101272279)) (lf 2105595)) (node (node (lf 2885984291) (lf 8412490009113151242280) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 9150639005135377612858) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490649) (lf 1130525565817438282) (lf 141302345490649) (lf 141302345490649)) (lf 3522869))))) (node (node (node (node (node (lf 286731) (lf 3277119) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 94569274638376) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 8855392030659290234956) (lf 15235342531) (lf 15235342531)) (node (lf 9445746397716005191840) (lf 138003205652568) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 774704907479523460) (lf 3457393) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7046766629) (lf 8486313016404165951532) (lf 7046766629) (lf 7046766629)) (node (lf 129207314784459) (lf 126458199326806) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282160193960349040680) (lf 8191147090228696973344) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 99516339626117) (lf 7896026202248525037592) (lf 99516339626117) (lf 99516339626117)) (node (lf 7449468971) (lf 8855274923874838855732) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 1130496974085505032) (lf 14698586323) (lf 14698586323)) (lf 974965)) (node (node (lf 1286173) (lf 8486276978811053899804) (lf 1286173) (lf 1286173)) (node (lf 434201) (lf 9150539923744552026166) (lf 434201) (lf 434201)) (node (lf 15101272277) (lf 1130534359092019232) (lf 15101272277) (lf 15101272277)) (lf 2007261))) (node (node (node (lf 2483101701) (lf 3260747) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 8486322021404397453352) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369609413) (lf 9150621000632472748108) (lf 15369609413) (lf 15369609413)) (node (lf 57731139264549) (lf 972852293282758664) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1695889) (lf 3473789) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 8633913990591875072044) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758980237) (lf 9150639022727563657306) (lf 13758980237) (lf 13758980237)) (node (lf 129207851638955) (lf 972867686445547556) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14429905043) (lf 8486457120597125791768) (lf 14429905043) (lf 14429905043)) (node (lf 3288703017) (lf 8855392017465150701620) (lf 3288703017) (lf 3288703017)) (node (lf 12544308436063486509076) (lf 1130491476795719692) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2023635)) (node (node (lf 990879889489084564) (lf 7527091322972686172188) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105015911211163) (lf 8634085132875273601078) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844703002650) (lf 1130522264866586662) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227913))) (node (node (node (lf 319495) (lf 3473755) (lf 319495) (lf 319495)) (node (lf 8412526040113757855876) (lf 8265105207707556298792) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13893165251) (lf 8412724220483030745172) (lf 13893165251) (lf 13893165251)) (node (lf 61029942616103) (lf 6051252709085342334988) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10805715081) (lf 85772107743256) (lf 10805715081) (lf 10805715081)) (node (lf 1053944578930204834) (lf 8265123224305089069100) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1695947) (lf 131956428636256) (lf 1695947) (lf 1695947)) (node (lf 8855504637150434525356) (lf 7231979454286396899370) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10805780629) (lf 8634085116382599184408) (lf 10805780629) (lf 10805780629)) (node (lf 1080961229026328720) (lf 8855446060660679245876) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104422856315822162) (lf 720657312494387220) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 8121147447)) (node (node (lf 12819095707) (lf 112160655638556) (lf 12819095707) (lf 12819095707)) (node (lf 4228341815) (lf 136351656640566) (lf 4228341815) (lf 4228341815)) (node (lf 15101305045) (lf 1130512369932877872) (lf 15101305045) (lf 15101305045)) (lf 3391773))) (node (node (node (lf 106507) (lf 3178857) (lf 106507) (lf 106507)) (node (lf 1035927981531660455) (lf 8855473075661373751336) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1777801) (lf 9150666041026793046100) (lf 1777801) (lf 1777801)) (node (lf 1108016365720846534) (lf 7305631313796454940698) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 29139004497941) (lf 8412490000317058220056) (lf 29139004497941) (lf 29139004497941)) (node (lf 95119232770189) (lf 9150666019036560490540) (lf 95119232770189) (lf 95119232770189)) (node (lf 1974477) (lf 136354877866086) (lf 1974477) (lf 1974477)) (node (lf 1080995317645164718) (lf 8781650074967428808752) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 85232590831888008332066826) (lf 136349643374616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228309043) (lf 8633913996089433210934) (lf 4228309043) (lf 4228309043)) (node (lf 66526963769431) (lf 1130514567479771162) (lf 66526963769431) (lf 66526963769431)) (lf 1153058410315284696)) (node (node (lf 123705863938201) (lf 8634112140179386712092) (lf 123705863938201) (lf 123705863938201)) (node (lf 499761) (lf 119859250413626) (lf 499761) (lf 499761)) (node (lf 1008928926708973726) (lf 1130534361105285182) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3260715)))) (node (node (node (node (lf 548899) (lf 3522881) (lf 548899) (lf 548899)) (node (lf 1017906985415508131) (lf 8264952085320225423400) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1613893) (lf 117661435084876) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 1130534363252768862) (lf 7181492323) (lf 7181492323))) (node (node (lf 918828892453707908) (lf 3252619) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7046766601) (lf 98967589650476) (lf 7046766601) (lf 7046766601)) (node (lf 981897982156300482) (lf 131955757547606) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 61030076801099) (lf 7969849211738563002400) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 6641530511650192507012) (lf 9150404799263056248856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 7896125296833490157620) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 1130514566271811592) (lf 14430134467) (lf 14430134467)) (lf 1007715)) (node (node (lf 18143888187405) (lf 94568469331996) (lf 18143888187405) (lf 18143888187405)) (node (lf 991273) (lf 8412679167994082541622) (lf 991273) (lf 991273)) (node (lf 136903762026649) (lf 1130507971080994852) (lf 136903762026649) (lf 136903762026649)) (lf 17249018081))) (node (node (node (lf 9463472261) (lf 3457357) (lf 9463472261) (lf 9463472261)) (node (lf 99517145063557) (lf 100066832859176) (lf 99517145063557) (lf 99517145063557)) (node (lf 15369543813) (lf 9150666036628746534988) (lf 15369543813) (lf 15369543813)) (node (lf 13134604253569890156580) (lf 6124985642184786214924) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 113261375897744) (lf 1035920280117379083) (lf 113261375897744) (lf 113261375897744)) (node (lf 90068884532267569981440010) (lf 8265060173910305767468) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906480325) (lf 136354072559706) (lf 15906480325) (lf 15906480325)) (node (lf 9224435015574619766954) (lf 7010555472807673069606) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 117659959230610) (lf 8265105198911463276568) (lf 117659959230610) (lf 117659959230610)) (node (lf 7583703081) (lf 8486466143189543338036) (lf 7583703081) (lf 7583703081)) (node (lf 121510599237781) (lf 1130496974353940492) (lf 121510599237781) (lf 121510599237781)) (lf 1126035163149254866)) (node (node (lf 1302559) (lf 8633895967397272535068) (lf 1302559) (lf 1302559)) (node (lf 137451504222362) (lf 8486529194683838267446) (lf 137451504222362) (lf 137451504222362)) (node (lf 121510733373595) (lf 1130500274902138922) (lf 121510733373595) (lf 121510733373595)) (lf 3178765))) (node (node (node (lf 9739988966106397196292) (lf 3318163) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811120685952419553286) (lf 8265123222106065813544) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503909063) (lf 123159530176596) (lf 15503909063) (lf 15503909063)) (node (lf 56631493189671) (lf 7305766414088694906892) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1319057) (lf 7895963151853741735960) (lf 1319057) (lf 1319057)) (node (lf 33538393350187) (lf 119858310889516) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893198023) (lf 9150621013826612281444) (lf 13893198023) (lf 13893198023)) (node (lf 13503521126143398363182) (lf 855777394668585002) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14563942553) (lf 8486529178191163850776) (lf 14563942553) (lf 14563942553)) (node (lf 3959857203) (lf 8634103146174271488052) (lf 3959857203) (lf 3959857203)) (node (lf 14967054551) (lf 1130507970007253012) (lf 14967054551) (lf 14967054551)) (lf 16712130791)) (node (node (lf 14966841503) (lf 9150539909450900865052) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309487) (lf 9150503897146556252218) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832803997) (lf 999895882152001584) (lf 14832803997) (lf 14832803997)) (lf 3178785))) (node (node (node (lf 1155085) (lf 3391851) (lf 1155085) (lf 1155085)) (node (lf 22542605918217) (lf 128654135607336) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829174317131) (lf 9150566962934502342742) (lf 58829174317131) (lf 58829174317131)) (node (lf 1108016365720617126) (lf 765696606027989018) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 86321931657363) (lf 7527082313574408159256) (lf 86321931657363) (lf 86321931657363)) (node (lf 792728653582860428) (lf 7822239241346715402292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174915729) (lf 136355548954736) (lf 16174915729) (lf 16174915729)) (node (lf 202317723713640) (lf 7969885257028256448574) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 120407194837147) (lf 8412471988117571960860) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292327) (lf 7822338321638029361206) (lf 12819292327) (lf 12819292327)) (node (lf 53332287332377) (lf 1130534358689366042) (lf 53332287332377) (lf 53332287332377)) (lf 1007723)) (node (node (lf 8264866511433774596240) (lf 128653330300956) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1597507) (lf 9150611983537613340730) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 138001863475268) (lf 1843297) (lf 1843297)) (lf 3457325)))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 8855247895680004816936) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940565910645915652) (lf 9150593979034708475980) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369789603) (lf 7010483398720960593928) (lf 15369789603) (lf 15369789603))) (node (node (lf 385041) (lf 3473785) (lf 385041) (lf 385041)) (node (lf 97318121808009) (lf 8855256905078282829868) (lf 97318121808009) (lf 97318121808009)) (node (lf 1053962173398212802) (lf 9150593986731289870426) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13355992209000575549514) (lf 999887085186564128) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 7822230220957683957892) (lf 102264782405656) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 8633995059783214399540) (lf 11745452199) (lf 11745452199)) (node (lf 8043744303020015894674) (lf 1130534357481406472) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 811059)) (node (node (lf 10478020867438799912972) (lf 7822230220953321111580) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 34638710399003) (lf 117659958689846) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711884953) (lf 1130525563267301412) (lf 16711884953) (lf 16711884953)) (lf 3195139))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 9150503887250951602216) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 8412679184486756958292) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099008066820260004) (lf 7231790286609372577804) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 3288473613) (lf 15435874315) (lf 3288473613) (lf 3288473613)) (node (lf 129204227498147) (lf 8265096202707324796972) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854107422429315212) (lf 9150612004428334268512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 7231979452087373643814) (lf 15906726093) (lf 15906726093))) (node (node (lf 18143619751945) (lf 9150548914451132366872) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030849705) (lf 117659824472116) (lf 132503030849705) (lf 132503030849705)) (node (lf 9003002018649834406036) (lf 1130511268005314572) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 958517)) (node (node (lf 4228112411) (lf 7527109337371195686940) (lf 4228112411) (lf 4228112411)) (node (lf 4094124061) (lf 125356540198966) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 1130512369530224682) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244303))) (node (node (node (lf 92919001325701) (lf 3514795) (lf 92919001325701) (lf 92919001325701)) (node (lf 100617059377319) (lf 8412724196293774934056) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564253893) (lf 125358553464916) (lf 14564253893) (lf 14564253893)) (node (lf 108203214782563847118798886) (lf 972854492306014220) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5570256915) (lf 9150341748868272947224) (lf 5570256915) (lf 5570256915)) (node (lf 33538393350181) (lf 8855464070661142249516) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714439) (lf 9150666049822886068324) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090799) (lf 1071950177185366058) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 119307817394313) (lf 8634112137980363456536) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557187605) (lf 8855473082258443518004) (lf 3557187605) (lf 3557187605)) (node (lf 14967038151) (lf 1130491477735243802) (lf 14967038151) (lf 14967038151)) (lf 16577781943)) (node (node (lf 53328528777233) (lf 119857237147676) (lf 53328528777233) (lf 53328528777233)) (node (lf 105015844126878) (lf 9150539925943575281722) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690034775) (lf 1071953476190060592) (lf 53332690034775) (lf 53332690034775)) (lf 3211559))) (node (node (node (lf 81000833945388945089052676) (lf 3162479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727649128487) (lf 6715425585324827770924) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979607107) (lf 9150593984532266614870) (lf 58829979607107) (lf 58829979607107)) (node (lf 57731273498665) (lf 6494001599448057430048) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117108525670547) (lf 8264952076524132401176) (lf 117108525670547) (lf 117108525670547)) (node (lf 1062946280693858444) (lf 8412535051706494795828) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16175079569) (lf 138000118751274) (lf 16175079569) (lf 16175079569)) (node (lf 16175194349) (lf 972881980096708670) (lf 16175194349) (lf 16175194349))) (node (node (lf 102815008776339) (lf 92369446043676) (lf 102815008776339) (lf 102815008776339)) (node (lf 135252682399910) (lf 8486421108292781178934) (lf 135252682399910) (lf 135252682399910)) (node (lf 14564384981) (lf 1130500274231050272) (lf 14564384981) (lf 14564384981)) (lf 2056411)) (node (node (lf 1008894837687255184) (lf 6641602578033813061672) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5570617411) (lf 9150620990736868098106) (lf 5570617411) (lf 5570617411)) (node (lf 193520556818464) (lf 1130525565549002822) (lf 193520556818464) (lf 193520556818464)) (lf 3244337)))) (node (node (node (node (lf 106663500726404) (lf 3293511) (lf 106663500726404) (lf 106663500726404)) (node (lf 99517145063587) (lf 7822239234749645635624) (lf 99517145063587) (lf 99517145063587)) (node (lf 117111747289283) (lf 9150611993433217990732) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442819) (lf 7969786148149640167432) (lf 15772442819) (lf 15772442819))) (node (node (lf 647215) (lf 3375485) (lf 647215) (lf 647215)) (node (lf 92919873962120) (lf 7822257251347178405932) (lf 92919873962120) (lf 92919873962120)) (node (lf 182524098199564) (lf 8634112174264247173210) (lf 182524098199564) (lf 182524098199564)) (node (lf 131407546245291) (lf 7969786163542802956324) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 12282224793) (lf 112160387203096) (lf 12282224793) (lf 12282224793)) (node (lf 16040452263) (lf 8265096207105371308084) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486623812) (lf 1130484879725854732) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2056437)) (node (node (lf 88521223348365) (lf 8633886960198017777692) (lf 88521223348365) (lf 88521223348365)) (node (lf 32439015923739) (lf 9150566945342316298294) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905947) (lf 1130507971215212582) (lf 52232909905947) (lf 52232909905947)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3408215) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 8412670153098246389800) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736546106338197510) (lf 117661971955796) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 8191020978444014092300) (lf 1892455) (lf 1892455))) (node (node (lf 9731940489) (lf 8412417942723020161048) (lf 9731940489) (lf 9731940489)) (node (lf 129205167022243) (lf 116559775957036) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731147) (lf 126458870415456) (lf 7449731147) (lf 7449731147)) (node (lf 16175177901) (lf 882796793409601574) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214797321) (lf 9150566928849641881624) (lf 2214797321) (lf 2214797321)) (node (lf 132503030800529) (lf 119858847760436) (lf 132503030800529) (lf 132503030800529)) (node (lf 1761367) (lf 76974069186572) (lf 1761367) (lf 1761367)) (lf 2007221)) (node (node (lf 1319071) (lf 8855274910680699322396) (lf 1319071) (lf 1319071)) (node (lf 4094074925) (lf 8855491097756464660534) (lf 4094074925) (lf 4094074925)) (node (lf 15101305051) (lf 138000118644778) (lf 15101305051) (lf 15101305051)) (lf 3195163))) (node (node (node (lf 10268844169) (lf 3457381) (lf 10268844169) (lf 10268844169)) (node (lf 127005875364007) (lf 8486529186987256873000) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564253833) (lf 126458065109076) (lf 14564253833) (lf 14564253833)) (node (lf 135805726941383) (lf 7969714097152671875092) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1269907) (lf 6862963498122637312024) (lf 1269907) (lf 1269907)) (node (lf 11068316684945203691532) (lf 9150620983040286703660) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1843407) (lf 9150639029324633423974) (lf 1843407) (lf 1843407)) (node (lf 131407411994799) (lf 855780693203468336) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 50029725442067) (lf 9150638986443679940632) (lf 50029725442067) (lf 50029725442067)) (node (lf 16376045732) (lf 128654940913716) (lf 16376045732) (lf 16376045732)) (node (lf 1777753) (lf 1130500273828397082) (lf 1777753) (lf 1777753)) (lf 8121032793)) (node (node (lf 88521357631641) (lf 8486529180390187106332) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228358177) (lf 8412697184591615311930) (lf 4228358177) (lf 4228358177)) (node (lf 123710025195727) (lf 1130514569895690302) (lf 123710025195727) (lf 123710025195727)) (lf 3326247))) (node (node (node (lf 112711552868493) (lf 3309935) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670245) (lf 7896017206044386557996) (lf 3288670245) (lf 3288670245)) (node (lf 113813212455107) (lf 9150611998930776129622) (lf 113813212455107) (lf 113813212455107)) (node (lf 66528037642341) (lf 7010528447911373914144) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117108525703317) (lf 98966247473176) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 9150404814656219037748) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 1130480481410842632) (lf 6107603027) (lf 6107603027)) (node (lf 16175194289) (lf 999917871512141912) (lf 16175194289) (lf 16175194289))) (node (node (lf 981871590655615122) (lf 7527046286976412385308) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 450585) (lf 8265096208204882935862) (lf 450585) (lf 450585)) (node (lf 136904298930391) (lf 1130514567882424352) (lf 136904298930391) (lf 136904298930391)) (lf 2056429)) (node (node (lf 2886000675) (lf 8486276985408123666472) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 128655343566906) (lf 14161584323) (lf 14161584323)) (node (lf 15101321377) (lf 138002266128458) (lf 15101321377) (lf 15101321377)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p39342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4c1b78c1a9f371de40e383d69837306c6cc8dad04da306c7cd877f0ef23f1c0d78fb91b0e3fac1788fd986320f5a7e3cfc71ff237627e3cc1b1b3236b40fd8fe51f361dfc3bc87770eea1cac391832505e20c6416480191fb235bc0348fc71f8602f405d8d871a2e070479d8467015e13240a6855d02593f1e18c8fe509723ebc05781cf1c1d3f0e17e80470ef202843db879b07a61f641b2824a9f433ef47a9c36507a5306e60d81c11f85306e3bc8fdf1f863fec7cd82eb1bb23d4c68b80bb05ce370c6d681ff1f8e306c17d8fe50ef23fcc1e98dad008e0d941258fa11fab3f543ea4ff3830e07b27a9cc1b030e3f947a98fc39f86361a7e3cffb1f360bac6ec8d5504e636b26aac7791fbd306e7fd8f9b05d6376460d8d1705123fec1ea83651836345c0228f9b05d637641738dc305f635543ca87d51f7a0dbc6d64d559aaa3fec7cd82eb1bb2306c68b80bb1f86361c3d28fa09aab0f541b28ffb1f360bac6ec8c1b1a2e01147e18d8705ce370c17d8fe50ef20f5c18e8dad04ea3ef43ea87951aa93eee0cd8fda9aab0a2405d80450f4a07b40cf8d55004a04ec0264fa1808a04d40a3804d004a355260dc77907a63fec7cd82eb1bb200e47e18d87200636b413982e71b8607fc02382fb00d63f94165877f0efa1ddc3ba87230e3e0d947e0814d049635bc03287d7045a1e6470887650e0a3e843df87e305563f1c7aa819f010a35542498c1b01aa380423981671f763fca7e3c7791f8d400e7f287290e460c741018293015e098c800c44d0ccd3f0e7fd8f9b05d63f0a7ffc89b0fa93ff644e87be9ff73e6c7fa8ff986263fde3bc81cb07ad3fd63bf87790eea0bcc17b83191fc53f963bc8fa381463e8a7f1c20505913e6e7df8dc31f363f8c7f58dd905a2350c0608fbf1b863f8c7f58dd91f360b446a182cd1b3200e4043819b1ade061c7cd8fbf1b863f8c7f58dd905a2350c1668d990072021c04587771fca129c70085a11fe73cec7074ff19136205a7f2cdd905a2350c7f284a71c013fbe05087bf1fdb22743da4fe59bb20b446a1819f1aaa035403584990eee3cec2588e0f1be23ebc0dc8fe49fd707047f4c7791fcf0c4c1eb4fe383963f8a7f2c3f302ce11e43e0887d104d3f367e687ba9fc7361c1f58fe1062637627f0c77907ad3f7e18e83d69fbb139c0454fdb8ef21ddc0c04fd9838e3e727ebc0d902553f5644d87a49f373e6c3bb8ace9fa711742ae4f9b83961df43bc87230e3e0f4c1eb80a5015a0c4c6ec83eb1b0e3f4c562812311da07d41c88f9b15d53f4e3bc8aad1f8235bc0b0898f0eee1dd429f85ed1c1e175c2d08ad31c02079c24b801b02593f46456888a9f9f129c2494fcd84963f2e3ce87dc9f93061400d84971f8f02b41eb486f914621ba7e2c7dd01421e743dd4fc387d637627e0c7790eee3eda7dfc7790eea091e18c82c4847f08fc00a82469f7306bc3bc877703623ee27dec1ff04953eee3bc877703723ee66b78fb781be06127dac0a10fe6226c3d94fb3830e06240c58d551a863ec601b80869f5f1ddc3ba84c1097a3eb66fd8f611c013eae18e8fa9840609827d3c77d0e461c7c3b24fa58406098a443c6f10f431e844434fa3814a0f5a7d0c7290e46096c3344f9f8f021cac38f842b0a693e763bc877703093e6e2bf876687ab1de41e9c3d501520f4a7ccc73d084a173429a420b84161cba7cbc7390b161d8a3d1c7a311313e560b081909f2703f47c8c73f06c11da639c85830ed13dfe3bd85f71efe22827c7c7531ee53e363a98f889f171ce43c687629f131ce43b44f879eb2007a7c1c7390a0a15e47c14f8581fa3e027c1c10b0a6d3e0639c83609eff228c4284f7d83ca03fc0d34f7b8e7a14142bd85cf01fe14da7bcc73d020a0d82446c88d0e35210e3e48837912a20da3e2c843115a1f127bbc7390e9e1d92419c8331eeb22b44214f738e721d8a1d5c77907551fe644a87f89ee3006400d862283d3174403e81e903513dbe18c82c09edb0c5c1614f6b8e7618d43c485349ed308141d74f6787560ebc1028f6586320b0a7b1c0c9052e0192302c4030c093d862678403092d306e60d8f610ce619fc6134f61985e19d46124c1b983e307433c8c1a8ed71e3c3b54f5f86621f5444d87f2875f1de41d741ef814e02ac0f74f5d8e6618c47adc77b10ba22544524f59840e1cba7abc4d1092d3d5606381bf1ea705340f64f5189b202ba7a7c0dd0a2d3d363a7876883ef166c79d8f3c83e307dc05181f09e9716443b54f498e721daa7a3c0a903e53d163ba877917fd3d0e06683469e8303c4111801e9e7f0c543734605899e123a300c6050c021e2a79ecd0f0b42344a79bc73f046218f22f3c3fd1e6d17962f380ab0bc93cee0e185ff1e73132c2f44f37894a131c2474f358476089c00f4f338ba21e2a798c77108e63cbe2d2877b10863cb6456889e9e570c6c1624f2984120b02793c89110b7228c42d4f258ee23c8e16d8f218ef61fbc44488a68b9317243c54f1f8ee211cc2d44f1d8e42041c1b04f1b81ba038c0d34f1989be13cc0574f178e5a1c9c3368667063e0982625cf171896158c63a4f178ace15b461d4f158776262a789c5090a16007a788c58d11f53c3e19686f49e1b1dcc1a883c707620e82785c209062e09a2784c7710bae140c2d24f0787020e3c5154f05865a0b6a3b0c7310ec1) (ReplayFast.packedGroup 6 0x11c25f830101421ed43cc88230f661e543f98fc30662003c365847c8127072c7e08c1b01220c0413583d50eee1dd40498f611aa203548038d9b1b7a35746dc84c500da40b402381cb1aa236f43bc81b901421edc3cd83d30fb20d94127502d8176117468350078ef21dd418c82c50592087414d40d58396024c6a88fc118360244180826b07aa03547e98693205a356c8038da8a05b01ac02381ff202e0aac3eb9023913a1f8a803cc1b07aa09ac04880931fa61a4c3bb87750e521c8c2d08669193d3f4e03581cb1aa21dd43bb8f611f82359c6d28dfd037207fc2628fc301763f3e22e8d0e81ab0cb406a48b9a00e1f6206acd511f820c0413580d5097e1a4c36688790f361f6445c8da9194b011c80b48b984d61dfc3be87050eee1dd445c8ca5202e16846ad40d585a20b34165806b1aa21dd43bb8f61060234ec6d28d931bfa011c80b8039098a1f5c3ec87990f361efc3db88790d9a0a9c06a4d5189aa408a06ac7750eee3d847e08d670602031426480872046061c6fe84c5037202840b280bd01aa35fc7e38d509c0706c40c580a100ee36163d9889b0f5d2fd601d808a92b300bc04341f78f0200bc01881aa81270f546c287230e5219c460d8091060209ac0498ff51f7e07dc6978d9b1b6e02dc2618ae11a0e018c3c0877f0efa1cac391871f08c6119c3828dbf0ec636ec29a86ed18b625642b88ce295c3008c6ca8051049a1e940078795102e10fa0fbc0931fea0f5439187290ce2306c048830104d607dc5fa8e0305a22b82701cd851a5a34e467f9017098636525fac26b00c62fd20fbc26b0eee02f405d80b71a4e33fc79d8e0281270f5439187290ce2072c7e0809104d6306c0498fd31fe640b40fb879d898e3f3a0fbc3010eee1dd4814879d017a02ec6818d011a1e07dc3498c9ea05312fc2618df28f3b36143bc87770eea1e746d18d651be6405c34987d917e6327c3cd81631ff51e7681790170fba36543ce8d0f103e40a2817c7790eee1dd46ad8da50d260fd45f98c9f087e058c3cfc82101421e7c3de4d958faa1f743ca879d0f4a207c6ca502d87aa3f4c6c28c1b01220c041358d9b1b6e341c26180bb018a40b40568fcf1b720fd421f8817103e1e543ce87a50fba0144001824ca05b072c7e08d5d1fe61de41ed80af06ca132c1278dbd0fb206e480ec79b1ff71edc0504fd38ef21dd418c82c505ce0a62703c0a10f661edc3ca879b0f4a206c6cacffb00a1024e1ea87230e5219c460d809104d6018c0498bf51b2937be050843f0f6e37ae447881a9b4f0b9c1624d9580c602441ea8c1b0efe1df43bc877508c6119c3828d950dda40b46df4d958e461df438f87630f021cac29a877f0e5218d43bc877512b2333462d8ce30ae236ec7038deb06320b1431482e71b292fd66c287230e5219c418087810efe1df4395871f08c6119c38285350ec637bc376895917ea316c67187f30ae21e546d387d5202d37be6c28df91bde36ac26183f1202e10fc66ec7dd109e207a5fac7790eea33745fa82a70661361602380491b45024e05f83d50e461ca43388c1b012202f40498fd30efe1df43bb877509963cec3828fcf1b0a35fc376869319b93f4e0e5877709963cec05783191ae9024e049830104d6380c80e8fd3205d40ce0fc82c8a05f018c01781cb04d61dfc39587290e461c7c23184670c6a1574098812d06ca006406c824f05360d846cd82e7048940763bc8775205a36f2701c093060240746d4901708ce1f547018e0b0f2a1d7c37688670d15407604983010efa1cac391871f1fa6405c6d184671b561d946d3855d0ebe1504642501783fe09327e9c09901261f543ee87950f3a219c40f8fd308ce37d46fc875f0dda1a2a7e9c43f08860fc42a0846308ce37aa048c26b07aa306c6ce8fd3202e0244058902f1b5e4074150502987ea10fa80ec02f03fe072c7e08d5f061640a43eb87dd0f321e7480e881f1ba2132c81080470eee3f3c6e485ed204614fc6e3865307ea1112814c30b008e40ca80ed0210fc6208c80e8fcf1b921a4c2d082ab08f60b2c24c808a9f9f1ddc3ba8fcea02f072c7e983d51b3a306c814902f1b5e07fc185804704d6405c819c24d2063191c6ea50238eee406280bcfc11abe408418580470eee1f643cd87b70142408c0dc9016a05f1de43ba902d86320b14173829aa057194c21f50298ef21dd4034806b1abe36bc7ce8319204f0064164502586320b227ddcfbb1aed3f4e3bc8fd307a5408e0d88fc11abd40662ab85ec9fa70f546ce8ff51f7e36bc0ff8d3118364084185804704d60d9412587d90f361edc7e98067035e070405080b51aed3f4e6ce8ff51f7e36bc0ff830b04d6011c1b2824b0fb21e6c3db8d3100ce408480c80a1016a3f4c6bb50218eee1dd425f84c3203f37247b08dc69fa734c403387771e76374426280a1016634240a680cf0eee3cec7e087810e561c8c7aa81f50356180c06c8fd30259407626284c7099237246e3901b8d260fd42d0847ca0331ddc7e08d5f037206c480bcdd1202b3cec6bb50139ec237da808cd651ec2359a3fac89d0fe9403e0188064a01b131c057500b86de0f4a804c3eb1af9401e44787b6a00b0fac6ab5003851234027fdc005087d3fce034806b1ab93f1e0cf8fb09a97061c0c48087006e352a3e0c87d0f813ee61b783da87ab0dbc1ea4c1b8ef2)) (q (ReplayFast.packedGroup 6 0x1ee443e884d0f6a227441181cb0eee1ca4391876d0ef210ec33890df19ea367c6d285a107ea11f45f385db1946183c1cd83970a8a43862a18f2ca1bf13140d7804500d202843db888f0fb21ecc44d87af01521dd43bc865321b60b241629091211207e4165824d04de430c69550db8eee36e42d08ca2a1a302ac05480450eee1dd43bc846b092e00741f782c91b3640ac81f43df898a43540d7804500d202843dc887d100e1edc447881b0f66226c3d781bf039602ac3bb877507be3d84249849709320fbc1fe879d21a2437486d8d39031640ea86ec0691b4234b4014818b00ed436e022902aa1a301146b9902b1af90f7e0d787770eea434c1ef90d11bbd0f7e3bb876d0eea1de41ce8be7079a2ffc1ef85a10b3e1a446d28cfb21b30db486bc36b1e59434e3bb87750ef2434c6bc50d5837e072c0e68fc101521ddc3ba8779017202ec0598d571af236046c38d771a4e42443ce8d7521a735fc1ce86930b422f8a7e2cfc5049943462d090cf8d2632a283cc3ef20f143363bb8775097e130c84f50cb859235d2850c7770ef242841e38be6a1930114137802700993e6e05487750ef207e40ff8f9aa18f12c404450c38046430a862c63f0dd1430e0c58074a183370c8448d98a17f1ba46ec50bd8f3a36e285dd0691b5d42e618282fb1b8942de1f18d80a16b02ac0548775097612fc6fb8e0f2167198c37450b187ca3672857c0450052013a856c30d1b8542ae3be877f0e0a198c6e38d7d07ca3772854c4e70925429e31f8262a14b1bac1a4503381521dd43bc8fbd049640cc6ba50a3898a3eba45cc8b9049d42863bb8ba0a13f35fc7b08d7ca13b21f4403509b9aea42246b8509984fa37927f1c7750ef236347f18daea11308148445097903610f284ac4971b91424e1878d9a9043202441050918eea1de417282c48f87213c3e14d859b0a0282847c7b5014142366d7839d1b89422e20e8f34a1131dd43bc82e3058d421e01e82030479421605183408f631e9c3d85083873a0aa2840c5030bae169a83fc5d7197141f603582a8a0031b643948723200140161888340a0070c3c16447998eea1de483843619f820d823cac55f0c0d0d863cc87951abe400c80283611a8a1e641359044a00b1e546af83611a8a1e648028153200540163ca90051abd1e561b08d450f3209ac3ca8031019241ee0a480648f2b1e546805079911e41de40d843ea0eb1c8c1bb47959ada0a3c3cc43618f320e141b042eb81860bac3ca50739fd6357a1b0c0e50e3e0d843ba8b5ea0e3082418b82c8a0df1dec44888a3114141b6051900ea0d70fd421e50698dfe1b923d1c7a3107541861888fa8908b228c4224893912a224a82ec7bb01411e663ba879914dd20d645188348f333f043cc504f9af20fac6e24f9b859236ca3ccc7991abe3e6c1f08d609fef011c3ba87791f7a092c8198d5c9f371e647cd904f1abd1e6682e8ff71e8a1c7c39487230efe1dd47e08d6120c20cec3cc8ceb06ee0a4412d8d6d0c6e33843398cd4a0c31dd45724799878e1e6282ed05d1e89417e82f8d60a0bb41847fbd05d1fed418683090679f823582832cddf097e379a830cfc1078e4182831c02900a141863ba8bc120c2356438f87290efe1dd41af8b5f0c6e086466a5061878a1c8c1bb829120bf0f846af4fe1a0ba3f827e0c1c51f813e6e7cd905d86420c4c048505b86420f5a7e3c0c11f8d4166258808a9b57413c6d58a06a0af35743498d669b570f54139828b1b554156063814d00c93cf679e8d00a0a709cc6d450518eee3cea827c32501220c847fb504d8e521c8c3ba904b8cda1ba2824c4cd015d411e0018050a08b00c48204959817e2562821c0a31f6135266a490431a3e06246905043831e062c6a24d499a92355c0c68d26a083032c0324fed81423fb43f14fd391361f8216cc2d91fa634ba81fc7770eea36e47b08db69f8707fc7e1503d86321de43ba82c903f23f0a81dc7770eea124c8038499004601da81cc1ff0ca6094281bc0471f7a093c3298db6a06b223c3ec42d985b20b446c547a7911e1e9a012c04704ea0092817c7770eea12fc2618da51ec2368a3ffc8ad0ffd40b606786038c0607d2803c7770eea3d8424984a71a711fd63f187f506613f4e1668d2a8f331dd45e04025804a0132048c77903963f6404840939b4a194c6f9409181260f543cc80911fa636927dacfb506613f4e1ea8c1b0eea1ddc7b08f5281ab1e74696409198360f54049879901aa02441358fd3183637e632986471bf13e861b28fbc8f371ddc3ba8d5b1ace194c7b08d648f33072c7e0809307aa306c3cc8d5b0c8e35b23cccc1b01aa1a4c0e5809307aa1e643cd8da91aa23d4e6d18cf98c8a36aa3cccc1b01aa1a4c0e58fc11fe6024c04886510c9a194c7a98799059e3e842d18cf90eda3cb41cf8f4499f333e46a88cfc9e5b1c6c3bd8f2d11153e863bb877519511e660ff80470d260c04135877905561f8c3cc87d71f413f46316871b1fa221627a9cc1b01aa1a4c3cdc7770eea168465440d583963f047f9809318360244180826b07aa1de43bb87751b36357402386531b6e3d846a8902d1b7236f425f81b90b4202843da87b70f321e6c3df88230fb203548038f530495401e16587750eee194c6db8f611b7212fc005800f03f6059c23c8d8b030e01cc69787f3818a1e5601c808681ab) (q (ReplayFast.packedGroup 6 0xf7c7e080ab01521ddc3ba90f9092e429c1fe8d628427126424940d79f820f7c3cc8ff321d606bc02290991af602843dc887d109a1ed444e88230f7e1ddc3b687791a6e43e46a58dc319ee36e41fa81bf1aea42b410981cd1b7a168423e8be702ce176c347839b072e035c23cc5451e59084e1fa87b5113a208c3cb87b31136204c3d290eb212a3f041ef87991fe6028c022818703120bac6a68d8b006e009c86380891b6a126423c841500a2057c10980109a97426469b90f91f820f7c3cc8ff321d606bc0228d7b01421ed444e87e3073a35c415482cb1a9535c684c8fc107be1e647f990eb035e01146bd80a10f66226c3d2843b015207e40018d7121f709ac0284d718e521c8c33382629a9706fc84c8d3721f20e747e083df0f323fcc87581af008a42646bd80a10f6a22743df87b311361e9484a80a301520d04135829100a20004011802702ca35c46a58d2aa1f30f7c3cc8fc121ef0d8482b8d6ea1eb1a4c23e50c78146431a856c3df0f3235d47e08d5d0f0234bc0d4818b13ae07346de49d78eee16844eb4d7b860a42b269bd0eb21323f041ef87991fe606bc05580a9008a1ddc3ba8493092e12943ce84991a6e370c6da830d214e028269bd0eb1f820f7c3cc8ff3035e02a402283050142429c6b18d370046380c0df8d7aa14f1edc447881b0f66226c3d283ef003a01140148051087e09ac85350eba132130c26081cd1c1d426684c9094a1531dd48345095a1d642540e58dc4a12b0f7c87580ab01521ddc3ba90952042376437290b31b8e12ec8548dc8a12b0f7c3cc90eb1b5e3f046af839d015602a43bb87750ef242546e38f611b9242cc6ec90bf8d262ffa859c775216511de182839d001a003c0b58477055d42567e083df0f323fcc8758daf060a06bc02280a10f6e223c40d80ab0eee1dd46ea90bf087e0fbc1fa9094a17f02ac05487750c7e191485f50f387c635da878c28d1c0f011470350eb87be0fac1ea83e121d543be7b08dfca1d706fc6bc5029a05237ec25d8e00a1c707346f150b18f66028284fc79d1bbd41e602280549f3742e417f8db287bf072c0df8f9b1ae6367c85880ab0eea02a483483de9f370f7c0df81cd1f3641e46c0909907ca374283cd079015602a43ba83df0dd218fc0df8fc1035e01143bb877921c6427c6ab80b92022432c164801d03f2125c7e2806d1acd432e7f98d5d03fe3f12808c7770eea12f42609010a13f438c83c80ab01521dd41ef86e90c7e1b940df81af008a1ddc03490eb219643b47e284bd0982427a876c0bb0dfe35da865c0a90eea1de40fc81ff219543ae03490e31f3641e405580a90eea0f7c374863f0dca06bc02287770e521c8c3bc80b90cda10ec7b090eb03f2002c00181ff059240fc25e85a101421ecc3da87b91136227443e87a50f7e2134026816703aa1762875cfc5097a1bfc874c3e51b91438e1ef827504fa375484cc0ab0eea02a48344f9ba0f202ac054877507be1ba431f81bf039607340d7804520ce35e47cd8de300d202e486a90991f8943563bb8775097a13046ef90d19ec2377283cc0ab0eea02a41ef86e5039641e418482fd0dfe371283cc0ab0eea02a41ef86e50396367c17f86ff1b390f7e0e583df1f5f3ebc185830d1b3d3ebe6d683091bcd0f7e86a81bf039607347e081af015201143ba877907be36b46b78d871bce383c7d7806901421ecc44d87a520f2370c16482051b3204fc86450799f8235bc03481af008a3ebc05087b5113a1f8c3df80ab01461ddc3ba839d03fe0aa41658fb302ca05a400085a11c02124c24c8e0319eb1e746a143dfa1aa072c0e68fc10eee1dd41ef8da91bc635ac67a8dbd073a41e425f84c32027404c6fe507999ea36f40ff8fc11ad601a40d780ab008a1ddc3ba80a10f6a1edc44e888f0fc6206c15786931bfa3d8424b8df707de40aa67acfc11ad601a40d780ab015201143bb87750ef20b2400e8205092e365c6fe826f004e12fc86143dfa1aa06fc0e581af008a131467a83df20f201a405087b7111e206c86890e31ae642c46cf50e3815243a4871827504de3f8a874c1cb037e02a43ba877903f207ec7cd82c91fc6439e1f28d74a1c713140d7804500d202843dc887d109a1edc44787d9039606fc7e2824b0ca60d9487390e31afe168485050e78c7e13140d780ab01521dd43bc8ddf1bba36cc2d082c9003a114c29f85daa1c70f9485090df8b42372283cc1cb037e3f0483c43df839606fc67a8fc107be41e66b08d5707ca357a67ac4c521aa3f040d780ab008a1ddc3ba8cf506c2356c86f8ff31aba415c05086931ec2125c3db879b20f2359286fcfc1035e02a40229091211234846ac8067004609bc861c0a120671ecc44d87a500a133d626290d5037e06bc05480450eea1de403480a10f661edc3dc889b111e21f43d2881b0fb221341ef90d119ea35cc6bf8d7521361684164826f2192176c00c9033026a14fc1b2812e99eb131486a81af008a01a405087b7111e206c1ef90d10f7221f442687b311361e943d781bf1f8202a43ba877919ea437c87185a11b720b1484882cb218634ea871d0d5037e06bc2ec85f121c636dc872c45b1b75438e7e080a90f021ddc84890890352275c0ea818b219234aa86fc7810eee36946cd85a1212206a4696818b13ad33d626290d5035e011403480a10f6e223c40d83df21a2) (ReplayFast.packedGroup 6 0x2ec6bf8dc91fd6377c1ce8bff1c0613246f98779200237fc3228bf88fcb190c2d08e011a7636e418380d70ef21edc44787d92066377c1ed83650fca0f546d250338f76213c43f8e01060e428c1ce9032a1b30f846e45033899237cc70090330dd61b3c3228dfea0671dd43bc8bff0e521c8c701cc030d96199c5fc4ded9c021ca439187791c0534ee32185a11c02428c0dc80691bda02ec0598dc9212234ea7e1cda51b923d1613a8fc29c0719c40498bf88d230c1c06b87791b4a1a446ef83db06ca1f92348cda503fe0c1c67d81b900d21db41ce82a9055e0f341dd869121b137b602287750ef21e641648da5040a0c2c81947e5808a09e47de464380d2035c02287770eea380c3218f4509a642ec24b8dbd07fa37b4014879d1a7a02cc87c82f9062a0c7c6e88da905a207fc13a82a900a21e9c3f250f989a61dd487586e49e8b190c7018069008a37f487c82f9062a0c7c190831b1ba236a46f18dbd017607fc13a81b7220637dc88484751e89442602280a10f66226c22a87a520c637b2881c4bb1f8a192c70550f9899a190c6fe8e0300d2035c3ba86e50dfe374486f8e0b1b7a43e40d88d81019e02ba87cc2fb051a02ec3ba86e90c7e01148618df7216636a40ff90171f8a1f6423a888f0fca0aba861c0bb097643c26cbc045087d0ab602287750ef21e641648da9040a0c241568d968c8701a40dc90f905f20c5418f83210c8635346e28d9f220e3792321d0f906360c7c18a82f9015a167c2d081b91c0601a43bb87750c863d84249879d092e0fbc3248de909ce01143ba86e10c7e41dc6d18dc704ea440a83bc045098240743f04de9817602cc69847e1808a41da324c5a1037201a402290991b5e40fc6cd80b30046130413a90c28c870c6c18f831505f201143b68cfb1b7237246d280bb03fe09d46ff91071be611546f4802900a21e9444d87d50fc2405c12582a90c92190c1b582cf1e59441e05d84c10c9643c2881c1ff0eea1de4370863f049a1f644478c030fca0cb415450f98b42035c3ba87792206133437290eb21f144167f58dc8a207168406b8775099a1b94875910181ae13343ba86e50dfe02bc87fcdc9019e43f61f28d7ea1d71ddc3ba90eaa1bf1dfc3ba8779058a0b24057820521bd43ee21e804f21cb14fc09a812c9c07380c87d832121ca378a87dc0d70ef243941eb8de29c0705840b18069008a380c87d82f9062a0c8418d909f1b6643546e280b300460b446c28074a1f7133406b87770eea1b9487d90eba1d6124a87dce030b42035c3bc90f987ae377a872c0d70efe1dd43bc839d1b7a0c6c16282c9040a133487250ed899a1ca439187750ef20c841ed86e906de19b27e6c1ff04f23f3405050eb89de02ba701c5a101ae1dfc3ba8779073a380c69b831b058a0b2410290bb1be61324872c6e5015e1bfc86fc0c505ed42ee3bc877506360b2400e877709a6125a701c39d0b4205840b1806901ae01143bb87750876130470180cf099a434c6dc9099092602cc01180af093201dc17c8d849c07130421d85a100d201143bb8775099a434c6dc8d752132124c05c80230932380c17c82ff2175434e26687290e461dd43cc831b2095431e18d82c8a067364c156c0a104de009c81940d78eea02a40558fc101ae02ec05982ad1abe34843ce906921f142f63ba86e521661bfc6e342ad837e0ab285ac79d1a79427e6f18d350b42427a84ccdbd1a5e168485e50958dfe34c46e8879d21bd0f7e37f8dae855b072c06b80b90166349c3ce83df0f3235d41568d8721a607346c042ad81ae02e405580a90eea43b437240d787be3f0405580a90eee1dd406b82ad1aca3d8485990f8855b06fc1564fb3a19e377a6b8c39d02d50ab60e682ac9aa711dc87a42ad81ae0f7c05580a9055a072c6b842ada1320f7c84a80d71aa60ab47e087991fe606bc02280a103961ee443e884d0f6a227441187e30f7e3fcc0d787770eea3ecc0b48167001a406c1ce8ddd1bce3d8487a8ddea0371ee443e884d1b6e35d46de85d90be243927d9c1af01461ddc3ba818720363ecc8568ddd1af23d840c4818b1bbe353c69a8693006e11ec24c8088a15b1ddc3bc9043873a2f9a7d9cd871bce3ecc1ce82cb02d6002c154501b9aea36f40ec85d88f7b1ef405042ad837e0ab27d6c39d1b171dd43bc90be855b07341564d719ae20c141838ddd2166379a6b8c7991b6636dc8598d7a9a9735ec6a542ad87be425406b8d530f3234dc7e08ff3035e01140e58d4d073a0c1405082ad0f6a22743df87e302ca000400582a905963f041ef87991fe606bc02280a10f66226c3d29095014602a487d83409aa702ac05487770eea42a48518df7216a43ba156c18707be1e6406b8d3703963534182839d1f823fcc0d780450eee1dd405087b5113a1f8c84c8d711bee383c6c08f610312062c6fe8d531a7a1a4c82182cb055935c66a687770eea16846b883e31afa3d848694d718eee1dd47d64d4d8eee1dd46ee8de31ec216846ef4d37a07e16846de40d79f820f7c3cc8ff3035e011484c90eb01ae35bc6ae8d37060e02826a5cdb3060e379a06bc0d721d642647e083df0f323fcc0d780450396438c6d98de7060e02843da889d1046352c80d8dde9a973f041ef87991fe643ac0d7804501ae42646f38db3060e028405580a90eee1dd424b90a707fa376a69bd0eb2132)))) (q (q (ReplayFast.packedGroup 6 0x1ec70787750eee08047b08df7098601a46de87991b520c2c32987e107ba378c0db82ac8fc301ec6de820101763f0c1878dd0855b1e646d487750eee3d846fb82ad1c0e1a4613a8dd0855b0c3c15642018c8601ec70780d70e521c8c3ba87791bfa080405880b9017602cc6c08dd11a7a3fac6f184791b7a1a4c1ce8691062202bc2648df70cce382c3228bf28d23383c6d486910c8e382a348c7290e461dd43bc866917e519466d48e0f0e521c8c3ba87791bee19c4326c65317e511e618790908403190c03d8e0f1bfa12fc1008de307ba36f434984790b470f546d444798c8601ec70783dd1b7a0c1c3ba84711ba2024413a8a6e88e301a406b80450ef20c4c7f583db1b020d940d88fcc87bb035c3bc8fd88403190c03d8e0f04021e647d68dbc8403190c03d8e0f097e01a40db8045061a02843da889d0fc636a41008dbd0d260e740ff82ae840301ec6d486431c1e12fc03481b7008a0c3405085a30402374413a83dd0dda382a1eec30d01421edc44787d919fa1db43ba87791f6a0f7416582c703f23f1412586510c9a435a100c7b5113a1e5c3d9889b0f5e01ec03480450eea1de41879091058a0b2469e82cb03f2008c0afc47900ea11c406ac15f002101ee321869100f6035410087e101660f5484f47e180f6190c34880d50402167c18390a3037201a402287770eea02843d9889b0f5e33c41ea8dc50fc2427a109c2d1042533c634880d50fcb035c3ddc3110c9108060dc8069073a33c418882010eee1dd467880ad092e0fbc1888305054a3d8485180450efe1de405087e50f6e1eec447884f103621fc3ce82f3155a33d43678d97065a371a67ac7790efe1dd45ff877d0d961c146014cf18eea1ddc06b84c70926201e27480ae8fcb0f846ec47e185a2131c109c21308f10926053834881ab01ec34886430fc2035412480b3213e0c4c10042498c861a4403d87e101aa167c3bb8775015a125c1fe83ef05f23d8485181b900d2011405087b30f6e226c44787a5103609241898d3720ee194c6ce8da100520a2402842498c86167c0228d4d2056367a06ac7770eea02b417c87231ec21ca433882a5214606e403480450ef20f141ce832304920284059900719ea2fe432980d484930be439187290ce206e43ba87790f7221f440387e5079a2fe45ff86cb18060cdc51a82491ea51f963dc887d100e34ec6d647e18d22035c3f0864904011f8603d86430fca167c18387750eee1a447b090a3037201a406b804501421ecc3db889b111e1ebc6788d370f3a179c2638493092e12641f780af0fc2033c32990dd1ae534de6ee8da31e8a371a678c69101ae19223f2c6430e461dd43bb86911ec21ca4338807b037201a406b8779073a1f945fc8bff0d96300c26390ea8fcb1f940598cf48fcb36b418290a3008a02843dc887d100e34ea324c4c707f30344057407b81ae1de403d83f90f323f7c6d943f98c8601ec2cf90a3037201a41fc864905f20c641878d4d1b3e371432980bb04ea381a324c3f90d221ddc3ba87791c05167e60d8de687f301ec3ba87770d223d8432190a3037201a40228dc31b3636cc185859f1f8640741fc459f8c86370c6cd830b00f636cc189864887f31f6418580d70ef20f6c1b28279206d01ee3488643214606e403480450eee1dfc3ba87e5015a0be424984970932007400b83ef07fa01ec3cc83111b6a36bc01480bb2132028403787b305e6226c3d787a5102601e4028841505b209ac312824080f71a443bb87750fca02b424b801d05f21de41fc830f058e01ec100c79d1bd101ee16586430e461dd43bb86911ec21ca4338849707fa006c249859f214606e4034815b01ae01143c087790e5602843d987b9113621f43d288071a6e1e7403d8bff079a2fe41b286cb180613ac5f585d717ba1574095814f029606a46a489c280f701a402280a10f66226c3d787750eee124c24c876d02c20e6c1cb807b207634b46788d310ca609d41004d37808a36b46ec8df104ea418a1fcc6431b860fe405990988fcb1a4432190a3037201a402287770eea3f0c3f287991a6e35ec05085e7098e36d485384969f87035c058900c8fcb190c1e28faf0eea1ddc34890a3037201a4022877901421ecc44d87af0fca0fe4701c2c9003a37fe263849688f3008c03c43f98c86428c03481b9078a3ebc02280a10f6e223c40d87230eea1ddc3488f610e5219c42cf876d0ef234dc67b8d9b0ca62fe41cd8397008a365c22183f908f11f9603487770eea1de46e182c505920b2c00e8205092a366424c84a7004e01e46a146918b42190c85181b900d21a443f28db91bfe377c18e831320663f0a6ffc5a10d2237fc18890d89bff16843f28db9073a36941b483c50e461de41bb8b6c8fcb1a4417c86430b42428c0dc8069008a0c643cc830f1bbe36946e480bb01421ee443e88070fca34ee1b483cc8fcb190c851806903721a4417c80450b420c3c6e480bb0f32369413a8e010632377c67d859f0eda0e6c1cb82010c8e37fa100c0a10f6e223c3ec8fc5049e08041b68f2c8d23190c2d08e010b3e428c0dc806901ae011469d8db9060e1f947018ddf206602843da87b70f722274447887d0fc61f6440383d50d2140ce05c80bb220a35fa701c0af01a243fa3f2c6430b42380469d8db9060e428c0dc8069008a1ca439187750ef213243f280a10172) (q (ReplayFast.packedGroup 6 0x35cc32982751461350e3bb8d429b4b369c21d8e0b1b4a12ec03d877701ae17a406a87751e8a0c843218dde9e8b10ec8264e0b8e521c8c3ba82f9209537de2fd8de09b4b01dc21d807b0eee035c6d385ed0a7e01a40228df701421ecc3db889b111e1e9440d843d07de00141fa8df100a2372413a8da49bef035403d8777036241341908d439e7635e203bc43b0eee01ec06b8da70bda035403480450ef201dc3dd831120a2350c2cf90291b6a0c1c70180a11bee3ee46ef4e038ef206c47dc8d789bef0fd429f80450f6e223c84b4db58f321de47dc8db29a870c4485440778876369c06a807b00d2035c02281650b3e130c6da815f1036223c3db80a1036201dc8288d7f1af20576189864880ef035421d8da702ca167c261806901ae36d4022807b02be206c44787b7014205740b181b1102e226c3d7815b0f021ddc3ba877908d6350c67a806f004601dc23989bd1e7606a20afc4c308761ddc06b85ed0a7e01140af83ef07ea37c404984429be31ddc3ba84969b6b0be41fc415f8986057a6a6c3010616367206ac07b01ae1ddc06a80b91a9a3cec6a88d7c9a9b01ec06a80b90166353405d8d3719ea0e7405880d71b4e36643ce8d429b330c440574d4d8eee3cec6934d4388761ddc39487230eea1de40b286711e7635fc6c38d730d26193269bc777202933d63bb8f3b1aea11e469344759b8611e46a141658e521c8c3ba8d3681ab059406a446d863e43e20b2c7770eea353403d40d580f6035c0b283f701aa36621eec31f2165035603d80d502ca0fdc3bb80d7097217a41ce87750ef212fc2368475179a0f746f3831f1b690f7606b84b907ba11dc67a4db58eea13ac37244778e521c8c3ba83150dd234ac33643f78eee10ec25d90291e7644046bf831521d1059606a807b01ae05941fb8fad1b310fde0b283c500f60fdc6f384770eea0c7c37286e91b6a41448554de781ae33d26dac311064a42f223bc77700f6035c1fb85e901aa0c1403481b70eea364c0ff8cf508ee33ec27886e099f7011431f8fc504ea09f46ea4477862a0fdc06b90a91a5637ea1fbc4d509b237ea0b2c0d5060a01a40db804501421edc447881b0f6a22741ce807b0baa035c3bb876d08ee3eb467d8da70bda14fc21e87e30f7e01a4006800f07ee059415483c31e5d369e265807a9b4300e404744779b4211dc700831f220136866d080d5060a01a40db804501421edc44787d908ee36946e4827506d23ef26d0cda1062211dc8808e009b4310ec03d87290e461dd423b8e0109b234de18a904a88ef03541828069036e011405087b7111e206c3da889d0fc61efc03d84771a6d035603d80d51b2f1ddc3ba8d4d89a2035c67ec5e90c87139424940d580f6035c1568cfd0c860c340db807b00d2035c02280a10f6e223c40d80d50f3236e46a68d3b87ea34de265815f81ae01143bb8d3681ab190c18681b700f634ec06a815f1b2d36666a88df29b2f0f7403d4d9381ae35446d143dd81ae3544140cdc70eee0f9479d8d7c82bf0c3403481b7008a02843db888f0fb2206c3d9889b0f4a035c21d815f1b4a024c6e48275049a093c007800306ca1114026853f07b9057e034804501421edc447881b01ae1ddc1fa815f1b3a0a040568d378bda14fc21e42818f66226c3d280450eea1de416482051b12009c140805082bf0fd402280a10f6e223c40d80d70eee34da06ac069008a028403d80d70eea1de4187908908f20b1416482cb03f20354695815f1be534ae26a83f882bf1ed444e87970f66226c3d78069008a364469c802702bd0356034804501421ed444e87970f66226c3d78d2b004e35ec6d28d2d07ea03526bdc0450ca609bc7e24d2b8f6a22743cb87b311361ebc03480451b2634ac1fa802301ab035403a4d3b861a01a40db804501421edc447881b01ae36e46cd8d3b1a9b35446db4d3b81ae01143bb83f51a6f194c222853f099617b2321c07b055a035c700864319fb354481446439b861e646d683c51f5e06dc03480d7008a02843d987b71136223c3d2881b0b46376413a864319eb35446fd464387ea035c02287770eea1de421e80510a7e008c01385ed1a8636640568da68b471edc44787d90f66226c3d28dc30f3236b41e28faf01ae01143ba877921820c3c13781fb21920b24125813500320f7e1b2812a855b06dc03480450eea13641568799063e42cc3728db719e2168c40d888f0f6e028417f83de855b035c15687e50c863544678c47121a636da238c43b097611c23f2c2ff06123672321c0d7055a13640db8069008a1dd405087b7111e206c3ec85a31aa236dc321831b21891a4618d90de8c8701143ba87791b4636dc6e3831b059209d40fc824c8b471ddc06b84d90bda14fc022906b087611c68698db8855b1364100c775062a41a203dc7770e521c8c3ba87790c8601ec70782011ec237dc15687e50fc2378c23881b102c636047f58dd107aa02448298da90ce2194c51844719c1e168c18384c300d201140ff84710ca61a447e247e18fca01a40db87e08fcb02cc85a47e19c1e0c1c3ba87771ec237dc261804501421ecc44d87af0fc237443ce84c7042634f23f0c7750eee3d847078df709860c1c02280a10f66226c3d287b7111e206c3ec87e51c1e0c1c6fb84c301ae01146d481ff0ca6094421f844306ca001429f804f07bb04d409842ad8c86) (ReplayFast.packedGroup 6 0x2843da889d104600043ba8779015a132c26387e115960b223f0cdc30fc2194c86d41698f7600040af8069008a05a43f990b901421ecc44d87a51b2633de6ee8d9f04ea11548318dda8fe713340af80d70fe61a446d947f38f761334000815f05fe33da3ddc1b70362350c6d141698f76057c85c8001009e01a402280a10f6a22743df87e31aa6367c1ce816b02d2002c0c382a905960b441668d2d0fe636226a9c7b7111e1f6402282751f7a405c1b2864b2142379269dc37721411eee21d8001099a434c7058db3036e1eea565c1f91a7500060af804f01ae1ddc3ba80011aa637641ea80911b3a29446e38e0314a713245658daf0d2609e45294acb8632437a528c3d51b3a02446ec87770e521c8c3bf87750ef210ec3298671193e2f84528826f1fc60a9434982a71b922b2c3ce82f29fc736bc18c8fe29aa701dc000c15f009e01a40228dc5036e3f0c6ec830d01421ed444e87bf0fc6208c0008e031fd21e646a98dae9fd33764027877d0efe22e638287770eea32a43948723195a1b2c3348ca28003057c6e281b71f86013c45c879900013f0e0af868f899a013c06b87770ef21a443474001800236ba701c7770eea407a6b8c051000634ee034804501421edc44787d9009e09d41258365214133de3dd80d70d2122e621d87230e5219c43bb8d9d1a6e3762000c069008a057c85c80a10f6e223c40d87b5113a1efc3d9889b0f4a0a9402780d7211a05ac069800d000243ea3ddc069008a02843db888f0fb21ed444e87bf0f66226c3d2804f1b3636cc13a80510002000c0b583c704951a3e8468be6872f42b46e2415f81ae057c188839709720fe21cbc15f0622035c1cb81b71c063fac8288da2872f057c18880d70ef20f5c1cb815f06221e6402780d707f2168e1cd90ad0a8b13246ee4543899a13246fd439b899236da1cbc15f06220e5c3bc88b8872f057c1888799009e01a406b8045073608046a580a10f6a227441185430f7601a4022815f0f320e6c1008d4b072d0e6e0af879900d201141cd84cd1a9602842a284cb1bc515163da889d104613340af879909961f821cdc15f06221e64027806901ae01142668d4b01421ed444e88230736150e6d9859f0c923d146ef439b80d201141cbc0a1009e1ddc3bc90430f7221f4426815f06221e6402780d70eee1db43ba87790b4633dc2ed864917ce32a42a285431b720e6c1cb868f1e591eee3db888f10361ed444e88230f7e057c3cc804f00d2035c02287770fc217b429f87bb087a34ec0068d708fc3013c0348e0f1b7a1f846fe8f4587ea43d26fac77718e1379e3bb877917cd34ee3db888f10361e6469d8db89b4706dc0dc8de29b27013c8564d9181ae0c4c3bc83db06ca3fac022827904963ef40fd909a94631de418988b981ae0f5a0afc0d71fd2057a3e7c8b9014107761818fbc82bf013c3bb877502be077425c820120ca11dc86841dd82be013c06b81dd1bc6132c1008477146107760af80d1009e035c3bb877503720774100859f08ee37747b08ddf015e0c3c7e144778b3e37dc6cf41dd82be367c0348045098e13242668ddf1bba3ebc2cf83f50ca637ba0afc04f01ae057c25c81dd08ee3544321c7770972035c2f487750c8640a20eec4b90eee1dd40ee90a31c1e130c25f90ef2011077625c820082bf06dc03480d7008a368c26584771f5e02843db888f103636ec0af8d931b46132c0db8069008a035c23b8faf01421edc447881b1b76057c3d9889b0f9e1e943bb85e90bde3cec2fd8d511afa37d40a081dd2192061c0c58d9105d634e26ddc77701ae17b429f80451e8a379a6d1c04f01ae1ddc3bc8da31b7603445f380af073a424a6ddc1b700d201146d182011f5e02843dc887d109a013c3bb8779206e410c06b8dbb1b7a40ee068901c9b7706dc02780d70bb6176406880af061e013c3bb87230efa116c6dd8f730ace32ba4ebc18b13ad40de02780d70eee1ca43918671201234dc81b4da3899a3ebc81d84c91b4540ee02787770e521c8c21d8671207633e66d68cf9194540ee02787771a6e06dc0348045014240de02787770ef2410c2d14df78eee1ca4391843b1bed40ae44e8822a03b0c3c057501586d20942804c7770e521c8c3ba87791bf619c46518be719521b2c1ce8cad1b6e0c3c7e65007808a02843d9889b0f4a01440018fc49f9b1dd43bc82c5067b0cf40574fc3a19e36ca7dcc03b0111368e056804f0eee1ca439187750ef2368c6fd867117ce32a4651839d0d9636dc6569089058a0cec6c8826f14a93eb66cf8d370b3d3d1621d843d08860fbc1fa8df1012638026fbc6711a6f194c65140d59a6a11e46d9407b8e460ddc098404f81ae01ec06a804f016202e405d8d431a6e0c4c6dac4cb015d35360688d98809f013c3bb807b01ae353479d8d511b4f40246e34d4d9a9a035c6d3831307f1369603b859e9a9b013c03d80d701aa28c66a88ddc80ef035c3bc905a809f01ec3bb80d71b4e17b429f85e901aa01a40228077146235342cf83d5098637146fb8d43060206c40a080a10f661edc44d888f0f4a206c02780050879353621d807b01ae03540348775063e1ba46da863f20a243e470190ed1b8a42e46f290c31bbd28c603b843b1b4e035403d8069008a1ddc39487230ef236942cf86710986057c6a6881b111e1edc05081b102c634dc6a180911e76))) (q (ReplayFast.packedGroup 6 0x2ec67980450eee1db43ba8779001635ac8088fc5014233ec3db86e1111e1bac3ec8fb51f7a0b3c153874b06d62f9c2ce8f2c882b033c06281ac85533f04154441381ae02e405d8fbb1bd10aa6266800d00021ddc3ba8d5f1ace0bfc03682a9063e1ba431f8d6d21860db60d9800b1e76355a154c3f5097600340008d5f0176035c3bb8d5b04ea0aa42f685e906da15f46b4436d8eee035c2f6853f0002011421e881711361e9479d80550282355a154c0011ab601b417f800b1ad6441c6b64011a1723e6c6d7400d80020d8406b87770eea1de402780111ac2167c0c2801b001a1a4c6ff8dde801b0044006830f1b65004602780d708de00443cc8311055211c2008c46f0002035c3bb87750ef200441b68f61092e359400d818486db00440278faf08de3f04000836101ae01143ba87791aca35bc6ad8d6708ea01b425f908908f20c3c1628fcd1a56356469080af001607ec13780b306723f143658a728023013c7d7846f0002035c02287770eea1de423d85ed0a7e150c2358493092e126400e801b07de0ff47ce8d631ade356c3cd80290986111440b8819103e226c44e884f10261e5c3ee84150826400c00083610c1a33cc022876d1fe635740ff90172072004413e826f06da0dac2808fd08a8711bc3bb80d708f617b429f804f1f5e3f0421d9029000201146b78d5b1ace11d432983f5211211146ac881f03f609bc42787dd049911ee391804f0e5210ec3388faf08de000406b80450eee1dd4005847b08d6125c00d83ef1f3a35bc3cd84c3087e22dc40d888f0f6e0284059879d1a4111ee027846f1f82035c81d847485531e043bb8779055111d600090f688df11bc056804f0f323f04238c00106c2035c6b7864920ad11be00084cb015a0d8406b87770eea1de4237854308e2061400c82c907361a4c32484c91be511c62648d6488df02b406b86490002002c0278faf1f8212e4056800106c21dd43bc8d6f1ab6359c82b806d211211e41648d591a4207e40598d7a87f3370c3298d9a87ef0004022908908f23564690826f15c10f561848d9a872f192c6b642a99fb6061406d80af018603340d64201887a05a67f887a4809f1334100400d8002035c3bb87750ef235846d990270309002e0dd8fc11ad5000606b87770eea013c00080b10176002c0068de90f3a40cc0af8c1b07aa02445288d9d14a6371a0afc321209100360058001016602e404c80970162013c03480d70ef20c4c7f5815d07b635fc6938479015e35d426484cd1afa306c7a28825111e1f646c8836f1ae5002e00080bb009e00341cb800d01ae013c00587770e521c8c3ba815f062219240b4859f07f2377c26485450d2637943338645193d05a66c9800c82bf003402780010166002c3bb877507ee34d42cf879d1f6501de6cf859f0eee1ca439187750ce237743298c9e801b013c00080bb00161ddc0068dd91b5e1e646ce80772062328a03bc001017600340058daf0f322b2a006c0d7009e0004059800b01721ca4391847519ea03541fb8799062236f432483f90992168c6df86670c8a436a005c4cd0402000405d868e8003013c0af8001001601dc60d83d501220034817827502d101de03b800b809e1ddc3bc800b2086000415490a30eee1dd48328de31ec2190a154c00b000212e406b82a907ba0c7c87c846f1bba12ec6ef446f8eea12e437280d721f2013c3bb8779073a44045f1846f015e13bc5e442a9800212e406b877705520fdc86a8de3203237721fbc04f055b41d485042a99f86002c00084b901ae1ddc3ba84bb09820aa46f18cfd1bbd0aa600084c10976057c027839d0552365c1fb42a9854a1ddc3bf87791bfa1e741798d3d05a22a82005c00102be1ddc3ba800b2146003415484c3097e0ab479d8643219a3d841f28dde855b1ddc3ba901285531ddc2cf8e0f1e76084e1f28d86801b40846ec400b8002057c06b800b1b66003481f846b097a0ab46de400d898211c46cb8dbc801712e4348400182be013c000800b001a024414481698eee2952006c077001700040af804f00d201143bb87750f7605a43cc8f9b01421ed444e87bf0fc6208c00582a9042642b42cf8ddd1ec2377c34990f508f60034007849902ce0aac0c382cb05a234d4062808c84270aa400587bb00d20114000815f02d21e647cd80a10f6a227441187b311361ebc02787770eea1f842cf8f451bbe1e7426382131a691f866c982a9800205a43cc83e11b65002e3dd8069008a00040af81690f323e6c05087b5113a1f8c3df8775063e1f8400584cd0dd20f7431f8ddd21e23792005c31f009e01a406b8775073a05ac00582a905a2133487c86e9015e440431f80c51a820f748618d388fc30c7c3cc8775099a1ba41ee863f1b6e43c46df41698fc21eec034804502d23ebc05087b311361e9400088b919ed2b2e39487230cd122e60b4815f009e1df43bf8acb117236b2565c7bb02d23ebc000827500d2011405087b311361e946b847e18f7601a402281691f5e02843db888f0fb200043f08acb073a367c2cf82750ca6405a565c04f1bcd1fce06280868fc31c8c0b48729087619c402787771f5a013c0b487230e5210ec338877719f205a43dd8faf0fc21c8c394843b0ce2013c3bb8d3700d2011405087b7111e206c0008dbb1c1e441c70847e182d21c8c394843b0ce21eec03480451f5e) (q (ReplayFast.packedGroup 6 0xf8400590f281271ee40504025804a374203cc7810efe0bcc0d48077073a01e404985a101ab0f946c040938eee1de455083e505a2349a03cc7770ef235dc6988dd1031616844dc400d800200346844077a1ce36ba006c3e51a05002e3ba8779001602a40d780771ac2359c6ad806d008e0c2402790f71ade422423c82c5097e356469082cb005601e400680b5037e355a03cc0011a02126c2318d6280ef01e403d807680f301dc0008fcf00ee002c0df81cd08ba00043c08f3d1a26340c8568d0708f206a44eb8cfe80ef002c03c8ddf1b3e02ac0b2859f1bba194c39187290ce21e043bb81bf21c635e42d080770d2636cc06a8479031606a44ea4079801601e405581651c02024c39187290ce21e043bb81bf1bda328c1ce81611b7227ac23c81a880f31c8c00580ab02ca1ca433881cd06ee42842d08da906d204da005c00b061e01e40aec0d1027b132405741378b42383c6fc8bbc80f3002c187807901af03446da4079809e1de40058775061e0b2403c87230e5219c400087771a0a345c6868f3d1a6d01e600c87230e560ddc095813302a21572006cd8500f1002e39487230eea1de4006800b21ee06dc6d18ddf1b3e36cc2cf8d510d2619c46ee80770ca6058c5f9400b826e358406b800a826f368c06bcd51026d01ee000845d1a15015626b80ae801b003402790f702ba015422e813c80ab04f406487770e461cac02a807b01ae3cec2ae40558e461ca4338813d01921e043bb87750ef201546ef8d9f1bba167c23b86530d2616845f98de3015e05842f489e703ee06a40d384e50292022c199806480ab0e746f6839d0e461ca433887770eea1de402a85e904021a4c5f98df91ea5080639187290ce21ddc3ba87791b5a37ec708864b17c22fcc23984e5179501561ce87750ef242fc02a8e0e82bb003402784cb099205746ef839d1bd905760ae8de31c1e0e74349865082bb168485680770d26167a09ec0010eee1ca439187750ef234146858d0f1a2e0e743498be31e7a3544338864d1a19035e0a6857d03e901ee0a6807a8137032405740558b4242b2006c777001a3cec6ae8db91b6636f4012c5a1055900366dc80251b8612fc6cd80470002341c0648d5d001a3fcc3c087770e521c8c6ba80550136028405a8d2f005e02bc22e86691bf2436c6de85e909ca022c044833320f6069a04dcdc3097e366c02387770f6e223c40d809b1aa217b46db853f07ea0fe4222409b9b8612fc6cd8dbd0b4237dc80d40558e521c8c1cd84cb09920fe46de867121b500960008d0701920c540578db91aba36cc39184d91b7a168469d400d801a0c141818d9e801b0f546d940018ef2035c0068fdf001a035c3bb87750ef204f47e4800d0002035c3bc80251fb23572012c0550002357c6ad82750eea1ddc09e8f611aca11ac012809d012a026c00680450402306c3cd8d95202d04f67e0800d01ae1de47ec800d01ae1de482d847480ab009404e80950136003400080d71fd601547e08d5b1aae06d46b58d511aca04dc60d84750ca60fda09bc4d902c900960068025027a04dc06b8d54827b003406b82a902ba104a09bc02501ae1ddc3ba8779026e061400d8497015a04f209bc02500aa1dd43bb8f61001a000402287290e46356c6b28d5f04ea0bf409b8c1b012219c42618653219622bc81e4055801a000406b80450ef20c4c7f583db06ca3f046ad8d5704f204fc02a87a511361f547fb83030616357485d8d6e804b003406b87791fbe00947e082a9817602e4006800120e6355a012c0251f8200046ad82fd0616357c0278d6e84031de406b905b001900967e08024827b1de406b83d700190096012800d078a00046af8d671ab604f425f8da4827b09d40008d6700da003406b80450ef2028481e87b708ea357444783210fb23e841ed4025946200360009067001a000406b8777004a04f43cc801108da08040d9800b09a217a47e085ff1aad08063ba87771ec2000406b877904020aa46b242018002035c0228fc11abe3fcc6b780bb098602843d987b71136223c3d2881b098e37c400d83ef07fa358c01490fa827b1dd43bb80251ec2003400080d7008a04f404a809d001613442f68df10a7e0fbc1fe8fc11ac6357c6b28d5b005209d41008050827b1dd43bb80251ec2000409e8fc11ac904f600680250eea1ddc06b8779027a0aa60c2801b1bfd04f63f2813708d600040228d6f1abe356c3cd84c3017609d48038d95000e093209bc7750eee3d8400080d7008a134c85d8df100360ff47ce8d631abe35946ad8d5d005202ec13a80510f4a226c3ea8397202d0096154836b06c20aa40068faf1f82000406b8d6f08ea357c6b38d651ab601b425f80251aa2002a012c0bb008a02843d987b71136223c3d287d904ea02ec00080d70eea1de41b6801901b20b246a280a5004a04d409b813d1aae180c6b4436d800201141b690c9009a35640108029040a007c1fd8d6286db035c022813502560d94823824a86c30aa41b0836b8f323f0423a4361855200347d78fc1087640a400087771ade359c6ad836d0ca601b40008d5f04ea02ec02283690f9d0aa600080d70eee1de426682a906c20c7c1ee8d651fb6061405780db06d50d8615484cd001a3f041b0436b8f0210521b0c7e50002035c3bb8d671aca356c80c800101ae1a446ae81ff06c21a540368d5f04ea) (ReplayFast.packedGroup 6 0x1b54057486581b204ca0afc1cb02bd217e007807490bb1364424485786ca093a42ac3730e5d213e17e86470dda1b32426c3211ea112ce359859c834703140d184b301111a3e17e86470dda3d7c1264417849a1f5c3ef868f10421ab420b843f0ac61a22424c3210dcd210607a821f003d20ee1fd845290633f2c3d59078905f1324229482d83963f5a414c7af0ca1208e19080549037109c29d47f585f61fd415548178d6e1e2a40ac0191f220912409c0c520b1204620083ff0e5d203e19083d890131e347a44805818e054c80748038c9a1dec2f947fd8ece19323f8c12d0fdf1d641bb47e599ba01d23f1c0471f891f3e02387ce8fc301246ca47dd82023d0209bc047026d1f6603590828fab01b47a245db898a176a3e9c7791ecd1a7639c8f4a80a30114028404d808a0132029c04500a51a6e3b7869a8d331dbc34e46978ede1a62317c76f0d2d16963b885a488831ccc317424b808e092a155c06b0555059e034816682d701a40b5443f8092110203ac049087d019e0338074887b012421e444580921112221c049088509460238250849b011c126424f808e093a1aec73706b9148e39a85228a4f1cd429345258e6a1492290c7350a410abe03582ae88fb01b423e43a18ee60e822d4c7710b51169e3b885a6874b1dcc1d243a38ee60e8a28fc7350a3d1f361de8f148f970eec78246318e6618c2315c7330c5518b6399862c83ef1ce40fb47c7912a22323e1c89510c91efe44a88408f77225442e4649914619223dcc8a310591ede45187c68f6b226c85847b3913621da3d7c811101d1e7640888028f3720443fe479990221fc23cbc8110f991dee42b88548edb215c424476b90ae20ea3b3c85710611d9642b87ca8ec72224439471f911220ba38dc88910bd18e645686388d6322b443646af90122202356c80910d51aae427887e8d53213c4344695909e1f4a348c87d10991a3e44e88148ca322ac3bd464d91521dea324c8a10ef5190e44f877a8c7b229c3bd463b914a1dea31cc88b0e35077602381dc8c6f173c7be4635817e00bc03246038ee242022dec74f1f2d16ee2e78f828b731ce43b545b78e723d322dac73b0c6d168e3ba86aa8a6f1cf429b459f8eee16da2cec7750d5d15163bb85b88a871ddc2dd453d8eee16d229dc73b0c6914e639d863c8a6b1cec31c45018e7618ea24dc73d0a79126639e853888f71cf429a44798e7a14ea23bc7750d5911d63ba86b088e31dd435443638e7e0d8a237c7390ec90eb63bc83ac87531de41d4446d8eee16f206ac46b01a910563a78f8a86bf1cfc1af40018002344a209c0011a210fe60008d0e87ef000468443dd8002341a1eac0011a050e6e0008cfe872f0004685436d800234521b5c1bf028e3f5a1b0c61f003d0b663c9878a850322243f74213837e053409541f78b061d443b141578bd217ac28685ba82a31f0c3ee4137861206dc1ce8fbd079a1f64447880481ab3fe400540b58832103203dc809105101de0198f62809f00c483d4011803610e2005cfc10015003606d801e8017003482f800d00161e6402790f6801b002c3cc80010e3e1ddc391877d0efe00340088d0b1bbe36cc03b8dc500f60a4c3b28d8f05e20d7c16680b50b4241446f140b595020e24566407b8022003400081511a1501de0008d0b018e1e6438f87230efa1dfc14a8077026e363c17a802f00ca055c0a98de10ece0d7c6a7835b1bca0a1c3af8a1880230034005871f0eee1c8c3be807b016a07dc06a82930eca436479d871f06be0e741f08dd10b4200420fbc00d01aa05467aa81f720a9035603d800107c2342205ac00b0f3201ec1f08dae80f7003400587990efe013c03d80d5052a01dc09b80b505e904de14a80cd200903561ce80011a1e362c68b407b801a002c3cc80011a0e0a5403d80b5805e415203dc00b001a00043cc8d0700ee0a5406683110efe01ea050c75f16d501ee17a834080f306fc0574077852a00ae019905480231ddc3bc8be507122c0a006c00d00f6413a006c07b026e002c03d800d00220e746c582131bb10096101824080231e6403b400d801601ec00681b70f3200447f9877f0eea0c7c01284cd0dca1ba4375863f00f203541ce836102a209ac14982f101420a0416c802b016a35dc05b8d26816b02f405a8d3085b3032c7ee428189760a02050c0491b4d00ae05087b311361ebc16c8d771b1a34c40c5802b05aa01d216cc2d91f690d863c087770efe1dd43bc8031005e07dc01a8d49096e26e44de8473136d0546065877700ca13c42f281210bd103566d78d7519e236dc05e815080f31dd418f84cd0dca1ba4065879900f201bc01780af06c242842d080d521290d8612d811f00c901ee03d800b0622073406b415180920fd46f7407b80161e647f980010eee1c8c3ba872b1b460d846858ddf1b6635e46f18295019212f42d0804f0b3e352c34988b500f637747a28823113a1ed405080b51a6a00bc03281511bc215742a08df486c30d841f18d7e86c3002c3cc90b70b4242b41f18d7485533fb4157402589ae0f72005c0250016417a012c777004a377c1548f3b1bc61c8c1bb85a10002342c38f87770efa119c6f087671bca1d7c5cf837f029a24fa156cb9d070232aa154c0250016413a100c31b0dd105960239014826f43f46e4402580164364005813707c21ddc79d8024826f))))) (q (q (q (ReplayFast.packedGroup 6 0x40ce30e801e86f7244447f837b12cd3db61048f6c80cf0c241b487ce809b02cc033804ca06304fc05c804ca05f13442d885e8a0231adc30f848508e107b606681ed03ea0d041a485cb0f224042814c66b0cce0dd43aa81328dc7080c13446e18dc202b437150278aca15a42b58c4c8f3f01a4024854103721e7c435502187720d347964fd18ca63f4280fc5d1035939162e684789b0f13fc28f418f9b0e17e20c4c18f0312391280dc5cf1a19406629d90178e5a11e280ac64b04ee0bf405e8a51088a00240078fe89e1b0a9c786501383fe1f8a652c3031949404635f878aa01f18442da50098e7e3cca337c60b0c5519ae33787250cd5401624384709373003c00189b8a0071aec29d4ff989fa147a7fbc2e306813fce2e2878a9fdb18443364feb8d4a1a9c3334fe985fa1f8a3f0c7e104993f8e396820e9fbf0eac1644fdd8b8a06b27edc1fb1fa30c2c1264fcf822a043c2e7847a9f9b005c00e8fc99e2612627e2c6dd0c32199a7e1c3fd091d3f062d0816a879b06ec18683cc9f7b143c7ddc40b0e5d051e0a3812c9f670c0c1284faf871a0e1c50c490d872224327d6c4d30d42102c2484fa18c7a1d8c317480190021db42d34f9d8ec6211a4e4cf9d1f4222fc07589c89f43039c07689249f3b23e44cd80e916413e6e448885b0c553cee03983c31e753e0e3a187609efb14147b3c7590e5d3d8e41784689ebf162c7cc4f598c1a18aa7aac1c11b09147638a851d0881128e1e184a29ea71e240d481a7006e022a7a8c487096d3d36308853a9e971d9c43044a380e618f438f84a29e8b1d642ae47fd8ffa12727a0c6cb0c1e18ba79ec41d085e007a79dc19710861492008c01300213c562c48d349e0b1eec4424e738c921c442904e4980c60a8a711c74b0c1e3cb270ec60b0e663cb269bcd870be916462c88f728aff15fc69b4e0f8ed6147a705c4731e11380e2c685369c03018c2c2844f08d137f607f81aa9bf703940d54df98b8e15d46864df7897e1b3c355905c9beb19443cb81949be718343164def8ade37b627f85209bd313f42b28520907b1e6c41e4de78c7a1e843774887910e18f26f2c63d0e3618aa6f1c7630d2d275e25d89d699e333c434b43a18ee60ed41d04de18c7a1e843794ddf9ce63a3c0c58e509bbb14342a147a38f4614826edccf70c75376669c851e9ba31cc43b088911b93216c324870f0c59371e0c68e489b8b0c5c10482629b87033414890049b7f0c44101829104c50e8615386430ffe0e826dec20d0e5d36ee397820d075d36e642288510be936de2f580a309f136ce06884f89b5f12fc1fa8653088936b632984429b53124424b85c31abd369e18481bb1ff509be13781fb0435369608083629b47030c172808a9b3f03346cec1c1015d366e10282c09b2f006c6bd8f130221364e6c98e2304f23aca6cac0c7006601926c9c28b04e60a2470e4d918a1e1554203872e9b1f112400f4d8d8a1a33ea550c5cb0aea14145504d8b8c1a11026c4c4750d6e123a3f4c6af0fd11ec6331826880cf1ec40334d878ef619326c2c319015d360635b85a29aff010400f4d7d83fa0b5483e4d7b8c3635e63ab872e9aef029c05286e49aeb130c32280749ae7071406f813286970e9c7b74343869602941a14d718ba202140d64d6f9ade35c450c868116a535c6342867f142135be5b08a170d062d426b6c3b9161535ae305862c9ad313f42b085209acf171c3c54d658b8e11ea6b1c7531ac31e342374d5f8a1a167a08cc0db02f9044e08c801302253576212849a9ab7103c28f4d5988f6355e396853a9aab141c7cc4d5386320f626a8c5df0921353e283847a9a971acc3c54d49818a13e26a2c47b0e4e3dca6a1c7bb10e135063c6878a9a7b18f43d086f49a7703140454d398ed6193269bc7511ee534d62e085070a6d34c621284789a5f20d442d862b0e2a147a696c4fd106a147a695c50708f1349e11b83628d37190c358869a9a43141424c4d178856126a68ac23106c5344e3c8878a9a23018c0ac4d0f8c7a1d8c34c4d0d8a0a14da685c58708f5342621885009a0f08dc1af4d0585720eba681c61308e134062e184870a7933fe2e28cfa99fb21442f94cfb82ea167a67cc42b1ed533de41b852099eb1e5c3284cf38c2e185400f4cf18d62190a66ec56d0a4203940d681d10bf1327e283853c867b0cd419e471d8e3a1e2a3cac1d10f29306e118835e97e7115423d4be3a0de1d825f0c2b907510e961a783a497970c6c5e4c20505852e764498870960707640c94ae189ee02ba565c60d0d312a86085853694a713fc2d44a51808e207c6f58fcb1ff6001c12647b580da12fc3da4a31802608f24f5c5c30a85279e1ce83cc93af0fd44dcc07502d201424dbc1c3019e36d245cc02901760a3402848b58c3211c2457c5cb035922b601780889157071406f817c91531b1425b48a78b7207ca452c72f1eb2007c30a8244914714342df85dd0a79153e09581330a9e0562450c75f0d1506060be818101c614f244fc1bf03e90d8631083608cb3196432f872e913b0c4c1a3489b880e101439742a980d60c141ce82a8912b1354229488f839602ba446cfff10f9222e0e6812a91131adc2ce48818026019243fc6130a7521f61b481dc8e071c0c380878a90ef17343c54873875e0f5a426c1cf109921b62bb85051f3121ae1f8843c90d3) (q (ReplayFast.packedGroup 6 0x1fee3fd879b0ed619443888524969b2d3c88b8b4c99ef1dbc67b4cb3a19a0a94273917922ea11ac65990c121ae42f463250d78e6e314c88b8c511a1e426c30486c92222435a659d0cd07724334273917508d643cc8c0855f101131f68c1911718fa158465951839962158463d5181854a460485e89ef217a03b461684110a4e20e438f849ca303335415289e522ff1dbc39b80ed19ed34e669c8526a1e7433423590f2a20313f46ed50f3854a43ca866c2a509ce45d423590cd220145f62088ff8a2f71de46bd50cda19a2d7a8bcc403099e12428bbc38f1435448e5a99123217a2d728bac5c502ea167c1d787210a2a102415a916709221e4405380ab003e02040d581a901f607d28b9c379170d296e1c28a5a973f0de45cf4a1994320df457f5137a26e2caa8b8c3d1075145be1c28974a2db1de4253870305e545ae3b7860d22d33d6c3164fa18ede18347d051678ef21e2a5fecbfd13da0584653516583b2074c4a1516381ee007a89ac39112c12e767a08b9d226943f63988d0f0c1214ea85ac747172d01fe15a807f22c6161c87e8f132169458e27385cd0e7a1de43c58793056a01fc87e8f131ebd43f600b8dfea123007c0879090a17702ac1ec400d88f614dc1fe800ca16b1734252847aa15b0ee485d4d3181b6043a158c7310e662d4a03fc5070b9a167c240848300fe05cc0b785cd084a11e42748109015e0ac400f407f8b9a141c2cf807f216a42b406d8d3080ff1204241807ea15b17342128f9908f21634087407f82f60ad428385cd215a007c03f843308f2034487e5161815604aa67ec84519f9282e1c78a0aa2bf0e1453a515d9f062d6a8adc381176545661c38966a2af0e045d85155870e257a8a9c7390f1e1e2a8a8cf750772190a8a7c50f003d431639b90c519b545361c08aee95e70e04579514b819e077c057514984b619aa8a3c1c1075543b60f2811499bb131c29d840b092d22662e88891113220d43bd8cdca14f1cd487646578772429a136c26d0cad451629291438ed621828a0c33b053543de20583fd0a7542e618790b8841b083487b513f8eae0dda89ec3b921d144ee1de899ca2730ee48915137871231aa89ac6791f0544ce3aa8666a2631cb4392855ca25f109c7a6512d881e14ea895c22d0b6944a60e280df02fd449e3b780ed0c76343c3fc88370c121c5438b835d0a4a08442078500a24b0e0457a5123877a268a890d0ef16bd33de687863b0e2a33da88fccf5032d44763b58524a237182c3398de4a23308b429c51178c1e343a88ac0d10691444e15082e3053d44463a78666a19b1cd487490cca21f0e141bc8a2ea21b03b407588c68a231444397483389fe294c419851ea2170e246645109941e0e3c5a450f38e6e43bc1dc90f2a20f076469b510586f22e52881c385071229b24b5c38f12d5350639c8d40a203430485f509fa13e2d721d2c3b3074943fe1a68e2290530ee441483eca1fb00f417b50fb8d96317a87cc7610e8a2cda87bc2050b6943d61bc8bc0a1e742ac87550f1870226b2877c38919d926861de89a0a1db43345af50eb8712336a874c3bd1349439e39887351651438e0de80aea1bf0ee486f8389196d437e39b90aa9a1f1dbc68750dd8abe3e2286dc7250a7543660ec818ea1af0e2462a50d58712318a868c76f02b6433e67a90b0a19b42ac5aa50cb8e121922864cd430c5943161dc90aaa18722443b050c187720ef44cb50bf96422c9485ec733215542ee1de899ea1730c6c38250b788b619aa85ac01500260b24054817c95f70e0457d50b395fa0e045b049218ace2482858c1d9032142b61598179015d42ae3b7860d1a1d37d639a83c101da37d2582c7730ede2c12854c56d0ac22cd2853c3bd0762264a851c381160142860de81f2a13f0e3c50a509b8ede1a6a84cc76f16bd153e0e6854e908308bc42042a9836e0aa240ac0d910291e7e260879e9b4f011c6d34db7899636da4f3c30513cd1a3e13b868e8a931d142a44f95876e3e52066c0cd113d3f060dc8fc09f5f0e447d74f518b863d427bec73d1ef909be013826e9b5b130c6d64d9f8626367a3ecc3050fb11f5625d87d48bb706ec2ed4d0b8b8e342a840c5c5210140f62e0903ca05f07248174147837e051a84bc6731ad51ec618f87b09b1b17146c6469d8f1e1a72681c6b51a0515fe3c7857e834700dc0d14f29862e3ca284ad06f211a022a849c4930922141c848c3fd08f133ee2498491003a102467d82c683df053c0f7508d802a005c844c2c3015a1242841c6530fc142060ba8544a0f7005c83bc4c7092141d60ba83aea0e741cc045808f014e40f42495073802e00dc6958494a0df029405382c3003a1242835c6510f2e064a834c21905bd40f60ba903ca0cf18f438f849ea0cb0cb479082dca0c7165c7a44de981d637a2830c57708f535162c58d44a0bf0c4413342658406099282cc6130d6a16d26c4cd890b45415e1489060937304c443281588fc326e43f04fb383fe3eca665c67f0cf2332a734c4111b1515262b184fd0a91371e1e083c3151906260c48dc71cd1414e2e38536a0a31d243a28ce6a09f1d5c3088666a09b0ebc17187d2a09731742088c26809b008c02650478c623c1678286f0915b02fc4564031806203640a48110a08725fc4c28411130140fe1028240a07b141c2cf50398392046281bc72f1022) (ReplayFast.packedGroup 6 0x41ae39a910117193e2e3a88f8a9f7714347a245b38b661cba6ecc7351bb1350e39a8d430c993d2e03782e080fb01f40d490ed0355350e3b58de88403139c1004b17867e0cdc0574b0d8eaa113c2ae47959eda0dda38fc37916dd127e2508f4b08810836039871e8403083483a879513a21e5463289cd0f2a08042358b0d0e6e127a586c76f14fa2c3459083c300e61ccc83347fb87122caa24fc76f078219343b38c0b093e2afa3cac20d20ea1fec4f789cd0402083483a87fb134a1e541df876f08d6271c4cb89e48f2b1cd4235897f20860ee43ca499788221cd4326863b21561d9c3dd84a105aa39a23fdc9cd0402265c58b80ed078211ac5728c2d00e6335438fc735043210443fd84a106ba1c7c389863c996710247dd4b1788d6426454483c3139a2c5a4cbc9cd132e0834100838919661cd43b783c10c9a1d9c076846b1a8641ac24fc073093d41ae39a8c1f8ede19443cd8c331842307c6fac75308dd350e39a83c10ca21e5c07687910f1a0ebc0ad8df500e642c460b4cb3878211ac5598adb0e6a32ca67dc5630ada31ca38cc735043245ac1ae87190ebe1482659c4110f29265e4cb89cda1ee41da4cbc20108d61cd45aa8b1b08221e541e18a8e8f2b1dbc3fe47878d92199a34dc07320cd16be659909502ea36340d48147035508361008cb3041a1de42d7869b132e1e1c4e685c51a8243523c3c3890e6e3db4152917908d61e5455e83bb0f0d265e10089970b8a131c67d469b8b5e0804659820d1a86319439b8f6d054a45e4235869a9a8711ac10082a5196608342d78d428d371dbc1e090bd222e1a6c62886c90cd5350e53e83c3217d33de3dd8e6898fb350c7344c1f95662dec10c834d06b92d3654483c3162d16be1008cb3041a42547b682a522f211ac3ca85af183e1cd45a683b919da1e1e8558d0f2136278c304860f0d9217140ba8787199d2d365a68b5c983f16bc1008cb3041a42547b682a5071245e42358b4d133e17140ba906a969b1cd45a683bb150a29ec4bc8411159617140ba81ab10e2167c072883709f614925a6d09b1a1e42ac364860913362d342e281750f0f19c4393859e8b5f08042d787951b8e32cc8468187022e0834152917908d6429c3c38cec8f2b1e342638491003a42e41614787877a1cd4152917908d642ac3c387950b7e437c687909b222e1824364911119611e5607683bd054a1de42358d410e6a42ac65b8c1f0f221e5467b478788d60a941de873521561dbc07681d918fa1e1c2d58c1f20de445c67b86510abe1e5c20a819700e62b52837c3bd21561de41bc8b751a1e1d4c304872e983f1dbc56c8c1f0ca201cc3cb819698fb07642f7846b054a0ef439a90ab01da061c84a906f1eda1de463e90a11a8238ac56c8073183d31f623583bd0e6a42ac8bc859f1abe1c9c396840922fe31f424884d30ce1429e0c387352132448c58b90ab2136343c5a686c90c124442844c0731e420b7a2d7c201196608342d7506b8b3e102483b45af88d60a942d74b178e6a2c5a659c0190036422258bca89169e2c5c20880730c9a1d9c250420da11a43dc106801e96872a2458b807320d516be1de8389214d0cf601c808884031de4100833d1a8216bc1d74a5b94b645cc5944a5b8712453219ec33d226d26661bc8baa92d719d47c1433da24225ac2739175040211ac19e876f0e6a26646ad873b134a0ee4326863d0ece1c6c1c489e3138a104465949999332276a19ec76f09ce08041de8a5b1ab60ebc39d815b02f22d0c6fa806f067a0bca5a1c46b230d0cf6263833c94b725ac1008b43231e2856884838914b525ae27385ef168625ac676838922ea28524b5c20109ce45d42f78b43231a463c4b5916f134525ae8c7838912d54636100918ca31f0cec11682f0a31b0ef43b787350ca246163cb87af03b20ef41d783a902b60f1458183ed00de0c941794b438402139c8ba846b230a2d0c660838916892d0e39a876f231a32dc4ed8c17077a2d0a8c6d18d13330e244cc518d877a0e243b7873516822d0c5885185a30a44828c4c38916bd461639a820109ce45d4235876f231246144d189e3138a10441dc864d0c7a1d9c38d8cb2a30b1dbc39a83bd03b2463432880ed0f5e1e5c858819702b601bc1d682f3078a46128c6c76f0e6a2d4c58c8b438c9a18f420887670e3612845a18d8aa313139c8ba9189071226928c5c0c5011146262b68735230707641de9182a30f1dbc39a8b1b16aa10443fe5185864a0fb28c1c76f031d46063b58526996739a42508b43842201bc17a4b258816188a57dc38915f5080665982b509ce45d41008b43230243545925181856a460410082a5218211ac8c187370712445c62e5183a1ce445c59142018f1a460410082e30b6a102c83b4b43968633b42738cb316860e248ba8b5d142b0e3c50a822d0676449e15188ad915a0bda5a1ccb3056a139c8ba8b43230211ac15291270e6a460a8c0d181003641da8c1c38913d20ee488b51278e6a0f0489351818c2216d429d823921fb0ff400f4b4388d6139c8bc82a505660ad4659873b1ab62d0c8ba90e89ab71e442df916696871cd488b8d0f2136356c5a186090d9216d4335822d04c1356e39a911721361b248278b438ede1cd4326876b1a1e1c545ac8b430ada356c87e50f39e7a14ea86bc51502f6167a100c705098e0802866c0630539))) (q (ReplayFast.packedGroup 6 0xe246649195198e44bc60c863d08e61d8c7a08cbf0e9e3d348cbc78308dd465635d8d4097330de45cc51938ea6162c7c451638b9e1cb430b861522c611e28c8c7530b1f163c7c4512f8d82173c25b9185033a44ba8c2c7d30a7144be3609018a21313ec23d45798a0a15e423d502f87122662589c42b0fd117a658984d1205e17a487bc1cf075543be360912ea1631cec360913ea1231cec3bc86c10ba20b62589d03d16261a6a0cac2a5032937ee36084310a7534a66568f09191d2c4e3608b12969f0c7c3724b438ea61e52275c58f09d52cc63b88ca885bf1cdc31d863d0ff20a041ae82df00de37ea4e6c0e5135f07440d3499f8b2e16da3e4c7511f111c7e3b890f689530cb4379420d8b8a41d42d786c10951064e0398d2880ff1de481b400d801a4424006869b001a064c100846b0d7a424410687c916762d14158899f151201fc35e82010b9a064c38f8a88933f1dc41dd86431eea3c244368b308f93064c100800d212243ba275c0ff09350836106800d840217043e485070b3e435c81e84eb00191f26100873d0b8246143c691910a0e139c2cf815b207a064c85689cd0f92267c5a28b4f213207643998b428f9342b43c685c10a0e167c0ad8cc30f920de46fa89ae8f931cdc5728cd504321f243cb90b08f9303940738d350b1e25823cbc7c90f2e1fe4328871306b946160c9918516bd464635f9166939b1aec4e65185832643ba8b6c6bb0a7142463c6873d0d7a173489f84c7092e007400d801708120ff4848858f08f5064e10081930f1a162c7a45123870e24fa85ec7f90e2e0d7285dc3bf13191e563ca83a8a1271d5c30e872ea0e70f641d54f6584322baa043c0370186021a38fc73d22d9064e0c9871e96071cb43938b02941b0e3c5064b4d969a036c1d74e4787762a1a6bec3bb1505356e5478b4b11fe33d61dd908c99bb0ebc7b283aa985302b485d4be39e4e1d82589c43119b92c0e12e8670886f1cc45f14195878a0eb20c9c2010a0e17042cf815b21ae40f40c98195162600345b28b0313ea1cdc1e08cc90ede33d421b4b038e6e1dbc1dc8c330c9a1d946648aeb13ea01cc5814b13832a2d941008195032640f41dc89f50b8210c4283847909d61cdc072859f02b61dbc8678cc89623185c11085b4832b139c0ca47e98d763d320cac19507121fa20cac389032912863a18c28832b080428385c1207a435c2cf800d0e62064c0ad876f08d60ef432687650ece12840ca8b03163601cc54744a1969610de1de86bb2162039423c843707fa007c24fc617044a16d20c9c4e71622080481e8d5b0a0e170486b859f0942064c1dc87370ede003424f89db131a086431d87bb1b16103c23d855f0b1a063c0ed88c4893f080428385c1207a435c2cf800d162218346ad84a1032611ac5898ad1182e0864039849f081e41cc23d84790b1a07c44a5810f03a6461c7234b138a0e17042cf815b23252c462508cda8327056c3b7846b05622a348818b1109d6268c5a982b10ede2d2431d864d224607643dd87650322064c07282d508f2103c6c54b119346056c0068b19169201cc326876516052a163aa872e89430e2425087e9840240f44d244a19ab6080481e85070b82167c86b839509ce440c398815b0ede1bac235800d0c76193444987bb0eca1d9c0ca8b0321622a140728fa1217a14dc23c9093060e157c20784b912d6362c36787e91af900362638491003a005c8488589001906565418b1100e612840ca840f01ca11e2542cb1300e62a12874c3cf0751356e35f82010e7a356c81e90e9232246128c9c76f0e6e0ee432687652162039407385370b1a259a8c2c76f07721cdc328846b218a0a94664918513e946461c490e8a31b1d5c81b50e9840240f439e86bf1ab643a28c3c5c10a0e010401e8478a1d30ac435f876f08d643a44d28b55169642f432882a52309460639c87790ea61cba106c6bb041945fe1bc8b7ea2eb0cec17b51739eb2383e7078860a2e313fc8b7c4fd18dd440e1de83bb12f143fe5bd90ff1851427e881909ea29b10446ec513f8ef23cca47ac39111e944de1c888fea21313ac34d510182b60a941d750f789fe3762876c4111a5d42fe12d913e86af0d5c79650b987761932853c073032d419e2b68ba2969b0ebc8b8817e93df03a447f420184021c7e273869b898e124a106d0f71bfd08061068c6504021afc35e90b9041a27445a689ef07821dbc39b8201041a11ac833869b0d7a302435e87831bea1c7a833c6bf157d2d361c489ef841a2caa4e3c76f132d1c661528aca841b080435e86bf08d642e438c89ef0d7a1aec35f8cd5138e2b9461683c101da08324e3d09916991c66235876f214e42fc1df8719132e080435d86bf0d7a42e44f28719214e271c85f4c1f8d52207a4e3c073077e1dbc39a846b20cd1c6610086bf0d7a42e438c86bd138d1c6685390bf04021af435d86bf0f06308407683bf0ede1cd460f864d0c761dac3fc8718a1bf460443050d5842e281a85fc2010d7e1af485c90a70d7e42fc86a898f08220f043b7873508d61ff286ac6bd0d7e2aca85fc6bb0d7e2b6a853d0a704021afc54750b98f1216bc83a50a788d6080435e86bb07761dbc58d899716a942861c489b2a1370e1c496508d83b6063a254c5c321ae12040ba90750b3e1cb43e983ab0a0212a421a81a900fa3d52837c2110b69) (q (ReplayFast.packedGroup 6 0x477487f502186f22e22320c15710e6190478f90f4939b14844e68d369e3f21cc3a786110bd246048df81712129190690085e916621cdc78f8649110631945728ceb19c232a45e0832d0e9613fc37a86f30c82408278fc5e90ea610d46328c2d1952437478f44358d8210d421391cf0a7548063c68b310e6e19348fc876d02b607dc6548603191547fe6058c4518be31a48f8c4731e8147a66a980a303823d4a6a9c3af1aa60eaa8e6c32d0de1470600a8019022932562178534951b145466e80150229055e546873710e617a464a8cc315a61dbc8fc8cc7065a0de45d691bf075647642e2820d078a055c0e88828a37f1d4c66e91d9003a47043c181f6a30b1b2c65f4c95951a1b042139184951b05d464a815b0e6e17a41dc8a8d0c9a1db4661910ba0de313a84ad1971e9a425420e8516a12b18447a685b51e7a113c101866ca0df30648ee8c989eff1d443b44e738f1a07da546c3b902ea325439b88730ef21b042e88d41151a330c32486510c9a220c3cc876d198e05d421a86c102b62b4c64c832d239e294c379869320de1f2a546c5e9189d206e360881a90e717a47bf8873151a2d2487383bb1ce521ce88585e9167605d48df91cd1efe171439d820d0baa439c3bc87930f16055c0e891b521322cac2b68d3682af43dc3bc81a91ea6029405383ab10e642540ab510b96963dfe1c483b922161cdc739d1bf0bd22cec8e6820d211a1cec3bc85c50f261e2c0ba90f70baa39cc7bf81d11ea60294839508d8ede33b2739c5e918d605d42ea85c519ba00548f080e51ce61584648850d0eb24232739c5f310a220d473951cd82ea47e25aec4d1092108360ba85c5041a151259dd1f1167e17a48f891e9165246fc58c8b491676439c27f8b5d08e62a341dd864d0c8618f4798876d0d621e842eb8a53166a056c8e691f916c23d041968b590de6113c3649132a3fb18448f951e9a3e217a45a58b2b0ada17a48df91f121ce2cac59d91b50c9a1dac3b691e8a3f703ac6f751f98d7647628f8d1bf071232bc1dc91f923f633b439b8cc90ac246a4326876d23be056c1d782a5186611cc88b91f1192147ee8fc8737235219343b584ff0a42039438f840f0eda477c8f3c15b23cd47c68f88ce6a3f317a463551f7840a46728fac6110a693c7e27f87710e6e193438f876b0eda103c29080e501d6479c0ad86031e3e25840918c8aa3e7113c89951f1a39a113c3aa866d1eda0eba8f6c75723d947be35d900ea3db113c33651eb88e612728f4c4ff23ca1c7c290815b081e03948f3d1cd0fa6337428080150f1247828f2ca53163611cc5af51e389fe169a8f0c1a70356030404551df94a630cc2398ceca3bb13fc78f4c958ee21dbc64a51db8e1a37628ecd1cd0fa616d28ebc73b0c2235e2598c76f166147561198538a3a70ee41dd8a8c94130e041c78a08a3a31d1c3a18b82886b17443608017010610d48cf51cf8c2e18548d851cd8c2e337208ac1152365472e3a18c5ea3930e1446b51c7899617aa8e2c4d10bd5470e27e8dd8a383006428b908c8577083c15d80aea37f42c427387928bd310ac2f446378b9e03fc31b8bf5035529ee1dd8a7a9e23173c2af849b01fe3c445a48b350ad223f28dec60f0d961a5a59dc7710ede2cea8ddc8fd06fe2bfa2f4c5cf0bd2141c81e817508f6150c87b84d10aee17aa6abc66d0cce09643724d4582163e422f4c5e90b9e162c6a2847b0f06355a8dccb3f0bae2cda2f4c5cf22c617a28dac3bb151d356e225866a95030eec4fb45e9950203fc2f4810b1ab542461c888f69ab72d946ad8f1195122d2a6add09916ca1cc46ad4a8b87762a2a544c5730ace23ca540c5cf0936466c23c850b0a121cb48488a890bd246cc0ad85351e6a2d9484c84fb0abe1cc4540889121f23c4434291b5236f08841198f12a36b0e444644f1187223c428d9d1ab075607040d35091a1222a262e786bb0a761cb430b861508f203dc084801e9503211432483bb151229ec78f8a80a363007c8d7c17119b945868b08492a35b0e241bc8387121d46ae0d381ab018207d28d4c7710ede329a8d3c5d71e614696360853aa3430de41c28a2ca33f37fc25b519d861e0b0a830c6431eea3c7a2f4c5cf0bd2141c81e81750a86134487b85eb20c210c4897c3fd0921423639d87790c2e1cba2f4d12f08560e242e785e9233a32bc2bc8c7109d625042b48ca90ede1cdc56783bf211913ae2e784eaa33b1cdc2e7919d0abe11ec24d850501fe04248cf91a1077e2b142b488eca343157c23d872d09f61dc43218f752342469478f8f1302b63da429a51a18bae15a4798891ea33f322c2b48960a33b173c8ce83bf15ca2bac559857908e633f4562519da33e1dc439b85cf0ef219343bd91a10ee21cdc31e87630b9e468c8d28473233a1e0c8d38579191e3d047bb8c86a34f32447bd818f03b6259a8cec5cf0e761e2c8ce818ea34b30cc2bc8c0ea3471dc43218f750b9e175c78486031a6e11cc0ad81d1034e076c07f891ea34333b42bc8c8b0bae17ca8cfc7710e6e173c3bc9195077230cc676864308e63dd47848c9122c7141483045e98bd2173c3609163096d46762e787930af2406407f81db1271458e04186c122c533f62eb8cfd1e11458e8b1853aa337173c07f858d093546663ab825b0c2219a2897c42b19862b4c1df876f193217a439b85cf0ef2) (ReplayFast.packedGroup 6 0xcbc84d42cf8c1a1bc416782d72192479284dc6810de141961dd87330ca21e643e586930de5251e84d8b2a832b3dfc0ca484b80de41923d7c73316622b3c4a081db0f5e211e1c38b3e8f5f0eec324865110161e642c74195832a056c3bc85d123ce46c45988157128e336456d8c81193a0eec301884710961db414087af0c9a1cdc5aa8f850b1e076c4aa4a8b87722a2a8a8c40f0881251e4a38f850e6606540ad91b1166247e45628acf151e454430151f99f0a0eec3998b310c863dd48fc8b3f0c062cda8fcc37923e6180c8e18b96a3e72e848e1c7531b73165c7c449af83b615a469b4947832a1ccc0ad87790ba2479c8d88b311b7247cc8e183b91662190c7ba8379135e0cb44a3882990520f141c38b43122136e65628acf11da15a430185d703b636e28f9c7330ef217448f383bb225b18f432486430502202c7ba89af0b1e251e0ed89410c0624e22c7c32d07da251c2c749af995a180c647458f90661f2a0cac195225a46c40ab8f850ef217448f38b310e722d5466c8adb0e6e0cb41bc8bb70ea62d0c83783c501fe26bc41441958e6644b47c287790ba2479c8d881950b1e0f141d542df84320b7a2c7c7790ba2479c39c91f30ea6163c83751f387722cc41bc8733178a2a6c19682190c7a20a414081d105c201bc0d44195966246d45af8b63151e2cdc1968b9d0c921dac40591f30356069c03781d120ca06541f651f381ca03fc6b48b2aa38723fc59b85690e6646e48da8e2311fd44b62e891c30fa60d7c89651e78d7a35028f2c60d0d2d470e2e891b32362337400e80190a2e14ac8ef4dbb8ef236ec66e411599ba00543e985150a0e17141af8114a36346c410651c19a7606a2106c5c502ea33741d783ab002a0c6410685af8b8a05d42d7854499ff17140ba8cff0a8643dc8e251b18b8a05d439c87792386473c8e087510a1a27ac2418dbb236147068e091c30b2e477e3938f88a3bb1dbc7ad8f58a3b31e6443151cf81f6020c0d55065877641928e1c5c502ea33d4320912d9ebe44b2320c5070c8147060ba89eb19fe120487b85ea9bc718f43068de2a32b10948cd512da3823372564c3bb1591201e26d88069f3b3e7431750f589fe43fa67bccf70c7520ce108835e8e3311cc2088d87106620e40ad87630e320eba85cc6b11e8142c620891c283ef140c0fb508b877229ea837c77919ba0ebc00c801d0a2e36f2770c73322d5083669d89b70351055e770820d02ad17a605385ea841b05d42f4820c9dc3055c67ac1751eed2e763b790b8968b143c79a4b3b8776190c7ba919723b923a61c888e895d302ac27c4947878a0a941d441f78776469a0abc15709ce251c0abc5e903ee055c3ae8b3b0e62313c5698cc316620eec3218f75232e41ba0fbc1f709ce07dc4a3d0b102ae1d743c941f782ae1d7459d85e903ee2cc46328ae50ada1cc467a8f9312c107de0ab875d1676422c2f481570eba2cec59881f7188a2b3c2b6873119ea43d20fbc5e902ae1d7459d8a8d166207dc6058abf18d211cc8e78731065a0eec3fe8d3d081e1a1429a8231148507de2b684ff0e6207dc4a38ab3149f0eec8f349478ada13fc2398cfd1dc23e4c2b68b9d0e62251c47681db140f17e48df8852928f1bcc67a86c9127247cc4ae41f789fe30c457483bb0c86193438f8f750ed6103c8ee91950a41055e0ab81f7140e2d146608f851836251c1c68a58940f07dc6768a0702ae2d7a503c5e916623e146328ae5140e25820fbc15703ee44b459c8c971f0a306c49d838d149d44b60fb8caf02ae2cfc2f48f85166231145678941140f1cd42b78cf48de70cb43798883077619220fbc1f71992055c5a58c1b1f0a29741c6894c886b1da46f741f7886a2cc42f481f716762bac63583bb0e6a190c7ba919723bd07de0ab85e903ee2cac7c28c1b125a0e3452141f79662055c39a84ff140e46d458d86431e623dd48dc91e503ee056c3c191d8940f422c7c28c1b225a1de41a191f91dc2281a896ca39071a247a503cb31240a175c39a873b08e6281c2b7893911da0eec0fb87fd0f0644b2770ca8d239d281e9048a07149a0cb47705209a4122b141978ee0a4132cc41948ee119ea24e2770c7510b061cbc770850f0929481639a92051566247c1dd92078ade388a902c4ff0e6a11cc79885a5108a21442f9856f077623b28fcca73071a2592845ca8d239e1aec8fc90030b6a05c48455203846214d2900cf93129947fe287872ea3cf18ec8dfc83721fd465e0ad8f76a32b03948f350ff8ed2148287acf931281425619688869eef1f4c1af4f1f9eea169a711c1db1a6d2a36083887384760d8a3b4c0e51f21055e1a981568c8305d42e28a8c8953478401d81aa82af17a40ab8175041b083487b8d5302ea21cc3a9919723b1055e1dc815710e619042548f1f21de437439b8b310c9a1db43b484730ffa3c242078f4d0f0607dc1bc8b968ed30de45bd44a99eee190459881570e6e21cc2f484350c92190c44186b10ed247fc25484ff1c460de45de4e238e6e190c3588e23069a4252711c6430d62388c84acbc523e22dea3b4cb310bd219343b68649110646fc0ad8769095332b46518acf0d9612a23b4c7530ed243d27bbc8730f1a3ddc3bc8873232a174432085e91ac6425287ac603181e477461f5095a3f2056c84a90dd86f22e8284ac737166219343b6902109fe)))) (q (q (ReplayFast.packedGroup 6 0x1d5c2738b63167217c25a1c389167d2cee1c490a2960727345818f930ada2cc4398863b106e43d41c8894096730f143ca4b039f260eec567c39111d92b1e1c08bc094a70f64190831d0cd527363fd87fd9f260e44496464185be05d43e9864106be4622320c2df0c8215b40ba83af054a1714398876f19ea16ec31d90ab106e11ac2a1908109f617544e6464182ea1f4c1af87fa85bf055c03e8cdb00fa332403e82df15d516a65b28379178d0b7e03e8ced00fa2b1c32082df0e6642341dd863b106e190c7ba86510f322d94657821923f616a44b38c330ffa056c529906509ce33ba3fec219075e1f4c1528f6d0ffa0b6c53a832521990b7e03e8aeb00fa33b40ba83af054a0eac03e908d158e19040ab85c502ea2d941dc821905be431448c834d08d630cc5e389eb21020f4428691c68c8301f45678cc115a22b1c399908d19ea325c3208b9d0eda0d7c10887d302b6294c83284e719892bce20890df1cd12b3e563807d15d601f43998cf5159d2b962878d7a959f33b46578b9d0ed63e4407280fd1bde259a563c07d18d52b061c48b40955f0e04541c38915ed271e1dd87330c92220c33f8f0e935f0eec33f89998e6620cc8b5499793322d222f8c7330ee20eec324880b065a17c41f6493b87122bca2f8c5d1065a1ccc1dd863d050218ec41b8649110613fc0e885f112763c3a425c06308d11bce2088e692286361a2f8c1d1173a1db427f85f123c61694379815b0d26212c0d4493b8a42147c07286291e96407a169c4ff237d0b3e39982cf0c92190c8b588830d621bc416691e4859f0b3c441885b10de37cc16991e4925f0e2458f49198e661dbc67b4871854a0b6a422c7611e4e37ca320ccc1192e2b443208c168f8f15c42b1892e8c830eec2d44435872224120cac219086901f603e819502ae32e203ec07d032a330a2d4c76f108901f67bf807c89031a041978f051be501f6240807d032a1f1c3d7876f0e66326463c8c190a06190c2398f750b5112060ca87c700fa12048c98640905300648d745a98b52440485547af877235f2320cad30c1a1dbc39983bb127618ec5d68c790f5e2d2a240c481032a2b4a240c919032a01f43e385d123861ccc3bc91e707761dbc2408641173a190c3b686b1127620a40ad887090531ce483783af0e9e0a9441491e492772e6459c49198f8e1dbc0ca891915062adc56088e50772350a48cc733173a1dac6278c79169637a44a6487194a6419410c8b4a8f8f01f439981951f0a21c448c85cf0f8e2e743b69197221524666a288711f0a01f40ca87390f8e24643a98b4307a241bc0b8812c8f8f2b1c55787c7156d24660ca807d1f0a21c43998779173a1db448c8d412216056c8f483aa92331dbc1dd863d050219244058cc70b1e24641dd837f028604e48358b7e92331dbc49d892316762462438cd45032a2b4c0ca807d0ba21de48f38f7702b61dbc3998b9d0eda331c1af821120ca313c5298c988f8f2b0447285650e3119065d48379168d12068bf8b1e8577020c80f407d80fa1ce428681750ea236ea03ec07d022b141c67f407d822a0d4c2e28175032a1de467f820d0e5a145432091e707560ebc66e87d3239e0a947b6831900fa1f1c83982bb0902420426c84d5160620a48f28ad3198e32fc438821910eb1eec84b4829a30a331a3e3c17519fe0ebc15285c5022a0d4c32081950772077c87b81a90a8a01bc2358acb10ea1e648348ad2822b065408a8f85169504560ba811519fd1ebe2818569869a1d343e344eb82b6069a21ad0d5151d06567bf819483ef076c39a8d36832b46c40ab819503ee10d464e84eb184233546408b550a06175c39b8f3089d7055c8d8819503ee32747c28c2119aa32049028954886b055c0fb83bb15b507de2b481950f5e07dc8d88f7f086a13aa3fec2190ff910d63998b310b76190c7ba843515ca382c56244358e662cc43218f75086a2d7c675878d06f237d45e047fd864e0b6a21ac473138e3c246948c3f166e1e341bc8435172d16ee1dc91b489d7422c3998b310c7a1c6c3218f750e722c6c4148c0f185a2acc10c860306f2362c0ad8b7b081e1d4c275906e8ad307dc3d7819523621ccc5988cad19522b3c59f8c130f1a0eec10c863d0e360de47348ba1188a10d63a98f9683ef1ebc0ca91b116621ff40fb87511f0a15a421a8e7312c910d62dd843521922b9221ac733077618ec41b8e730869211623989968ad3358461841f79f0a1ccc414856912c223b40fb89388beb140c8d345698e66076c4d785d70ad234dc2fa83bb10a22b944228e0a935f322c56284730776271c6a28c3e9053303c559891f0bae20a23fecf850f5e46c43fe4829877626ba3feccad12821e346fa837f17411ebe0ca91b1166244b43d78f7f0e661ff45598ae5158a47e454747fd8e660cb41dd86510c861e647ba92090ffa2d7c64582190c06440479247fd865a1ccc1dd86431eea11cc78487fd138e2cdc2078c3f09d60de449c81db1051482658d8c0f0432180c88087caa3e7113c8a447afa36244b459f837923e61eba8fcc5030bae0ee4798512d8e663dfc89650c9a1922afa896cf85032a46c459891f9225a2acc5728ac511da4816239856919f944b63758b310776465c89651f998e22b3c4a083bb03b615a40c750c98ade1c6284dc955070e2d5221acf850b76259421a8c6885af) (q (ReplayFast.packedGroup 6 0x34367018faf239123267d7838f119133d667a837d06fe235a67ac90f071a28b2465c39107020e3c4654c8d872224425cec16f0a852b866c9828f051609ec70c4ab581ba1cba50cc0a7015607d2504c1c30bd524fe8bb8b6491531744454493d8b8a14f2494d10f14350aa60ff82a891c714542cf48a58e86321a414c78f234228623c7c38914111a662b589288c03319c4b18565191915e62bc85630ae2238a2bccab50ad62382257cbc907510dee55e8ac30aca23aa106c88b0ab901fe6fe820d071201fa106ccf500fe2e74106837b16be01bc2e5860d095e343424d8b63081e19fc7cd90f8895f1834414873d00de172c3bc81090af214143ac847b081e40dc25786750cfe2d5a2bcd0990e662d8c33f90f9112213b62dd8648895f18ac793915c86f701fc5ce90a283d31d741c8837a83c30a9434c411582ea150a03fc06f09e233d45ce820d0e7a01bc2e5877903c212bc41481151bf214146c687591efa042423d8dbb102201fc311816d114a1b846de83a9079e13b424a8ced15c206667b28b64822b0784676820d03c242345ce91d319ea1ccc03785cb16ca3d9408a878f093504565ce81e1211a066410681e90e66474c5b28f650d8e33d439e806f0b9603fc08485790c02056c08a847b0f1f103c7ad8d8a8c03172c8e045798ef2180403741e980de141c0ba8cdd003a35420ccc20d232a083467a806f0b96357403785cb041a12bc0f48cf50f1e05b40ce81990af23e623c7c82907560f4409645798a1214b48cf41998f0634a40cc41e980de05d481e83ab075e07a46f485df1b0912be1068b9d03c212bc7bd8b9e895f01bc2e584af1ae624f40d344af80de079c5cf41e180de1e3c67a8f8f00de172c3bc91530d8e08340f084af0af10786037820d0f1e172c3bc915319ea1b1c39e81e1033205d40b68d28822b33b427d8387127e045448e4e039f5e23f26a8c5cb207a35442a14cf5841a161c037469988d61a6225ac0a501460f620f0c06f0b961de46a981e1096924f607f8b9e8333172c49e81990c0d2b8674e8ea50d263aa2271c4e315c118be306862e973b3514106493d895e126a2c0c44f0afa11a2106cdfd04190b4e18983d8841b083416989af127a2cc410682d300de1fec8c48581159f0e24547458187120eec33f8733173a10dc3b58391071e1c343a2852111fe286c59b80e50b02079c688493d85a608340378d8d127a26ba4e3c7570cd126be1c48b62927b462433f876f138e16ec5628745086d1ff63b78c6485a7083467a82d30ff923a6581835e85a726bc1698f9311d10b4e4d78b310e660eec31d8f9305a60e4449e49af935e3e4c89a49af935e3e4c5674ca78a1e3ef42064c7387022e2225ac4b503512b362088c32896b172c25a878a8e334084595420d80de083467b8acd1b1a380c38c8ae3194e13fc6c691a918e51c661068cf7159a380c0378d8d0e31380e1068acd18d536362ee8d8c9bfb13c40374c6f870e2ca2566c57f00dd083667b8dfd04191c666578719186508368468c6b041a2b34498908d18661c646398ae2959b2b346374dfd8d3a01ba6f7c91f06fe2dea6f4c16d21ed35f678f86429a8747641704d418e9e1642694c4dd0bd933de272806e8b2b1e3c2ca8f7299531d4c2c8c78f0b21325e38d909698e7318c61583bb229931be63790b1182124c627f850318790b3e33986cb059d13b627684dd015d055e4a1856b18e501f62b38573126101be03e806f02ae325c64cc38916a9325e7c98c3787222552618c381176d306667d8b398ace30da03ec06f00fa055c66d4b0f81fe380a08ac76f20c101be08a806e95130e1c4a54a7f8eaa1cbc527c61b206501be03e806f19911d9e30e82550cd904561c481148e43158c63c45f1a126007a2f1c57111a10b7e2079108840315ac4a6411580de0b7c100811500de313c5a5857124010806100806f05bf35145a542d9883e11e2100c2010ee201bc3998c4f16962b4c27f8a4e840301bc5a58cf519310456037807d1692351416f406f85b201bc59c82010ace15cc2b685e3022a2d7a2f1ca7f14fa3dec46d411580de08042b9855f022a2ce4399807d0be2173c2f18f7b0a0a11ec5ce886d081e1d9c8f588ee8bc7159c3998a891e2246542078b9d161e1d9c8f5420196722d7c10085f11ef601bc59c91368403045459c85f10b3646e43b88733166e16ec69b91a303b6465447f4115822a17c41008b3900de0e2428287590e7a36ec0ba8f7b11e916be031829e822b045416cc38900dd045659c85f1022a2cfa100c06f16720b640378b391832080216cc93b02ea178c6c6420180de2ce449d807d0ef205d42e28cff07560ebc6a9872121ee07042a285af0352080425582d89833045449d406f85be01bc7bd807d1672304e8ac8b64973f46b48dd406f80fa2e7c59c8b650ee20b7c037815b00fa2d941dc87710e66190c7ba8603192101be1dc85cf0e660ebc57582a50ca21e641c3906912ce01bc6fe4b9f98262ce460c82df00fa46b47bd8115173d306603e8b6498270b7c39e807d182614143ac8dbb02ea32ba609c2df00fa045465745e38bc6354a5ccd12316792ce66a285f0959b0eec5664b03843e08bc00f49cd8eae096c30d844b0cd919061c08a1e8be30b7c398807d0c822cc44e6856d160616ec8908649112225ac59d8b4307121c645478b5b1636) (ReplayFast.packedGroup 6 0x1cd439b88f08f3f1864864443d8d8214e21f7c5cf08f10cae36988b481430da405043098636454a182c3051d25084e642895b0aca3172050c309049d013e0658149009e036414980a1039a1fc444540a1819600cc0a4845d08ce013c149807708c6084c05083ef060b0fac1f18ede82871c9c1bb40a181b202840978f8d060a36343af8143126e0fac69483e30a823b62182c0a101b204bc7c683051a5236343af854119210c1674183e11d19028606c853f1efe1fbc835812b015206bc6948eab1d5e0c141f780a11cfa0f8473f40a184d62e7c11483ab014239dc1f08e7881430c0c0508e631d163a047478e8d0ebe1e7c325832b15bd02861b481dd0fbe20840508e6710d63992050c369073a02846c643ef9d120f8474943059d5e1fbc7bf853f04d639ac5cf8b0307de10f47368ebf1d5a3b047598ebd1d860c1405e879e887b39bc21e83e31de110f6260843d103e37ac7e58eb71d9e3b1405e8da69d6f011c18181dd1ff60da405e8ede9cdf01ac0348e6e9cd71fbc7354eaf840a007c2878fcf04520eac1604eab8eaa1d9c8f3801e9cd714fc5cf8b03043e08a41d5850f058215743aa8e6b07c63aac7778edb09824052755c75f0286256c1f5864b1db139ae1f18eb91d6e3abc7358eab1d7602f417d879e8427036410987ef028d420e26190829cbf02cc0284e5b84b60a6a671c5cd0935333633f91dc94cf38f472d818b1cbd1f9671b8e2f1c72130c0fd83f10fc9298652f8ce314c629c43398a6894bf33345338a610cf2297a533c6750cfe299a666c67d0d061a146664ce399c6335c33d8cce99c719dc3408ce2851b0a3483c522586421b92911cdbd058106060e383a7030148862cd817ea0a7161c829521f81c204ca897c4c7225d0e8e1a883a2a43b07240be46338c66481211ec033048608f4361853a913f031c44f4f39839a3ce2172c2eb05ca083a18bc21300264152104c209062e098290dc0d920da04aa8d5d1ab037e069a839c0df20e5486606381f4a42f133c2018452a42b191c7ed87df0d5a1a1a909ca5100ea0026004800f0fc5277690989dd03a62532909c1db03b2231a124c31504923cfa908c3fd16b946be35a91aea41f1314368520d890e27aa905c0d9025d2bb61c0838915d948260828362a40b010412252018f0616d28ffc01f23f303c47c851e988b20a728f3c61b08a219b28f1c67f23b31ccc6e8870b0e1245a255bc1050b1a1262472c6bb04622c4479b85b506c6100401f80f1003d238655b88e50ada23828e7cabd15a215bc4754ab78ae615c455b437b8af20dea6bdc73f1af5472630c8668a38b123429e51c19e160a6a8d1c60d0e361d8c8d1862ca377010487e4d49894e35226f1c7331bc524a6494838506fa2c028dacbbb06f22d62435c4c110d536d606581cf1b6946ce18b80aea36312ec1fa843ca2571ae4309912aa35f184c2d151ad81760142301c1610c052c3e2e78b0ea353163469a51a78856400a3d1c7a30ec1468e8f28211054a0bc28d0c08905ed34b66968890a32f10ac7a651858cc6382a8bfcf910485279e0db89e6a1931acc86448a9810a22a208ac5c50229440e1dc9102a2ef1b0c88c4d098d8234227a8c6b71ea10f762df83dc91c71714471449f8d86127a6a7c5c11a9d0ac639b82b0828f03640a345958ea616526cbc01d1b2d45be3998d369bef01b46fb47e58ca61f947e850d5a1aa01ba8b5c7330c91457e19d8229054537263998dc8a2bb074c42151598a762c4479e5153819e412289bc58920a544d6114835e908713fc074852110863e52892c0a901561b9205fc0bf0115108e30a84230a7536366c68edb07d63a3a817d02f22492e7e0f48b9ea25b202c1f6512384a6083a890c6610e5d443e3ab866c9e3f173c78f801ea2171b4c36d82c8a21306f40c251018c2e431287ac01f02e20eaa828c50f081934363ac91fe914b4144452433585ea0bdc19a82c8919334341c488c8a1cf0eac0e08d5285b70a9c16d4d5f876229e21eec5dd1abd0e6e1fb83dd073543563bc8d1297ff1dcc3b78bfe97cf1dc43b98be6a19b108c2848478a1931b4c2d150c58d7616d2858cddd238e1512855c0fd03e9238e0b988e2a1470c3c162508b861e0c542d15085861e0b02839c1c502593efe05490849b573e8c189834087bb3efc6d582d107b941be10282c6a0d7071406f812a9463006451842ab8d260aaa6f8cdf1001541a61bb8f67839604b25a2c73b1ece1cec2888b44a0cb003420650618e6e439a81ec51701ba3e42819c7251f263e442ae81cd01ea04aa810c31d04c53ebe8e285429f2f0c843744e9d9d3a2baa7c7cc05078e2f1a7bbc38f072223627b2c38f070228ba7a5c5c50a2a05cc7a58b5d0a853d2e2e2859f02e6007a498c93122de310a798c16f0b3d3c7e70180f702e2069c0a791b29d0b3a1479a4f11911e0dda782c6b10d2d28d651783c71469282e1c48a0a9d533b6c75182cd1d953a96070872e9d3b33b41538c049d0b03d47c84e738b3a1b5c1604e1981ea007a409c03b1025154e2a9854d0e5d382e18f8262941b0e24506493f927e0e248af45118eb21442701c5cf1e26007c07b85369a27172c6894dfd86f22daa6f4c0fd06c5304e6098d93871244da6c6c3e107c63a1248bc3c7122d35761c38a1a9aa325042eb89389a5334a41f083eb1d2134a676e83e31d0d))) (q (ReplayFast.packedGroup 6 0x80c6df8dc322fe0bb42318f4c800f001c26680c7006a0c5420b8e32806b133403c400788c639047178e430c8e0c2c01a826b03f6119c71e90af052e38cc3af868b10ce3ffc3d980a1049a093c71a80070d1a1a3a0fdce411c5e191c01a826b0dda38cc14b8e2d0c523f6c3ef86ad03f6119c71e41fb8ebe1a2201ace2f1c82031c81d8e4303f638cc0a6807700ca38b401a827108ba1f920fdc14d03f638e472086ed04ee365422c90af9c5a18a490a503b9c5e42bc71981fb1c72135c20bc0c7207602bc1908c1e83f70534720827708ce38f42318e3707e2192c17e80c700ca36540108e2d0c5207ec20b50af862a031c37f83488d0f454c72186ed0d0d40ee0e08c1e9047192c3238e391046390a127c0bd1c5609cc04b80b1194a093c71883691c6a3d540af84c91c860cc471c4ebd87ca38aa6dac39d02d526de0d9883b86de38d2418c0cb1c25198e3228e40828302c406780cb08b638ac7098e3d1c82050414645fba46217b2184c68d0591027e1f18e3480bf047c09a8365097236d470985fb00be027c71c84c324d6390c75e8e2e813f048c6da85fb00be384c04c84b9023e04d41b2809f242e20ec71d8e371c8212fc85780af051e390c3d2831f06363ffc71781dd1c61027e6da85fb02b2384c04c811f026a0d941848e43097e131471d8e3f013e26dc12f8e2e861318fc18486631c6238bc7d98279106117ee25c8123023e116c71c84c10bf638fa04fc04b2076027c71c503b823e04d41b2926d1c6a49a4067926a813f0d9409a8123013e38fc25c811f08b6499c0ac409f8132027c26284c11c8638e490b845d0c7e198c22a8e131c5e390471b827d215e3f54127430385fa0c0c719903b1c6117ee2fd85eaa4db048c08f84b90982130c71f8e43109a17ac2fd805e9b6b05349348e3508ba38e42618db50642390a02fc0cf00be0562935c099013e12e42618e43015e0c6c18a8e311c6607fc13a8831049549a61f18e2a9aff20446bf512f8c963902809c02713ad27f67188e2d1c660bbc166828313f93ed671583eb1c6536d62608db51c7d307e1f08e348d0f19143148d75183e1a1a412c3f50faa20946f58d74909f011c3de87e300f6003c23e47f7899e19aa357c06b20250cc672086ed0696194c26184671c7a1d7c34588671fe23ffc198434b84ee3902198c075001e3f420fcc4a5225d06be04a864704ee32943ef86af0d1e1a343498e3b035e3d82028c45d1c71001e376864704ee0bf40fc8007000607fc718831905860b2416583a7066238a43fb87a700a2384c4278e3f098a06e41a5484f863236d2347c84f0986131471c8e3f0d1e07fc7188319136e497a347c6ed0c8e09dc17e824d24d21f7c356868b1ffe1e942d8c39105190b16376864704ee0bf41a5806b00d2001c7188e290d1e09341d3831905961f7c16286af0d1a1b321a5c2fd008e1f8c82e8fb503f207fc35582cb1c621b341a58f6f0d1a33720d7c1af013a49ac0678e2b036206d42d8526b899e1bb4323827705fa36147188ca50fbe3ffc35787a50d9a1a348bc84a51c6e22e4934c45d1c2516c671f85b11c51499e2ff85eaa4cb02542ab9073026a053483c8e12a4c70f9471a5261903e1eac6ba800500a1497e1f58e2aa4bb09ec720525b8dda38cc189815ca4b30d7c7c89257807a04424c7c3bb077a263a4a7c391129d2c661dc8b189adb0ec46b648ef91de0e1c1c88b18a1d743ac5aa52558ae215cc62352298d7e0cec914525397f20f1c5de4551976e0f1c5f8454b8aa2152c397525195360f1c556524f97ba245c2b785711991245e48b89108dc71b8c133524d87022eb28e7caeb15a615b455f46e38dc60a8a470c8e1239d492e4f7892ca493156c3974f318b8a3cc2477c91d071223ba8c2c4d7230a198c00e8452a48f412c6675245807e045a921ce6b001949060bc83aaa1b30ef486c51c98da64722886c3af038e0ea24f7d10d13de26925eecb89078e2f625cbcbdd078e2e5a91fc1d91f2948f62828a84a477115429d443d884e10f291cc4fd0ac61482533c42b23e906260c48a66a46f10ac8b151a38b8e161c68b512d8eba23227cec4731f3a16927d0c7331f413cce3628f329e0b07648d1912c8fd70b6c1538f050fd548d612d82a0a467140c2d346299c5a18a471b52318bd616fc2a1515189f61c548a883eea45f08a46f450178b9a10c480b8d08a45b0bd480e82f6a43b006c28989eb243a14f25f1cbe31eb1222e445801ea4570bd40618088a45308a4178522786be3e4401e8eb2a3470f0c32450f788223d62864c391071223e20b4c16900a53ee62588fb89bcb182c6f2508187122cb281cc381136140566248573124d3f3e2b68571128903ae4e780eb13453bc6095801904d13b6618f82a09d830cdc12b82a09d7f030c0d64ebd863e02ba75cc6db22a535466a8894c9d6f1ae430c85a29d670ae415f82409d5f1b2c3774ead864a468a749c73d06ee072c7528f7d02593a364f58e8ba07214f216dc3b505b534be69790c29d070e2447b4e81806e023a73ec6c3046e403a73cc22d0d8616d273bc5cd086211ea737c511003d39b624390809cd7072487b4e678b8614f2732c5870871398e3c481a8817f1cf43bb85c10f1500be01780be9be300e469d4da79be20ff400545b38ef216cc1d7410f807a043c445c17b075521ae26c92248fdf) (q (ReplayFast.packedGroup 6 0x34c00c8e3b05520b241ca8fc100550aa671d8e43097201a417f80470f7a01ec7fd87a71bd61a340f785a1005738fc26a8e390ca600aa0f7c4b908fa0fd41f98e391c6e116422b8e131c823fa413e907882cb12e4069801909ae13642698e391c7e38ec2d08fc107ea0c220a0c6631c5e011c06f8e2900d20bfc0698019078a06dc0b2816702821f0415484b909ae136426987bd1c7238fc71d807b0b423f041fa839d03de11f2154c1410f8205940b380df1c5206dc1e286631c5e01a407082ff00321ab468f8d1b055218fc32c8e391c82156c2ec8e311fbe156434686a51c7e38ec26085a1109d17660db82ff01a6006c0ff839d0d5e32940b584bb0fae166c71d9023092e1a34157455b8d5a09dc13e8e330136384a2accfdf0d461a94397875524621562154c6ad015e05043e0816502ce037c71481b7078a198c71780e101a6006c00c83e50ab60aa471d85d91fbe3d5c718859b1b690aa600d81650ab6094471c816701be38a403482ff036e198c717804701c21ab405783e50f7a01ec1fa86e9008e1ab468f8d1b0d1a11f42cd85590e5e1a8c15445598ab217b22adc16502ce037c714806905fe06dc3318e2f008e006c07086ad015e0f943de807b02821f041e280d30032347c68d8e3f0bde38ec2d08fc1073a38c47ef86a30d1a1cbc23e83f51c72156c18b45ef9c52176424b84910b86167a2ecc0470d1a1a94154c2a91c610f9668f8d1b07ca38fc26084bd1c7238ec27bc3171b5249221f2c6ad1a3e346c1288e3907ca12ec71d43e58dce13bc27b8fad0e5e15642f542518aae0c5a0a0c1650f52037c71481b700d20bfc3318e2f008e059c04986ad097202bc0a08e3f019e035c1f24141898238e406881411c65059e35680b12091059606f8e29036e0f143318e2f05fe034c00c86ad1c86059405880af0992132c2638e391c7e38ec32985a104a2150471e816710f6209c90787d503df1a347ef8e3082cf132c71f84c71c76168404c87c10d22059c2ec81870bde075c0f78e2a84a336bc34785da82cb390c06f8e29036e198c717804700d20bfc36887d920ba024c7fd8fcb0d2237ac128853f0fce38e43298445001e05923f3c53f01be38a435685571c7e176c2cd85a11c76201c302425181be38a403482ff036e198c71780470fb2417435582511c7e1f9c412c6471c811f9e17f920f0d1a1f9a128c6631c5e011c06f8e2900d20bfc0db87d91ff637ac82e8fcb0036225471c865306d2217c12847d9898a130c25f8e3f1c7238ec2ab92168da3390c3318e2f008e037c356863f0fb21d543f386d10972131471f8f190bd51b46346863f1c8638a40db806905fe417435586d08fcf037c71483c50cc638bc00c8fdf1c620da441247d98c7e390c06f8e29036e0f143318e2f008e038417f80130032347c68d872f0c3218447ef8e31075a07fc1ce87e70fb20abc16586931c7620bc357826b048238b410a8bf0905f006c35684b9100e12423f3c06905fe034c3f390230f82423c0b584c3097e166c71c8f611c7520967d987db213a279a331c6ad1a3e346c412811b06de38d4331825b07c20f8c71981ed83da38aa331c82f1c72037c71480e10d5a415405880af098e13342658e3b08da390c71f85a10cc6328a82ac0df1c5220941b78e35105e38e482a8e430d5a454c9345055809206dc03482ff0d5a130c04987c10d2241540578fb5819e03447da5055898606dc0698d191a3a131c2658e3b1c7e16840b385db0bb2150486c482f904a038468f8d1b06ea1cbc093801b0cba20ba412c0e10032347c68d8269104a38e4418c65d0cca1cba412cd1b1a3e038400c8269205a390c31f80df1c5220944185013899638fa412c4c301a6006426384cb1c7638fc72083f50b4201d441288191c623ff48158fc1061311f41ca830890631ab405788310d5a02bc0588d1b1a3e038400c8269205a390c261826104d618fc06f8e2900d20bfc70386ad015e06c4186c0cf1c550bfe00c8d1f1a360be4809830d1c860bfc13480e120590bfe80990551c660bfc41d50558d5a4152186c30d1c6a0be435683d9061a38d41b79012a0ab0bec720503b81be0dbc1d5502d8cb64482809ce2f06070c2c72186ad099a0c0a6d4c4d30d4236a27f4c1451c79382e0ae8e389b8709d48d64dbd89ae1ab418a809a9b2b0c548244d858d9210ec3354b9f8fbe3ffc41087a500ea00140294867829e40b2155c3070555208e13c87e0903b072c1d547b39b7a0b2205ec0bd017638ac0038e128d5b072c0df809f1c551a3e348881c8d0f130c22d8e3887cb0f94715441788aa38da1f2c3e51c6506be0578d85063a0c4c7188e2f1c6601ac0ff8823017606bc7f441698c8a05a4221431789ae114a17dc3171c6a0bec718809705f203446cc815d099a131c71c8e431c7619141278e1306de082482b826b202638b2127c295049e082218bc2ff061a0c5a17dc2fb060e0c5e7198e4301a213346cc424f800e38ac1b7809e83f71cbc40880e11e26145a063c00724bd00d671d802b87ea01d2003c00700560a4c01a81bf029a04c41b18f7f173d00d623180070056095c22e8e39006a390414982951c6638dc1f881bf0d0d00ae18b8e41006a119c71e875f08ba38e42318007005618a482a8375002a3e2453191f51c1629a43228e42806b001c720826b050e0a2c7168e330066) (ReplayFast.packedGroup 6 0x38bc1358e41000e38ac17c831506260c3c7218e351c62191c0d986af09860142058c32124c5025e18d866a809706ec41d40218d5a3532007c27505fa02f400686ad0f4e40d483c800f026a0f7a001c0b91c56012c05e8e330132025c05886ad014236540ae80d7012a390c71c8e3f103e19147e586a90176033471e828f0ebe05a434480210006009c312824d1c5a38bc101829122fd033605c8e2b0d5a219a05dc00d0d5a14fc2a0812d029e38f2050ce13017a38cc04c800d0d5a0c54188830f1c8638bc718864704fa32943ef8821014238e46d690e5173d028670980bd1c660c44717827d062a390c323830f1c6232947ff87a50fb61a4484e83131c6a01a409a80530052105a034c00d0d5a04b4095853f0aae0d9471f83cd0bb604dc1ca859b00d1024e70980b91c56024c71780bd1c660264058826b0d5a3654721864701423ffc3d288671c7a05140298b9f0052105c71c40958d5a02c405e8e331b2a390c0ae80af1c72131c6ba83f51c75024e05e8e33016209ac356831105220a546cc8d9502ba38b470984c71c8638e401380b91c7638ac1fa8d7510421eb4029814510ce38f203dc6ad005501a60c28e28805703446ca400994a20024222400f84ea370c001824a801b0bfc069801b1a3e346c06f80e11c5201a4006800f0056390c18a832106360c7c7198e351c6238bc05e839d008e024c03d8e3904a238fc27b8e3b1f8212f47f7407b801a00ac72183151c660c7c7178273064238d418d8e3110fa00340158e43063e38bc02380df1c520c8471a831b1c620e740ff83151c6602f400780ad00d20bfc069801b0fae40d48118ffd1ff60abc0b584bb0d1a01ea049c00d0056390c18f8e2f063638c40ff83151c6602f41908e35015a037c71480e105fe347c68d863f0cb238e472082770bb20544126402b801a00ac7198313061e0c4471a8e311c5e024c3eb80950c7e0da47d94095801a00ac71983111c5e037c71483131c6a0c3c718839d075a39043238bf88127037c714800d005638cc1898e35061e38c41ce83111c5e07fc00780ad05fe034c00d90231ffa0abc0b5868d0d2601ee2cd84971c7500ae006802b1c5e019e18e8c1e80570d2c007800d01be38a403482ff005638fc2628825017a1abc718831900ce38d2015c02b0d0e130c3ec8e3d1c7218fc22a845d1c6e384c72086ed11721eac35488a0805702f4007802b1c6a01ec70980071d7901ee00780df1c5201a417f800d015a006c03d8e390ca6019a03dc55708a618fc803402b817a0b14720400f801a02b405280df1c520bfc04a809d037206c40db8e3f1c5638d442680071b3e0c747218e131c6638bc13a800f210638e2007c6ad035e3902006c6ad001a02bc18680bb1c72003c72186ad001a02bc01584c51c7e155c78c880709ea36da015c0df1c5206c43318e2f001e390c41286631c5e011c06f8e2900d20bfc356800d015e02c482e86ab01261f0405d8e3900f638ec0078e430056050471a80d300361f3c1b283db072a05ac2cd84970d1a1b3492d8e408177003c721802b0d5a003405780b10cc638bc06f8e2905fe194c26180bb1c5606c490940bb8162001c8418e1280f7003c72184bf0d5a003405780b1028238d43318e2f008e037c714806905fe034c03d8e390176049c2ab83db1c7e0e540dc8fef1f8102ee03d8e39001e390c25f846b00561ab400680af0162050471a86631c5e037c71480e105fe034c00d84530c7e02ec2fd8e3e80f7003c72186631c5e194c066400f80561ab400680af0162050471a86631c5e011c06f8e2900d2038417f801b1a3e346c0b2868d02ce38ec0eb800f07ca1cbc35183d91c620d9409381ff03ba1f5c81a902320563fec157816300f5003e3568141001e38d20ebcd1b1a3e1ab407081411c6a05940b38e3b0c7e19640668e3882cf1a84007872e82cb1ab400680af028238d4070801b1a3e346c7cb86e50c7e196471c80cd1c7613bc24840cd80561ab400680af0162198c71780df1c520bfc25d9213036238ac00387e11c2502ee023806903721f3c04983650f820f6c1ca8fc080f71a3430c847d062e0fd471c402b801a198c717855b1c81003e1b983d8801b198c717925d0cc638bc007800d1c6212e402380df1c5201a417f802b1c72135426784d71c7e38ec72181b90b421ed434987bd0f4a01ec0f7402b8cc638bc007800d1c6207fc25c804701be38a403482ff01a6346468e802b1c8613642698e3f1c7606e40498ffb0fc61f046f5864f0caa3f048d88399073e4382015c1ff0972037c71482ff1fa2194c3ef86af104206e41548e3f07ea134471d400f8cc638bc06f8e2901c21ab40b38e430992132c2638e391c7e11b471d86530b42003c70980bb017238cc71588671c7a15046c28c6d023a137c066400f9c52131c71d84cb1c7e16842648e43000e069433580071c5638bc2648e390ca627540eb84df1925003625c86631c5e037c71482ff001a06e40d88e3f1c56136426a80071c8638e470986531045003625c80a70cc638bc02380df1c5201a417f809320ba3fec3de87c11f961aac6f5807b02ca390c01584cf09a238e432982a9001e3f44135834b1c66003434690a50d99003600c82c905860b8c1b1800d06910aa625c80748057037c714806905fe12e43318e2f008e024c3e087bd00f605947218ffb1bd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3615383a4858b15848be42af86c212ca155c6fd0df21e2a154cf45024e363a14ac3bb076225f2146c7351a7105f60be8183039214f2141c01500320442060c10701ea293a046c0c1011909f601e8039035509de15391bc84eb18ec387862a84e303748a742518b8e041429b824f8a12142c126cb0306c5092e6bd85f084173a2c6ee41ef81b605fa0f6c0372315077601b808883af0e245a541cf8a2a144c79a41bb8f2204f20dcd02f132d06de0568315061e36220dac5e11e6106ce35b90048363007416082c7063640420d7c56d086d05ae310805482d30064009824082cf350c31641658d720ae417a41638b0a212a0a8c6bd0f2217220a7c7911acd051635f822b22e90506359832b0f3e18147f5413d8eea352a09bd159162233cc79e91d4826b1b5c43440df882218aa06bc6111929034e38687091bb5033630d84510ccd031e2278fec817b03a46ed40b9a04e02e42b88573186902ee7e790148173409c63b90270ade30f2058c5d7191d0286050894b1256158449b40a181421f1c49140a18ada248204fc0a904c502766918d25223d026e2828e7681331ddc2e18092812b0f0c84440938e7e1e2a03dc42519c501d6361850080db1ad415f8f3d10fd01ae2e7853708c20fba034c3bb22d5019e0e785ea80bf1ae415c859c80ab121c4444053846a04341b140518d6e1b14037404b8f0a1e0c3f984b680931c941bb40478d96183c3f540458d8608b4807400f86423672006c3150dfe0d1a004c4a720f634ea003c6e10dce134c2ce40039f6a000a002c4c11fe2110a001c009000a38e400180471c5e0bf40038e13017a011435684c9001a3904057831b1c6201ac0078ffb0f4e012a007c00d000a38e426486ad015e0c8471a831b1c62001c7098003008e38bc13a81bb036e06cc0248e3f1c5238ac0ee8fd524c9003672180090006011c71782fd000e384c0078e4110f21bb432386ce8013001471c80071c26000c0238e2f04ea00343568009025604b41b285571c7e131425e8e431c763904806831b1c6207747ff87a5009722e420b4009800a38e40038e130006011c7178275017a0034356813500be04cc2ab8e3f098a12f47218e3b1c824034146815f06361e9471a888d1c61001600686ad00120274002853f025a017c0994009808e38bc897800305fa001c7098275017a1f82002c0090976001471d40098006011c71782fd000e384c13a80bd225e0022002c6ad201a000c0238e2f05fa001c7098275017a420c7218e410636192c7188ca50fbe3ffc41087a5087e00146e14049808e0da47174047808e019c00140478006001c70986ad201a38ec0248e390512011a024c6ad0279011e72083f5000602f40038e130d5a02bc2668e430c8a1bb49308d750d52208434587ad0b61000e71980031c8100ae1878ff68053082482b82f480431a543d540038d5a000c0148e2f0042132471c86450056390a014c0030d5a191c3258e431c720c5402a4003800e384c147807b1c86001c70986ad000600a4717866b008e40740578e3101420c4c6528e350fb63ffc84e86910f4a0122014c00300f6390c0038e13001a1ab46cc84b9089a38e426384cb05f638ec71f83f51aea20843d6802920ae38b40138053026a04aa014c0071c260fd46ba88210f5a01b418886ad1a3e346c3ab825b009600a47038053017204d40f640038d5a01447178021062236fc716800300d2382a001c0071c2600343568d1f1a36000c09a8ef1025a05141b787591c7a38d42a680930416098a034c0071c26009c4eb84c71c75014603d8e43000e384c356830b008e40740578e3101420c4c6528e350fb63ffc84e86910f4a014471c84c30fc101460038e13009341e409a8068808f0c2c0038e130d5a02b425c80470fc2382a023c0071c26003435680950006207c09a8fcb10ae04aa014c0071c26003468f8d1b0052009c71b8e2d006b080c6bf4007819600d472186ad000e00ac7194007806a390c3569049006a390c00380b11c5500d672080350c8a014201ace4108ba118c0238e2f006a38b413887e4806b117471c84c31c8200d42318e3707e201d440f8fcb008e38bc06586ad066238cc0248e3104f63292024d01d061e0b8c2708344808f026445b845d1c72130c01a84631c6e0fc403a8821019601240038e2b0d5a37147188307013626dc3de80bd1c6636641888dbf09c2098c023849f0689026e01a8dc51c62390482f82651c660bbc7168283059a27fa04cc45d0d920034356866b013200cc101801f0c3640a204cc6c908ba19ac71c84c31c8200d42318e3707e201d46f580cb0092001c71586ad1c5a47d4023824f041246cc71984e1017a1bb414188b1136e0c047fd40479c8200d423186291c5a117471c84c31c6e0fc403a88192046032c3568e3113fa07f46cc8311098e138471d834505960aaa01ac45d018e38cc35680071c5600d404d8313013d00d671c826b018e38cc14b8e2d052a38bc3568e41008e00ac72186471fb61f7c4108099098e00d2023c0c71c660a5471783031c821ab40638e330176026c25c82951c5e09ac0038e2b008e390c6de84d91c7238fc32581b52425011e72086ad018e38cc05d809b09720a547178047052e38b413580071c56191c7ed9035019a3fec0da9012819b390471786470d9201b445b87f71c7502ee0638e33052a) (q (ReplayFast.packedGroup 6 0x3e44671c0db02213296242804a993f123402f42518b120942343c0f106c515d62ba8686992b0f0c8b548b5891a11c236fc0850ba206a236ec6dd0dbe02ba267c6dd1f8a133c45a409d80e6027242cc8590d62479219cc333067202ba649c0a51e8d208615182a1067a2082636c1bf026130d62e78d350a6e142c4cac9950355077e0ac81df0265030e0618348983f41cc8d54bf984a6007a5f8c28306c52f260bf81ef02d20d8a0b3c07302cd2f0e0ec8540973f13f42b191be970f1514289907695131cfc09e4a1b8cfe104450d8a1694a31c2c21b4a4781fa35c225ec411097a286e385870d1c1e18aa50bd0ed21852846072836293ff15c405e42f58d8a021417a49fd8f423ab437849ef84220a9c3e549e789fa45ca277c3b1112911de9068d01090e1acc1d3847709de213202ac055074e483202ac6b7090e015423b861910b906066808e6d0e5a170c2438055030215124eac819238a007a4e8c3610e5d271e07888e89377170c40b49b7843e2c0c30f881e932f03943d14995a21206b24bec7711e5d25b620f83449297041c70c492384ba271a490c0d90259243e752812c8f471c2438887a2920b13f422848fd9e4e19ba47cc5bf037522e62e08d2a916f1b2c8e641a581160692458c23120b1229e3b8863a914b021436282f69143182c339862a913f0afc1d748958e66446a446c78908e2167418d922290ff1b0421885cd203121f6215858b1ee61e0c3c28d5890f7173c24d48798e4a1c9c2c58cf890ef185c10185b490e7006c434cf9110820d7a433d07105e1217e8dc8b4a90af11c4410484f838a207c0f7484b99de20f63408a74907719fc3418a72905f13349124827870227e2197c327065e2b9a3fbc7330e6a3152149c7452169090e2c385c7093508f678984788173343473740a1817202820a4c14907020df4525414994420e3c5ca403388c60a4c10187f7029200cc7c882428067052414982030066099408d917f19e608f2412c6cb14dd08f67c8823c904717bc24c4821a0e20bca40fc7770e5e206628a8513003d205640a8bb5071e289240ac38106fa298a400c80106fa0e3c4d9480192da0e044ba47f780660a4c82042438066090c308823c8fd710246bd47e7a04237141d447e5a38624fa3f1c5630ada291a3f0c1c103e51f7e2b18c688fb729c41968a048fb3052406c906d02591f5e1f58ee88fab0a14818452d8a5a3d3a3e7c7711bc91f1e1dc83bd13291f061c486048f7b258c1c38b608f6b1dcc60242b78d72188415b85a2848f3ca412383768d33158c34c464f8c9e270a3d6c61f0c4217ba3d5c73d10ed0ece1d9897c832b065410bca1b042a085c54747a9966e158c59547a78c3e123423a47978f2e1e9c4878563120d1e9e2b2857117291e5e4828b7d0ad62e1a3c8cce719de19cc66d478d98d615bc66446fd834a3f742ad46f9944628b42b68a1e893f1cdc3cb819684731b0c11c849f1e79059e1dd8327042a059a368c41121be037a367c2b70c42448a366c2b7041d1abe129829e8d5b163403d46ab8e664772354d08b22291a8e213855c891f134c2474239847214ea073c9ef249627440738b2a8d43006c00b81168d2b1b7c45a423999e608e429c4691893e43ca347c16109fe0e8e40083a28d1742844c84689843a08ac00f46878a0a3592331c39111e103ae33180eb01d2039c59446639256231407688fc8cab2a245a4465399de0cbc53a464f878e26d2323c64711aa0e1c50b4647870a0e3447d463383b6074c4dd4629907a0d72302c39111f517ee2fd8a11070e234a2fdc38d070a23e20bec17d0a8517c61c08b8e8bdf03cc081801e83f317040fc45ed8e7a48f22edc483243913ae00c84ea80ff189403f45d9821a21ca04cc6c5013103363aa80cc801b034400642d98b9a0b621cdcff50735172610386328b63052490d45a98046397a0a6c14d113d16863aa91e68b1f131c6a445698eba22922aec6b510fd0cae359832a8ab707147db45598eea1c8c39486e10cda135c3bb8f61244a002a2abc0c51f71153639487230cd21de480087750eee139c249900b001515061dd858e89ef1acc73943358d7e0cd2275c0131e950b3e3b782ce89ab1cdc2b4419586a60652268c0131029132e4658cf4898b1b0c8c744c3807a3e1a260c31b0d4a2f2218ec10901ee293a133c31d04cd12fe45389b8897b10442b68d2e8977476c0d744b98b1a345a259c3250de9129e30582c50ce6450c06f4497886e1d843878f9a88fb1e3483144578a0e2c3a229c6111fda199c18f83f488a31cd46ed4445883611ea221c0ff02b110fe2c98158882f05846be43f589b21b921f9c4ff1bda169c07284ea87e308b421e40bd8e6a02f21f2c44f0eaa14142ae41f99a9e07e464f43df889e0f6e3aa8d57099a44ca0a7c73d029d0f3620884fd01d23cea181c3031e160ea21d6d0b306f20e245e143a5967616a21cfcce719de1b2c6764399a3fe04047c842e1878601cc79082e0872b17140ba91e086e713c42cc41a38346024a1b4c4871d1a1454088803f006e3d421b2cc3f0ae224e21a5c59d08e20c6c37343458b9a11ea198c0a7014a1b9c372877520590c5e06c820c861b0afc107430b869e0ecc1ae430982ea3372181c31d04d10c060e383d885ff182c06f42fd8d6e44fa17dc0fd02b10be67c8835f02020092177c0490cd1) (ReplayFast.packedGroup 6 0x199c39786ff07350c7608680f9149e106c22a884111e507e602d83350eae139c270831d0da61bec37b81f90bc214a432dc73d0eee141c39745298e7a124c005872f0a521e2a2f0c31d0cb601220fcc05b063a1b6c4a486d309c2139c41783350e7a1d5c0fc84930016178439785090cba23cc12e8e928cbb3e4441745e18e7a1cb430e861b11e61264092842d23190c7641783350eae0c7412e865d08b6178232ec05b0eae0cd4417831d04ba061c2a485e18cce186c2a6c8f31f2115263ab831d04be252412e854d0896115432e88f306de126c0298fbf0c090c76334866b0e5a187430d88f30a9101ae396831d00d5152685b845509310dbe39e8f131af107ae2c981eb0bc10cd619a882f00b613c427a854906de26922a4c75706ee047c12f8948887710ec2a449a59f261d5c08d81cb02be07cc85b86690cd6293c22e810102b1252627085a09063112c28b8830905f061c3e0c75d127d16ae59c8c46868328ec2b38a3c866b016c2708c7b04be0cd402d84f5039a02ba19ac05b09c21d5c02d84e709ea20bc39f83350eea1acc30c879f0da60cac8e481410e5e46cc49185ab135e207c794823506c61c0c56a4335905e016c27a84e712921d743e085990142061c3ab8c7918f6097c12e80af1a360cd48c28c7516a20d044d2801e96a31cfc3978f91208a104a1a0c01716a10cd63ab866722f2112c39f805b0a9a1cbc12e825f0f82061c0e280e10a2e007c2a283350682181268dc73f0eae1de44cd872f075649040718517002e112c5a8c3ff16a131ee63c805b09ea1d5c33486db1e2131e6417805b09ea139c4a4875d0f8216640c3861d0c3631e432e8c751f22252c92c4c7994be012263ac01300222d460328468866b08d41b1803706692b5601b82f693370f3c4cd49af82f20f441d5499b87a202ba3e0c05b09c2266c3e049a59e3a49623e0c44f0cd61b6c3e0499b84be1f024b9c0171b2d25be7c880d924b1254641d83d1140d2526278805a91e7043468d48f18b9a2356461853708f6107c2f748c38b9a142478985ef0866126a41dd07307550a561de8294905f061c896470592963e42302c7890f0a1c120c3c05b030e47cc36d825b0c0a1f0609485a08db31b64478856b16391b662b1857111e5061e02d84f1030d0d961b285630ad624b2302c6d9089a19aa2d0c4f5015d0cfe1de9106830f0e240c38201030e0e446c985a111fe23544634187939a016c3ab825b23921cc408d90bf00c60f147609235053e0c9419d833f1606061c2dd9099151e2d2c78289a48403080463c8573127108062b38200830f1d5c0c3811f00de02bc35984ce830f047c1eb405b8c0a016c341867f0f82230c09181868f8320bc0c3444383ce110a0c3c1870c0b016c33f85418cea33921fac0e508a1061e41d8391030e0e2412d875700b619fc5a888fa830f2b5402d86750cfe339402d86830cfe0fd446187c100b619fc1fa8541030e0e2430288d59a9234e21fac3f5107720ec02d47c180b61a0c33f87c112e6016c341867f12de230e1c888d48f830fd402d87c10cfe0e4446147c18b42016c33f87c08a83150463a856b129115062b9856712690fd602d867f04b6046c4e68063053e2c0c4d7405b98f6016c091895080b719e402d894f024631ea02dc54118f6048c342857d1336113c3ac825b139a34948f987670c32049c898801f07ea016c18a846900820a722eec5dd1f7531ee63d8cd89a97187c2384d1b81f2007a665ca4f221d31ee33c8c7b19a102f627e80bc8bc316fc30385e11e3132d608d873f1a3a092a63dcc7b0d0a2992658c41b0bdd31ee2a08ad52192314612d875716a3297c1bb4ad5939a096c031811b246a0a7c34482ef09e60d1a177c75705dd297e0e58a07825a277e06c8f9085df0c4c18a82ee92df1d747c98ad48a8325bc4ef85411f2625461c889509083097488745a18eae3e4c7c8887306be096c42083770b423d9a4efcb5112df150464c896f0d0a3e4c4cdc39111a525be2a08c991f2619e47c8835f108227344a7482f84b634948f98619105e01222a0cd1b0a8232d43428a570cf232c46a48ac08a83336468d86850cf215044b789df1a920e244cd45419a36150452f8c5106be3e4401e873f0ebe1a143bc839103b2234c7bc80f1147e092c27d8a068bf3214c2fc4c518eba2b561c48d6e8a83326489a835f045e087c6a4867915aa0f0c7c880e506be1cfc3bc894f03b23de40788c5119960d8405c8c7b173e1fb4406854099971cc466590d10fa535261af822f226a1cfc3bc875704b613444748a4f1136443a66ac76f19a9350e0938b029a3733643428a651a3627346a183890722266c68f88be9a87350c68d4bed8ede2fb26a1c75f193234e64e6825b0eae44d41bb8fa31156072c0f983d71fce0c8491a829b2292256422f8b03031303640c44d2f8eae19a4697910e9a37336433c875f1a361cc46658cb12306277a697c44d0dc9347e0318d1d1a3e34ae08d801e96a30e245a84d1b99b21a145328cd90cf21dd468d90c90e7e253c3ab861904b63494691cea520d1346e0318c991a36348a692c25b23d9348e33c8cd08c5313f407686290a41347e129821f053d34761178da49a371cfc3ba87570c32096c4e68ea516060a7a3eecf910fba0d7a191c25906452a161388a849a331e2423d4cf98a1e29fa67ac22f0fa6))) (q (ReplayFast.packedGroup 6 0x35f61c08a268aaf1afc19d85572231208e41182f09af747042624d798a163cd26bac381121935c63ae83ac9adf32742eb8c80859b05841664d6780b607a26acc1c90bd535361c08a849a731d7440a4d2f952a2ec44d68b750ede128a675c3b107762aa2658c03f022126c654b83c313612fee3b9876f17f530e6388851e94a70ea43e981c714a530de1c48af08c530f043144b4f8b7e05f2589c3c3077e264a551c3b107762a8a542c391121128ee39f877906be3e4410f822f01e2293c54249fb80b62aba4efca4f0cd1248e02d878e831310ac0c448ad8ee61dbc55341ad805e06b2053c0a7068d1a46456829c8cfb0c541504421884246922eecab5022117661dd83b113f61a1455441fb885607ea2c3cf1308f507ee2c38d0b236e34620e7c42b00c616347b186150a123daa0c4c5350a721cb430a86170f1217bc23c405b8bb207ec0c4867900b617640e79059046219722ecc05b039e0e242ee81890cf2306c5ad418980b606240e783890bb107ee02d81cf0d6a184c2ae87750e761d5c12d8fed07f63a940fd45dd839e062402d875704b646647f684d7244a42fc0e745d998362d8a2b5c8a322f21772288c76f19d512e63ac873b0eea1ad482c855d0a222c446bf43938466088400f41fba01e2c44119801e839f016c0fd81cf072612e48d1842b0b0e342c28487d91ec512e60e7805b0ad6016c0c481fb039e0e4c25c86110cfa1dfc34885d914760dba348c05b0312073c0fd8393097219f4361877f234610ac8fa90870d2119f68cb805a897312e42b5c6b5232d12e630885c7097210ac68581030cfa3c4a22ccf1313bd0e4e2e3923700b5073e0c481cf071e32c20e7c7c103f6062402d875716260e4c3bf86b523ae2d3c348825d08b2073c2b5844b207915ae12f904f09be1b9222cc6110e7647d406b83631022207c7a743938312016c0fd87c1201e08ec1138a3d186e2c4c1c986850ad6184429d875708b2248a1c9c189162629cc1c98964986f14445a74b1380b61d5c3e0818906be089c11d8c370efe1ad48eb91ff080a413c7f6831f16261b9261bc7c100b60d7c11d8227023628f25a7c757089e413c7f684df169d28ee12e86918c221d5c39d86910cd115ae61b8a3b0ad6233261bc5630ae230da491c92308c2104a491cc3900b5114e8fa8461201e1e243c191f520b2181c22a84528cfb1d5c12e89231a5e0c841bb41fb83f6062469c86850cfa339256ec67d15b9346629a85390e5a34626a4c6150c2e23ca131c0d9025a02a40e582629a7307ec0c48cb1996229ca68dcf3d0a7132c633c8a6a98f71dbc5374c7986be1f02623c0a5015a13e261bc9350d0a233a3f1c32d1e491a463ab9125121d0d06625868506631f8c1a041fb80b618443ab81890e762c4c0fd86c321de1a4491d84f9209e3fb4070833083f7016c589861103121d7487781fb0efe1ad427c80a51aee033c0658d2f209e248c227844b08b6115429a8c37225a3cd411d836f188d30de1cc908702b12c4e26484cd209d07ee30887570e7614ec91d842f209e3fb4266825d04be1b9451e881f0eea14440fd46638712198a0c4c4f10311277e2f7913691833b044a448bb879e2522288c73b0eea184c28845e3824e04da2abc22d0aae0bda0c4c05b0312306c6c9805b03121aec2dac11b026d062602d8189234e10ac3e0916d0476277a0c4c05b0f821aec2da823b044e28f400d8e850f82016c2da823704761d74273808f162630dc0f88c790b321aec1138a3d0bc622ec839818891770e4445d867d118131e602d86bb0f8216d411d8227024e28f263ac3bd12ed16d602d87c10d7614e421789df0b6930de35d8c370476089c6109003083a47fa61bc5b51b4a308251ecf3d19e614ea2f1c0bb0cfa178c51e85731199178e2b685e2884710ac2c6842284c7185c1318048947b312433e8a3c80f313d4231846102b2324c03c4c21823633ca589c7570eba016c35d8f4d23de30dc20e8f351842116458981270b32311e0508413187303848eb4c37a25a308602d86bb1e9a10748f787c123f23cd260cc7570db6097c334445988b200cc7f64bed989e159c61f4823867a0bca211c4230a761cb430b882293bf277c679409b8af6026a5aac0a7015607ca4c2cf711569249e1dd83bd1309246e45f891b00e6239a0afcb55187215ac493405b80b613c40af4b558ae2158c4994b51806611a259cc3b91c8d2b561e080ed08a117e62b98567126517a67b885108a57163469a8cb11a9d057e0af8c3702be17e429585e9193117e60af8cb902be30dc0af8ad51832315c2fc8f93193117e60af8c8113ca07641c48b55173e17e2492c9430ada249256ac15f024630da4d2c12724b1057e0af8675134a2b52597d143088125161c8894495ab0e444ae49a58a5620bc02d446d903211b2420c389165d20be0318ec10f17047c4a4465d87122d6a2f4c58d0bc3041468f841b1f9915262df878a8a57057c18e438b803a005c12041dd83ba0bda19acb5b0716257218ec31d066914a63b98bec866b299433e8cd0863b19d43418a6a83f305f406d854283db279456d80731841061e05185e882bf0cd44178f79105e0cd43ab805b02be197408680f9149e196c2788f3882bf20bc19a81870eae016c0fc84e709ea197408680f9021607b40328a4f063a14a4234815f0a9114a639e845b0a56) (q (ReplayFast.packedGroup 6 0x98618f826112f3089c1af40d78476035a49acd9700e2248e60d80150a53016c783407180b61d7418e867f102a0c7433f805b21e2365c18e867f00b601c451d85290ebe248a038c31d002a01c433f805b22ae19fc02d876f12471cc41c090d917450c7600a805b063a40e20d1c38103450c7600a805b12460e0418e49238e620e045d49183177d223e33f89fa90cf08cc06b46998d3230ec2b88934904729e44bc83b513251a46411869116fd208e2b6856716f920865d4856d1709203e3b7828c8f1f0cb417047219706158c5c8468795ea15b4577467580b62ecc33a8bb88d0747f4063831f02ed15162b68563165914de02d80151ae1111660e89e109462b5a214c05b17661a0c515411d8eaa113c0b18767083210a408e801e867b2e042b18b8e863b016c0d1856d17510b9e3a28747172508e61dc913a838f03640ac41c38e4e1cb46ab41a380b62e1433f8b8082ef13343724071989619fc2d5406b80b61d741d6867f155d00560e1806b1a8a016c038801500d608e4273854480d7248c038801500b61ac45d2401580e2070c00a806b06be088c11a8bad1e2647fc20d8ab6821f071c4074089885a00f424d406b92460056273801480a716340448536802b01c400a81a30386016c687801500e213d40e1805304560cf410e8f1300d502262c684450bdd01ae27a833b0d7e1a1c411860520e219ac85b8bf280a70cec35f878e802b01c427a833b03861afc00a822900a60bdc6a28088802b01c427084f509e2070c00a814500d60b9c08782b5043a0954107410f9e3e3c4c225841b2486103200ac07109c213d419d81c30d7e208c00a82b3063a223c1158f1302ee1a24527844b0836103434d852b021e22e218ec33b0639070e27381c28de719d4929429d9bda48e463841dd867608a491490710535070e0e181dd0de632320d1c6bf067608a417b9229053a41c422e866b06c6434c37d81a28de701c489a81c3924601c402d86b109ea070a358c33b0d7e011411686b08387070c5d246b185363c2c17841c38ebe070a348c563171907a65f6856d0e41070e03886bf067607a43c784e1038602bc36d825908da0a820e1c05b00e21d7435f833b03ba1e3c10880a90d2217145c3816f0386069c0728aaf14b62bb45798afa8d2301c435f833b00b61e3c10886f288db1174019866a83d3138403881dd03d20b9e19d80af0db6096415986b10536112c1d781710d1107a602d807103ba0cec0b68691038207a4108910d054a0b9c0d4846d0c0907a602d882100c607a2410c07106760a8a348c1dd02da0eaa0a2c0810289077627a81dc863b1afc89342399a0e0c720eec4e100e208e42ab81dc8a8b0cec35f86912451077611c854509ce07723c7c86705351a4678582290d210776038833b0d7e359c11481dd06c51516038823900c6457c5d280710d7e08e419d84e710460a94031915f00b61e3c108854508db1b243ae8aaf14b62bb457d8c7d23c905e60bc846c8a8b1e3c038823910421afc19d84e710460acc05784f100c6457c3028d950ebe12442a2821100b61bce3ae8aaf14b62bb457d86f31275365630d844b0d42199c3938e6b00f241923c7c0710f1e08e22a2c1791cd6151267dc1790a852086038823909ce018c19d86bf10411e3e19d8e48853b219c14e468786761afc17b82f3043a442a00ac015043a468211ccbad00b601c46ca82390f1d05de1d483ab056605dc0574239847208dc343445b88b61032371c6e305412a961dd83b1154928ce3b9876f14652dde38687470e8647446de8b768b5733ec2d54dbda29a2eba6c7c7431b1d36d679e9002817702ec33a89249b5f315c2b889549b4b317c2b8895c974b016c5d24969877a0eec4b44d5f8462337406d8362974b2abc33a8af987020e2457c4987877a0eec4c348e5974a15b45c140719abe1d74038805b074a23746d2867511ca30c26d2c381177936661c08ba49abf016c7b24925a4aa24926adc463073521ee43d8bf51869343e0f4806303bf3dec07f858d161e142c0ef4b87929205bc5c38f30991b3e4c5d6c05b11950bee03182fa952337a41b1810704e20c5a459c755089e1d9c45940719b2e01c402d89019f2623761c08c8c91670334382480b87020fb2358c66b0d2f09644a443ed87760ec454843cb87720eec6af407180b6365c03891ef04621fa420e842f044e47fc465407180e2016c1c089b480e313c403843c98eaa113c3b3906b19b901c66ca8d9700b60f2414a807087930d7c7c883010fa6036c36d82591ab62c0a038c3c91b2a365c375805b1b4a0f4c1c8838100e20f841f5869707960fb234bc1f11202242c46e82a71cfd0fb6724821109ce36621e5c4f505b90f266ca8d9700b60cdc180829500b6365c6ca833706020c94375807085bb018c082858d02b206fc0f940718e620e040388bff0c92202c1f681d9175901c65ff863f0aa24944321863d0d620a045e088b316da183415383cb07921a5c68782dd00e237da180c35f1b5a0c043e94dad895e0d7a6d4c10523513696837835e9b3f0d7c7c8816924ad365602d83811b29366602d8b8900b63664398863d0e361d7c5bd8d9f176210448a687150881367e48c8bb694f30f0c1db8a789b3b16346a74d998ede2f026cbc38100b60e2458040c78eaa031a6caca2f0d062eda6c7c7450e8e2e426c2c38116ed) (ReplayFast.packedGroup 6 0x416c33843db8eee143453f424d8e7e049c5728b02841b23cc12640e9939a049c474407181d2273468f807118a203a2038c0e9139a01c4692861d0e0a048c4d241e38896186c1ed40e9920203a20e1c42900dd03a603880e90386025e406809706bd070e67a835e81d312b4272801501d2018c25685930e622ffc3248883038611a427984df08961bd41928e490542087c1178259003e02bc0f181c6838703a4207873117fe192444180150dea0c9472482111eba0e0469740e9895a13943988bff0c92220c2568071002a1d74074855f0af2113c3aa820d0b02137c37781c30d920c5c2368362841b1d54227801109be070c106457987021e5a256c071002a1cc45ff86491106237421a8585089e1d542bc816309b612942568d572262048445590b11e7110d61498435086d15e60318585089e11a462381770dea03341928439045e392223fc7730ede0e045b3443587021a42074c7310c761eec32488910ec21c2c386874708fe10d406f8ddb120603a44d3447f8e8e1c345c0890913fe26b2038cd4500e10f9623f8d5680e301c44e68f9105bb0d7c07c8b0280e301c41af8f91043e23cc04bc44b0602294c12c809680e301c412880c7820a163468880cf05b901c603880c71a16090c393872d0a161424086801f16060f92063c43b0c3a087c12a80c7041d10ee216841b11e63c4c829407b8ee61dbc4568d3f137a01cc5e6407180e21d5c12d807b06ee15dc52f4071802a10ec03881a3086e1d143a38391120d10ee0f887730ede360c319891280e3157c03d807087cb09541078f2b0cd101ee3ab825b06ee072c50391f310d60f92038c0710c3a087c34c40718abe01c403d840f087612641b1822f1e2510ee07c810d1a9e23cc7898a4f116501ee03d81a300f901ee3988381199a2e9c2b9890a80e33e6403d806b8a1223ca00ac57900d6016c3ae888f0af201c400a843b15161a14288c3b9150110ee00a80710af2200c02d806b0bb233ac1af8f910fa62a3474280f502ea33cc28883bb08751446210841d0a21176602d801500e215e4401806b0cf21a142ec835f1f221f4c5468e8501ea05d4679841d084235f4288c5111167112c34d840c911f341c41448038f9a1a144b445798af2365a34cc25505360a7c107830f00c20d1a341c3b9077629f22fac06f079515e660d806a887f0eec2bc40c79e56428c8f4866a80d7016c00a843f1e0e0054035843f0a8101ae00a80c700d5108e1dc88fa818f031c211892300b6108c0638d45002a01c421f85f50d32456c341913500fd1a0e00a843f00b601c41d8838116d117d62fa8229085233aa063c015087e01c40638d96887f223c33f805b1a7244d421f45f58afa113c3aa8767152110fe33f807100b60e041dd8a94885315f4227875511661d9c5488bcb14a5108e038801500b60e04211842907722bf2214c38100b600542118071085217d421f890c8beb01c400a805b1b2e44d44d84423870201c402d867f084614de1dc8af68847016c33f83810d0a28942118a84887f48bc18e44238cfe01c4211922f05f5108e33f8071226a249a18ec06f19d50bee0378aa282af055c4df83b51315055e1db83c31551031e89a87cc80e3016c18e86790d0a0e040ab8071144e306c57c407180b614dc17d842302ae1d7403880c71052005429b82fb02ae108c038868300b6079c8778045087d14de6cb842305f60c7433c868502ae0e0402d87311836289c5148e7d00e21dbc31e806f13f20a0450e89ef06bd108e17d8157084614dc6cb42fb9ace016c4658c1b02af0e0418e86850cf219fc02d8baf144a24d40ab85930bea01c40f382fb155d17d60ab893507020c74342805b0cfe28941288d9682af0e0418e805b0cfe24d433c8baf1746055c0388f93155d055e0ab8935063a016c1c0867f17621dbc33c8baf0e62200c5c78a83020a36a43568b9b0bea2dd20abc93507020c7433f805b0ada055c5c0493580b60c7433f8d4c900714142bb8b0d0baa200a0abcf791b2d01f603e81569247164c0f382fa8f7f089c5f845378b1a04143c48d16887f10fc077813709e635cc7a9434198ca2f647868abe818f172c0f380fd034e031c6b9431d802a016c3ae83ad06823e4c3df83410a6e3de418e47bf802a016c3ae8923075919d68ff801911d114de29b83810682005449184290cea09447c980708c831e0c17845f1820a37e221fc06303ce10fa2a0c54119b1153e5df806f152e0a9c5b44529883221a2288c0e31e6a00742028f1688772b745014341802a016c6ba41a38a0a15dc3aa844f062e3e4208ec57707c901c66cb805b0e6201c460d80c7023a1a1463d863b0ebe190208ec05b002a365c0388c1b1e0d031e60d80c680e3016c038875d023a19fc40a411d802a14a4038c05b00e2005408e843b0b2619fc66a805b002a0474398863b106e1efc0d1867f00c6016c3af83410be1047603185930b021d54227811d0022137c6ab8a4f226200fc2ff854e8877005403885930a2210ea406c9c71f2110ee398863b106e1efc21d47ed839626e221dc0630ebe005402d826103460d067fc840f087611a2130c381172501c66cb805b00e2306c1a080c7a3fa09840634341802a365c0388c1b068224d43428e7d0e6219043f6880d0c761dbc5198a5912e22f0c50046419836016c3208c1b00b61d740a484fd237d)))) (q (q (ReplayFast.packedGroup 6 0x1d1457c8e01186d070e3ae809b14b608dc4148aaf005a0e0446e8015038622443b08f830e1a1d1457c9173186e103c700409b805a0e043b788dd002a1d74183809b043606e461b83458e8a159c21b421b8862173410d84ad01fe22a486688b91bfd0c1e01683810eba06e41a28567060d0d16557802d07021dbc46e80150a6e1aac21b840f0e8a0d1461b4537805a0e0400a81c311221d843a2830790da30da0e1c86f10b614dc256860d1eb237cc207821103861a42016c02d07020eb418382370c5f1d741c78c1b0df10c1e1d6830716761dbc00a84370e1a0e3c2ad876908a1156e1c08a1f00e24742183c02d07022374183805980b2341c275405980b207f2183c3ad005a0e0400a875d095a156c4148045060e2be444288931f05156e1dc8686875b23747bc8b3a82931d143ae814900e2363a183c75d1052156c02283ad1d5e2be210dc4eb0f2e1a42016c3810ede237400a8731005a086c183863b112618bc3e88ee10422284401687310ede0e0400a88dd04360c1c31d88930c5e1f443a3838f0c7a1c6c32687650d16202c5b7856d16e5202e87b89a916fe2a4c0ec90a68fa30e0400a875d102a065c0388f83175d1d1e0168015070218bc1c7876f0e62237410d83070c7a1e843ae8ee104220d8c072868b0df201c43a388e51d5e2082345c381002a10dc5bb80d300e2287a317c8dd1ef200b2183cf79077a26ac4d389ad08fe26a210dc8dd1f2600b20fec06f07d9065e8338b80805b0054427876f07021cc440586910c9a1d9446e80150eba00b43458389037220a45768aaf03b229dc3558073081e065c2c6806301ca05646908499037e487a016c76f07021cc440586910c7a1d8c326876d0eca237400a875d05961a2c1c4838f03722bb455781d91dc21aac016840f1b3a163449d8473159618bc784830703fa2bc410d8d210fa203947e98f9520f9202e00a880b109f1d740dc8aed155e11fc52d480b8eba343c4144767820a1d9a401c8dd0d63041435642759122224c42d82748af713f444c43458af614141a2455b8d6220a2257c33b1af500260f385cb01fa22bc0d380090ab60d8c01c808b014a12d425740098012228a11bc75d037215b452d4059846e37a2021c05900851f1e8608a170f8d1fde55f856315891f560f38a468f7f0ef41dd85810ac6260a3cbc1051a4d18e662b8563190115162a28b1d0ace2c7a16fc76f0c1a18ac16f86388ecf10c425d82d91af239123a3c06322bd0ad615a8707875e44340f7469986be0ea410888708d2f042407b8cf2896712cc4524691877a0ee44c84685930a0442319cabf116e317a2fac3b107762a722f8c4670dc5176e118843c84d30c4413445d98d9627f22c0c3bd077626022bcc6bb1e6d06960988d732416028c0df81a48a5b1cfc68944eb877a0eec4bd44bd9e260ad47f144bb9a12352480b44ad8bea440a177c31105dd110e2c4844288ff15b425e446d8eee26ea1dac3b5162510fe1ff852c804f009c3ea44298b86176a210c01b09d5105e30a842087931cc43fb42d98a120b621c1c773082d0da63b78cf0864715b425d42758e6609d217ac5c306d1034e38380d284971cfc12542138e5a40ca105c76f1bc5078e286820a82bf057c10941e195f246d20e1c2f503c222a2085d165117e076c4ec4071a26a042c0388f93131d042e038875d064644d40e183830abe078c14a810b07762382085c10b2035078e21483c90eba078a1e4c4290eaa1cfc282906b1b750e0e0e1913500e200541e4806f07be351421f41c3a26a0c8c038838307922a840e18445887615c41dd83b111bd070e21481c2879344d41918071052a10a41e44383a26a0c8c038801507060a541ef8aa1087f10ec1af821104622a8c6f9884510c21c343b590fe88770eec1d88a9e87070c8c2148382886b0eec55c44298ef209341af4383a26a0f24191c071226a10a4191913500de0e0a191c071226a0c8c214c29510161d5c12d8f9106ee03d47b343df87760ec4553432380e244d4191843f0abe0d7c7c8821f045e3c4c479841b1ac90c8e89a832319ee44d41c1c07112a20eec1de88bd070625ea191d13500e2254419183df0776306c03f88e707062a521efc071002a0b241ef89270c2208c43df920306c6357c65843df8c4a0eec1de89832086279c4c043239a8a01c489a83bb077a0e044bd42e787760ef44bf42c987760ef44c441638832058a130c67500c6164c225841908d103a620687270cd9031e17a88a506660b2204bc333053501e601f843880e344d460d8071085203a2038c8dd012e01c4278847f002a031c21a80c700e223741e98755089e058c3b384e700220b1c270844f02c616141308d11024201e48a58eb9162e0c8a130c44f02023aac0908696818f23746a280c684a310ec68541e387920282038c4ad085212b404b8071095a078c1ef825105ce00545fd843718d2158c13043df85ce00547bc8c4b086e1dbc63089971f21078e2568071002a1cc451d8bfb08da18f438d844f03c60f7c0b1860909ca103c3158869088911b62bc8071095a28ec2c0883308d916061c088208af312b47bd85f1018d12b625680e98eae096c1bb81cb01d2281a256c0711ae911b65fd801514a200543988bfb22d2456a214c35f1f22087c3ab825b06ee072c7f0811b1a3a3e4c39f8cb51606293c427840519ba) (q (ReplayFast.packedGroup 6 0xd7c117821f0036187c34a898306be087c118822f107e0f4c6d080b102fa00140f68381032d07b60f68e5082fb187c00d848d1032140c0be878910e211c418d885c800b1cfc4c1835f043e08c411781a300c620fc1e98da1016222241088295000a14fc2258469081e0ffc7ae81570cfd14fe1e4863b0f761d7c6b58d990ada317a0abcf391619001644483c90c76224c1358e511c4a151c8f1896b0b5214fc22481570f4a0014777483f87a60d7c6d080b11306068c031822f0462087c14a873f0abe16148ff8547852622243ba861f086e193c2e9867f027a1acc38185468cff1794435888f0cfe07b4729464f8c3e006c3ba848d1032140c3ad888c8a8f0a8437d8f290b4502c64c181a300c60d7c118822f043e084414a864f016247fc928801b0c3e151c34ac4f721fa100c23445478aa2151c3b98bdd18062f445f5867f08fd151e2a883c90c761eec2a392530de635aa2a3c63b0f76112c234840f09463d74220867f0e2a22646ec8c0681631544928864f052a157c2c291e30526374437986750896140c5f38c95107e02c43cf86d31e5219aa281c01b0c32123440c817d0f121a52058cc8f055a02c42818546931310a48ff48898ee634cc4e18bd100e62ab219ec6b711120cf423849859d3a3b420c5ce91031627d2446c88d02f90e865f783a115b1260e7bc81a2831b18bc2f28e751cc2394c0c689f4841b241c10649818422025604a8aea92ff16fc86b497b8f9a249c1738a1b0b011e8e6e887a292e3324463580bd13e91e46268812e8a8315043c849518152240437141a3834625ba3d1c7a318ad244e068834690170e447c741a386be087c11781a304a33c4c12841a39f2223ec1af82290346244c10f822f1012202c7c883d3009d24ee7678edf05a23952379c5510de63e3a49ac60b0f55202e7c8873f11e63c4c4b6841b1016368406a84688347244c1af822f0452087c7c880f9034623cc789896d0836353c491c17f062f028c57441a381f223cc789812f083611ec3c48d4f12da068c2248317188e1c94160840d10e21a6a489c57724163e42486c0d1053e0a8c485c311068d2426268812a902f1dd440b45498eee152234ac59d0d2a0b023d5c73322d1107e3ba841f194a1eaa27bc6b309ee11c2483c01b0b82240e246817c920302a4051834682ff05fc6a948fba0d620b41d548e79be6425c66f48e5a2e2114246fc6311ad6104461248dd8ee21dcc5f248cb8ee21dcc5ef48bf992233246358561109d22f68ce8f6d054122ce6748ee119ad22b6214801e914b10443e74899982a15b460346799ae60eaa2a0c5410cf219fc6684095995e30cc04a89f4911f02c433f8c8120fe3272348c691016121c630f8815188e001a435c0b102ad21761608006908712345a7468f98ce258c4f88cab10863002048c0910015055e0ab8c0313e632b4634868f17890f366488c3319b631ac1e689f4909f33b46198c6b15e6336a410c7a710ba2752048c7750dc2024414b836c902b1214444480b8aee106c22484689007187c23a47d5a12e254a3e8d02d0dba018415047979f5e167a343c7270896199420680610d0d1e36225881116a219b2332c2a10cca11a23b3c09d15d502563b880948adf256c62e856f19790f0e3c68966813b27d40d38c33078602723a3c41118cd1c866728d6b19b1113622686191b111be6339867f19cd1a4634886d10ce635ba368cca30bae321a348ccbf0ce632e206ac44b242e101c3ad80d50e5d1a2e3178f028d0f121427c462f999232bc2eb8c908c3b122c27c42739d8609cc77243f986be088c38240d580160fe406a839a8bdb0dac7c845db830a398a24ad161003612522becfc30695156e3ba86190bd9098e30882628a6f0ff42a643f58b9a12da1f6c4850ce90eb6393840c84df40fc1834021804209ba003c0070b450cf618d82c0860f0d842d142378036005c088421b873e1b8478041fd85c647da01fc03f00820d8a0eac6cb190d02c60588cc68387186c30e854c835f2f4c1538ab8834f259c66481d513e905261538abc816302c4656409b819e13e202cc6730c161b42016c57d0ad500265638b3b0012306c7b2400987022edc59d8015133200b446e809b16760e0402c802d070223740fe800909d5026e04d84e50059016602c81a681372cec0a483ad0ede0e0446e801501360cf421b83bb03fa2a5204dc381167605241d6802d0ede237400a8731013610dc32486ab11060e3c0d78a1f00e21c8475784f1170906be2b1841116e1026e04d81a783fa13aa04dc1e70b9603f46b981a680b31f5467b83ec805b00b41c0809b035e070c02c856d0bb60e3c511405983862374016809b035e0e0402c8015071e1dbc21b870d0e8611440728d1521de289a0e1c8dd005a026c0d7838100b21d9c3b780150c5e0e3c2ad8436835f026c00a81c307021dbc10d81af0e62192444887d10c761eec4198df28437026c1c0821b071e44d4511421b91ba0e0404d81c3002a07f410d875d0ada08dc89a8814846f1dbc770843704221c341fa836284370e3c89a8a1e83fb1d741de8f93226a20020e1c09b100600b20d7c1fd09d5026e016876f002a1d7404d81af037208dc52d81c3086e0c8c3a1840f15f218448d241c38eba20a401683f1095906be04d83810ede237400a875d155e06e44148a5b03861aac0d7840f0e86) (ReplayFast.packedGroup 6 0x29c18f867c814f1b9c05386e28343005c00d83d3011e002c002873f1a8a33e42cc408f800a3e4c89a800510d2023c00b81a4832f0bec0bfc43b07be2bcc2fa40bb86822e2205ac733032d023e39f8fad09a6001443481790e463e44072835f0462351405a875502fe068c37d808f0dee3fca047c6fb001a21a400b8d3b0462351400e808f09a60f4c2498a8903423634470924f127602ec1e141a389a61b9c054890882ff1d54108855f034605fc36b800d0be1068e004884e82ff134c3738f3f014a02a40fa854107a60c14405891682f3005c00e8cb3103e1dd424940b587fa0bc43ba87770929025627c806108d1023e35282c6800b023c27280050ef21cfc0d1880d016a226c2028095011e006c89a825920220c04054817f02f2170c2aa853c84b302d400281a3101a1de439f84d704b239ac6c885ea84b3068c40680b5080a02540478e6703460014047880d016a1cfc00d87791136197c26b817f0152139c37340b5811e139405a412198d243ec63240b5812a023c00281a3101a44d40908179016a018c1304179803605fc2e185130a7a17ac05684d920220c0205ac0050346048404a808f101a44d405483010c3e05e439380b483171b4465f4179800a068c406913501520c0430f808f0d6e02542ce82a51ef2347400e8e6b02f23e442af80e506be084460d87790e7e1cbc27d818b09ce09643178c6b0a4220e441a828110a217cc66287cb15a10966149898f0606223c0b191bf10a617cc926416398d2478c62b4121811e068c0b1880c81ab0af440a4095811e00140d1880d003644d468e83ed09060c04054817e811f068c40691351a3a1cfc047809500c61a7406a81a3012a00141af91351a3a048412c8d730fa509660d18d1d000a0d7c04a869d024209643ad859300c6203400d873f136e09840bf42598346347400280950242164c0319135074209641308f18874319ac19bc00d054104862c98063101a006c00e812102fe228c87e846886371dc462243038f4610da156c3bb077a263204ac1a3226a062c0d191351a3a023c406873f00c6025406ac449080a035204ac2ad0346018c002880d003a44d43bc873f012a11a427083fd10220c6c181875b0542048458b431b86be0c6c195866b1eda294a04ac2ad0346018c002880d003a44d43bc873f0b0a0254181875b054232cc19b83010dfe1c046a54095834600147c885850abe0ab460d8f79079203941af8211101a006c00e91351a3a186c18d866b0cce0a4412c894908c21c9c30283011cd610344ea879f08d60a941d083db070202521edc4eb178e0f6c1f2c77117410f6e31d8451173e13fc5c543a1989e30fc67e8c4486a31f5c74d431b8da61b6c18042f18ea2329a156c0050346203400e82ad060644d4623806312260a82162c48d08190ab600281a3101a186c51d801b003a44d43bc8d1d0e7e0ab42898c471b6e0c044ea848d0f1205e4238800d0fa10ab600281a3101a006c4914269957e31a43f18c44815f144c3d38471057a1e2467d80ae84c319e40e087ec800b44d400241af8806111c1a54023a4560bc2002c02309e20012059c0091d39008e60d81a3000a008c0c18f7901661a745ff8009052a0f241cf8aeb0a82425467740b38346008c0028d1d04c1008e60d80050d3a008c6188cda8047008c0d18d1d011e00147bc829507a61a741af8211035e222405941ed8cea206400d884281671504399863b0f763d743d58d6b0e161c5c8258437016631ca0d7cf8f24a61bcc30587ab0ee60e045b640b38a3610440598e1d1b0a412a059c4a120961d2c5bc4023835e1ccc0d18d1d000a0a5401185b70012423431d87bb00c613cc0f682110cea112c234840f1b1633b2011c1a3000a06bc2db8d1d0e7e13cc0f6821f1f2203c401183db0c9e19d2011c1a3000a06bc68e8f7900c613cc0f68f9101e2039410f82110b6e1ccc30c8775011e0a5439f8be70c761eec41b8269004602cc2078f5d08821c54292875f18d502ce3aa87270b6e1dd4234866501aa1964842844c80471ccc5f3863b106e0f4c0118f8f058a478c6f682ac8047018c31f826b1ca2389405980230cea112c2348eef21fa275c77942c598e63e3a134c72f0f1a10e4700851683db018c724890b053d06be0d18593000b068c0c58004832f1cd46d881af18a5063630d8f6107c9062e031899f0b2e3dfc40489511372033c25f40b1854609a414f400593060a541e981a306be084410f8231045e0f2403180050316002484682c71f1e02c431d87bb131233b40aa8d8b0b0a103c23484490ce9062e00281a303070d7c117821f07da0cf430f91fe800b260c1af8231045e087c0d18005030647fc1e480091f1e02c484682950c7620dc3dd80630422055c2248469081e362c57189ed094630aa0c1c35f0462260c1e4800500123e3c058908d052a18ec41b81a30b0a055e6648c9118660b1463541558c5e179474e8ecc81632fbc5da8cd306a20e82002c35f1b42260c0d18231045e087c10883d3000a3e3c05891ff00c6006c30f8695052a3e3c03183d302fa05542258469188e179c1ff82c102ae200c31785e5001a394c7668ef51dba0b448e741558f6a0f2466d863b0f7633bc37c8f5d212e412a058c73f0b0a47fc00d864f030618bc2f2818d1cea394c0aa818a800b068c1af822f043e47fc41f81a300c6))) (q (ReplayFast.packedGroup 6 0xb0c88640df8822451406f425984b20bf2163cc9d15b60eec453406980d22aea160c92500c10a9e835881d1aa50a4e1dd909484c332444b38c6b0aca259c4fa83bd12e10966272879284530ea488683d884270cb430041dd883623ca0d8c96713ea2bac0e983cc832f254c62a8c9b17de45744f1415d877a27b209dc3bb02b904e609c8e15027e397209cc13b0272385a0c2c10d0b0d05e6659801e82df07344dc4155849e11e2066cbef054e2b62063c95f123a254c49580b3123102ee2af884e816b226c00f403f816a2652002c00506be3e4c89a803f09ca172c6f8906b0bda06a205ac08b01460612059c3b1122900fe002803f1f223e4c47d40a782ea1714289848d0a85018621a8ded159100fe0028869007e001403080a703ba01840638005007e029c6a281550166139c4048f7f0abe165c1af8f9101ca08440cb83d3003a0b1c05a8bff017637bc0668411025503364828c8081772ffc05d40c7883a15e2059c00507a600fc03080a7003a0b1c0aa80cd17fe00246a284f5016a336c059840f07fa0fec20c8bf502de339c30580c70c7a1c6c31584410c8a3bb47648e4f0d260b54571416f87a626120aec3b1155502ce002803f00c2029c0048d4502aa007416384e707a602d466d8bff180a31ac06386430ffe057420880b31d8d05765bc8ab11e1a30aa066c01b019a05ba0aac005007e01840538bff001235147c78bdd1836139c4048f7f0abe2e5c1af8f9109fa0844072819708a1029e27a80170036007480886b30c3e11c4183848d226a022c16090850152181405340c787762baa030c03f00c24044002801d018e05e40aa815d00120e7c7bf801b02df3e4c097415d882e0f4c77d815d02de1a442f28ef882df120c28989eb02de24f20aed01100120f4c7bf815c82f300146a2803f00c2404400e80c702aa2ffc0048f8f17ba3dfc5cb821302f2023c3b4890482f300146a28bdd007e018480880091f1e055400e80c71efe2e5c1098d4517ba40440048f8f082e3dfc5cb84fd24a61d242a887330c1606c42e8801b02f219cc18e82290906144c4f5853d02df05bc8e3422997fe1a442f28ed50a9e0d9c79641799efe3c042cb812e82bb40441cf81b113090526631814917ad031e11480c682ab018401f80050c361064225818d22220552030d13500c205e422e8951188e057437142138aca3e4c48b417988960182047cceb07be1b2c5524061a26a018404780cb88c6084a047c08f003600740308f3d080200146a28009007e4444899835f1f263e44050825880c30184047803f031a032c13081791f1109860309135007e06342338213988e244c371418d8c360eb433341798e4e1c9420640cb80120e7c7c7801d07a644d40654061811e00fc205817922220634030869b091213e20c6c4c71b66311c3714179800a0ff4205808f001200fc1e98f8f240605541cf85411df505561fe8d45081619ac899866706be3e4c2cc803305221992065c2c71309023e01f861f011e11c435c8803003a311c16040a7830a265485581a8811f187c01f8005011e444405380610c39029e00e80b10452029a047c3fd0916023c23480cb09f1023e002803f011e00740aa822908ce02c20aac005007e023c053c48b091a187c00d801d0b1e311c27c885d0146033c2ed408f87fa3514245861f0e7e44cc1af8f9302f219ac14885990d0d00fe0028869000a00fc04a84d7003a101c3d880a7031a023c4048d610e9e1ba422f867c811f00748639229001210141e98f8f0892023c0aa418d89ee08a48a040a7807e00743d88005014e0634203809509ae112c79f834b05421e0c22f8f48831b112c37040a7807e0f4c002809500161cfc224844b0eb6226a04ac40310d100fe1e98005007e025400580a70d7a1bec804412b8c7a0a346ec871b0a39029e002803f012a029c09586e10e9e063205dc6510f3a02ea0c6c6e110d2133430d8d56825714a445480e990d2187c056c1b11029029e002803f0ba21cfc3c98817224a00147c9800510d2006c0954095807e139c0028869090a120c00d84d30dca1b846bb9125063e0254053874f0319029e3c98559201102560c285d10956398c8558994807f001404a8c1b007e35843a88f93226a1e441af408f8b8a24f42a184d91ab100fe04a8c1b07a6023c00580051a8a03a401f8439002200741ff840106be08a410986e1014e11947a487830159084e39f874f206d068e2308f8881d30d7c7c8821f045e03d407482610e4e11bc3c191350343068433686e1015b0d2c056885c83433ca418f859d02ed03a652783610dc102560028f93226a068c23181a3000a068404a808f1a8a0d7c10f803301d20284109905110d103a62bc8d4510d20f4c074828100123e3c7778eeb1dee3aec32592468503187c27b40e98c3603a2130c40d10d1068e00281a107a6023c0058d450e7e11a401f800d05420a8c18f82310dc610e43308810812b06840d184630129069618a834683470f4c047800b000a1cfc23480a7074219844088868812b133404a41a1800a21a489a855f011e00140d18d450b32143c0d08465081a15e430f826106bd06860028d450b32143c04781a3034200742af80b10462069420084f704c300247c882598422039442741a5881a187c270800d1db21ba20d1c08f000a0684370861f1a8a16648288465014f) (q (ReplayFast.packedGroup 6 0x3bfc21b818b1ad60b0205bc1f1012b0fac74a4079843e1acc04a8079002246ec30f86ff08e1025614b86b306e611a47b19217080e0034238404f845e087c3ba873f0172187c6a1402f80c20d7c10f822f075a0cdc018800500b61d747c881ff043e1a34375826b09e202541b980a1005e02dc7b7804e83ff0a5c1b9846903fe3d8a19bc35f045e087c3ba80050e7e0cdc789854d0c3e0dd439743718d66170404889d5091a33ec36a85ea866f0d7c148800504ae00c4117821f00c21dd402d875d0e7e0cdc7c8837101720d8406d83ab07a225221b8c4f10b32028427a8ee507c20fac77b8e951432266a19bc73f06be08bc0028775043e0cdc05c861f006221a44b7433780c20d7c10f822f075a00cc018875d1f22025627885991ec611a41408095046d00c6018813d89ce018202ec1350b4500c67bc835f000a08bc0308f9101e204f4018880d023e0cdc36a8135162e0174150433786c2047c359830708e20af424585a0806304f419b80051f263e44078835f045e018435983071b3600c4760413d9f2203c41af800500c2095c1e683710df604f2173c58121da0b9a09ec73f07b204f2162c81905890f667c984f1129226bc2e94371845e0d844068f93043e018435987750e7e02442388cb306e244a41d543cd86be3e440788f93045e087c030873f1e52058e359830709e21bec0b141ffa42e0a020b1c13d02c6174a05bcec31cae3b4c77280b703fe0b443fa433780c60cda1d6c011087246ec14042c797ce08062b4843682fb0d84056801e82c7007c24682ae81230d8445a801e80c31cfc002817d02c600140be820100c20d7c7c8821f01f21d6402d873f11e60b1c29b80911afd0b1e28287590abe1cfc6a7857508f61e047be889b1e7244c2126c0f9021a1dd4126420186be087c0be8f9103ba05f41af822f043e3c4c030855f058e359410043a7874e20821d0c55f1aca01f43d5860b068317e44a2418581f2043439f801f10220612163c00502fa01842af85e082fb00140be80710eea1d5c39f86191d4a07b61af89cd160505f603080050e7e05f416383650eb207b43bc835f1f221f4c3ca822f0d0a05b41e78f1900dd07b60028061058e05f40f6834109ca24921a0c00500b601840be82c706be08446d28d6b0722216c4b088ed12ca220c45b41ed888a016c5ff81ec862b3b843d5860b0722255a163c005024605f4002835f1f260844030805b0f7e18e47708c8b0ac63192134c21f06bd05f603080050e7e1dd41af821f045e05f41278364814f029c434417d8e7e001402d80610eea05f41af8f91043e08bc1088f93101a187c05c82c7169a0a9413486b707da0bfe80882fb899a0d2a134c7bf0e6218e41348563190e303c4528c70858f01840028f930e7e0d7c1178775043e203430f80b90f7e05f41af822f043e018439f800500b61dd4406861f017207a47c880f10b7e1cc417d863b0ca21eec3cc835f04221fdc163872085f70d7c108870f0c721fdc31688630f320b1c3ef8c8e858f0d7c108832d0f961a64152882082fb1cfc002806102fa0d943ba835f043e08bc127c0b9024e0d820f6cda50e6218ec3dd83911b5e247c17f892c82fb1dd4002873f1a3a0d7c10f8f9101e205f40c1c361017105f61af817d000a3e4c03081830422016c14a8be70c721cc431d87bb1ad607b446f8c5a83db1cc432488831e1e1fda0bec35f043e34747c9839903da05f2069c21f1032240c5814061800a1cfc03080d302c71d5c12d80710eea18643978e93020a093a069c00500c2351402d80d30ef20d7c7c88211043e08bc07c816303de0d847be85690ec2224442d83150ec2224c3988dd1058d058e0698f9100c20d7c10f80e504223de40028d4500b60bec66e815b02c50c761af821f058636b412b87f082c7058c38587090e86261c3d58cd082c7058c3b042fb80c217047c8835f043e23cc1178f1301f203941088f79000a351402d8341091a1d042a1876102b6058e448885b062a1d8444887b71ba2279417d895481a700141af80d300b608440b183ac849b0d847be40d386be087c00280611a8a0a5402d873f0eee034c5ff824d0e8210da069c0610a0e0d7c117821f000a351402d890711e636a418e85c1047a34d42838907042239942bb80d2849b1704283865b049a0d9e59281f8849b196c45c8f711afd05562e6815482c73de403040d383e20a541b3810b1b0601fe1d0843680d31cbc74982531e25018600281631f260d7c030875704b601c41bb81cb140e1dd41264061800a058c1af821f04223e4408380e501ea1cfc1e6870500b601a403f830907b2224441a806080d31de402d8361014e02e42b48761112220d4034806180c2034a034c85b0c5a35ac3878715106a148403443cd800a0d7c1088f9101ca016c1e643d99f0633421e6c3671546034a1d6c3671546232c21b8743129d0d9e1b3870b0e121d0c55287aa86cf1d846e8889110b60d9a1d0c7430e8a0e44499436799d62a8c84b8aa486831cfc4db42f585ea121c1b1821f067a1cb418ec8ab24190c0e26c834a82c700141af8f9101ca084402d898f01a70c0c0698162862b249c3e69097130d0c1629089cb18822f5491f8c488603347439f811b136d0556212815485fb043447986b7083d0bee0e9819085e327b40ae90cf19810b563b88cae83df33740f782c38152) (ReplayFast.packedGroup 6 0x2fe4728c6a816b08440728775017e1d4c6fa8cb3016a1e0c0d08470817f1ed409d820c815f01ec034802f0e7e172c0dd8005226a306c7c98f9106be03940838211043e32a409d80ab103206d449040ab97ce083203dcd4500d301a41af8f91226a08bc00280af017e1f4c03d80690ef2001405787590e7e0d7c10f8231017e17a46bf80ab0b82458a05fc069000a0d7c117873f043e1de405780b90eb202ac7c880e5226a36840178123136e05ec1ee83af03e21a9c6ee87851bea1d9a057c0bf026a01a41af9135015e1f4c1178f9119c600140728231042200bc8e188be826b02bc034835f017e001489a87d3045e3e4467180ab135e087c03188bd01a70ea4066c3cf1e3102fe034835f015644d405787d302f600144d78f79063a033445d8069015617041af9135000a08c410f8f910ef21b1c05f87930ea6162c0c240af80d202ac00289af06be08bc10f8f91015e1acc06980f1012213d409a40d3800a02bc6b1835f0462034c0179135036102be002806906be08bc10f80ab10321cfc05781570ea646044db861f02f6222c1e88df50f0a1e5a0abc0af01a60d7c118802f1922336c0a7cc3318d6339c67784a7199102be069806906be08bc10f80ab103208c489a8f91005e16fc34e81b1101a03c430f848d13aa150c2ef83a706960ea43c1869f057a07ac05740d381561704034835f045e087c7c880f913aa39ac8e380cd86be08bc10f8250815702ac00287531b7201a41af80ab1f22087c117913503de25bc07c8f1306c2460400240ab805e01a41af823104020f2489a8f910e0e0a944c0406980d2034c0668305015617044b740ab800a01a406980cd1f220c1439f850d0eb21ddc0f18fbd0156053c4b740d3800a1d4c7c68db90b1625ba066c069226a0a5401787b51f22039406685c10b7e306c1e4864d0ed6055c14b40cd9f2201a439f80d3019a0d7c10f8231045e0b72066c02f226a034c7c880e50f6a01a414a87270e4a07e423580ab07fa0d7c9018211058a0334278820c858b3e44034872701a602ac00b801d005e44d474080e51b520b12066c3c90f6a0a5432680cd0ed6055a055c1f909222d7405581190b3d034e034913511620d7c11784d101a507362cf81cd0f2d058e1e487b502c50b7640c8367103d053e283890705b903366698ccf019a445a034c069029e0c160918004829f053c4b741498e6a05246e0414f800a01a428285771f2204340a7857506be087c163cf390551053e7c880f9029d09ae2158d1880d3001439f80691f2209ac60d8753058e37d46dc877d0d0a004c92c42c7800a464c135cf9101ca01a45f39135052a00bc100835f042208c410684f1117d080601791351f223a040728105021a0b1a0b1c63d0e36080466d4069800a01a40b18f8d0b2e25ba0b1cf9101ca01a4002913511622f9c14a802f0e7e0d7c108821f045e0834135806301e23b046cd816284d701a44b7420d879218f438d8cdb041a491c84b826a80d300bc00291350e7e3e44082810d01f20d8403487531d020394163c35f043e0b1612881f10ecd01a63ba80688583094c12b885c852f31fc62a8d69196d09ae3a38c2e841b193431e876b0e36110438a860b0a4a3172100c0b7248e425c6748c2f1cd2319a066c0cd19a507fe162801e832f321462e85611979062e63f8953032e159462a417f92c61f544ad40b78882362c3058cde80e327a433989e280c30ef41d889c080b32ac456f8abd00b22b62017d135005d00de8cf80370fe500be60d8061005e01c4002807f8eae096c8e4407b8246338a027d1c70a7900be0028061009e00bc1af821f05863e443e980db00f63de445d831c80f700bc002804f06be087c1618f910fa6036c030807b1f2601bc18e807d879e138a03dc00500c2013c017835f043e0b0c7c887d3045e338c03188c0809f01842738005009e351403d8061005e0a547bc84f100fa3e447408bff00b601fc05b414f883623a203fc7310c7a1c6c03f40b783e2042c7258391123501fe02d835f04223b846b589570ae632ea005cfe1001501f67bc8d4500b607c42bb89dd1d2901ee03084f1000a013c03d855f0bc200bc5ff8d45052a016c03e83410c160d7c10887aa80f7001401780b7009e351414a805b06be368403d807e816f3de4027c02f000a0d7c10880b71f263e44072804f088a0014017835f042202dc7c98f9101ca0184278804f17fe016c0a7404f97fe016c027817f154502de00280b7005e2ffc1af821100b6018414a812309e2013c0a7c315124902de1af8211005e001402d80b71f260d942b48bff04022a8c09ec761112220d442d88451ad6320c611917d18b102de002805b005e0d7c1088bff052a02dc2788060816f15a439884370c7a16ac38d8ee11ad6320c1a28cba809f10dc38587430f56253a018c7310c9a10dc3b2876b0e1a1d0c182402f827a0d7c117821f00c21acc3ba8005066e013c0178d451e2600c47c888f3029e03e41b88b4d043e23cc30f873f03ba02dc150846708f61814260845d081902de3598297031614bc234800d016d062e3ba8702816f485c2384031800a00bc6a2829506be087c1178f13009e00c4108805b1f2203e410681dd17ce0e84163402f800a0d7c027802f1f2203942b480310422018402d875d00f213c42cc80a10ec23814772889110b620d405b80a70bca))))) (q (q (q (ReplayFast.packedGroup 6 0x103c8bb41dd8e62077444887610e12476a13ec557024623220eec83503b909de1dc89a084e30e2436c424f849e09be1af8d9284d315b42b88e8284c310dc3b7918884b31d143a18840849f0d7c12787c100c62434724424f833e43148b691010c2a10bc695424d864a3922125c38f0661091e5058563141908de396869707dd08c65af8a8f04ee2c2a117c823076a0f041d9421fa0e240941bb42138d86403a106c2bf1e3d074e44b87a111221ee40e942018e22147c18d41ed82b207ae0df813283c7121c17d81b283bb30e432441d3893a1bbc23586c91a0506ee632863318d106d608f8fd8836300145218563149906860028f76802b416400a419fa0b200220c5c5bf0b3d06164669239119d060e35a900e82ff1dd44e8417b81ea1cfc111894b1afe1fac4544179871e234a0b1c0cd132a00e401f4157865e1f6a0aac8190495025604a8ee480ef18d403b82f28293052433d8c2f00e62b9a0a4cc2700e62b7a0a3c975146e01cc5024135800a489a090c0f10202007a088c8591be5043600283af221a2f22074cbe917ae15845ed40cd84fa4782063c37d177502fe6a781dd1a6902ee3988886817308543d5406980d2305a05ac4111bc901ee03d88ce815f175c1e383a2815b0d7c111854c81571ad451e408f991233042b08c6280f3089c03c407b8ac6233203cccf31b6901a62b08c0c80973c4c89b404782d209ba016c67b13d1001601680051f2203640f6402f864219a2016c02f005a1d447c4802f0b0600b6017873f008e1de489a80050ea600b403c8868805b00bc02380050ea60d7c117821f226a3e443bc802d0176012c16181ef0b8601ec40c8068809700bc0028d6306be08bc01686b7015e25bc002804b1f21011e0178c1b005a1cfc02385d1000a44d46a28d630ea63e4c7c8835f01ca041c07a821f195241a4074829110d237d47c486e10f061df42af80ad006a32cc25b819f01562ffc0478121120a114427f8c70815717941a886911dce0fac74c404b805e1d4c89a802d0e7e03e4086810520d2094c6fa8f890efa14c4025407b98361cfc10f822f1032188c3974047805e00143a980471b7225ba023c005232600be016873f008e1de4002913506be087c117802f017201ec439836119ed01ee023800506be08bc10f873f0ef200bc05c8f91183600b403d8623024621b411b407b808e00141af822f043e1cfc3bc824f005d01a6241804e805f02ac0239135005a1cfc017825919ed00be0178047183644d41af82111f220394156807b211a1f4c0ad80b51ef201a405dc4e5005902d6016804706be087c7c8913500f607bc2e1822f10321f4c06d88e9090614f4161823704a2471a03dc047005e306c89a835f045e087c1088f91005a1adc17e807b015f20341f6861f05fd01ee1e482ad01ca044467180dd075e483415282d515d601ec1098f22814f0ae438340698792193431d876b0f760a5c05390cf198a425c65e40598d960da2023c02d09ce01641af821100d2306c89a802f079204ec3da85410c7622cc3dd88e7008d016602c913501d200b2056c5d11032120c49e8b9d238d011e5f78ccf15b2334c196804680d3351402cc0ab000a44d414a802f0f6a0164370839f015e1d64123806902920d7c1088231015901a603480af805e016489a8295015e0d7c1088231016902be016835f043e02bc214854c815f0d7c108802d017600bc02c913509ca0e7c37082950bca18bc70680ae817708c425d40b5879202be3da80ad8c761eec66d854111ce22ca02cc00500b2048c7c8824d12dd01660169135005e016405780b501e204041b080ad0ce902d63da8260815f00b489a80f9021a09a40be4059800a44d40168363043e02bc02c82f5090e0cf4392830080b302bc0178005226a0d8c118822f04220a5402c80b502360d8205ac00506c600b489a80ad02362c0a057c155005902ae273802c814f273c4e98d6913b501f661e8c430c06313202cc3c911ba062c03e80591eb605fc6b58bf713d23174650815f22b9012e0bc804a80fb27c4300896303a61a3a038c8750c7501a6436802c80b3062c038867317ee3174650815f22ba256a016c73f00d200b43bc8869226a0164002875300f332cc6b18ca900de187c6fa878306961334238405980d200b47c880f506be08bc10f8f93226a21a43bc873f000a016405c861f00de0b0c066831c80b30014017802d226a0d7c11880691f2203d4072821f04223e4c6a2807900de0c24161831d00fa016203cc069005a35141af8231005e44d47c880e504223e4c3bc80a700b21acc29685990142179431780791dc60f9c16a80be80b30b541e4805906f618040af83bb0c7a1c6c84b8cda80b301ec1dd805915cd01ee1e488e50c7a317462a8c9718cd00b6002802d0ea63e240348005226a3e4c7c88107005a160c6fa87851a7641cc0a381a8805b01ec002913500d20d7c10f82111f22041c0728c1b1a8a3e4c5ff802f0276031c1e480af005a02ec13882a90baa33249038c6a805b04ec108802d09e202aa057c0691a8a306c03d802f06be08447c880e5117e00bc03d913500d2306c6a2835f09e2084409d816280f701a439f877500f600147c8835f020e03d410f818280f701a4017873f00f602bc002913518363e4c7c8835f01ca041c07a821f06c221a405a8d6305021ed409d80a1091a) (q (ReplayFast.packedGroup 6 0x3e4408280f106be00f41b087dd0e7e1dd4686824b1f26084402d85d3091a017c18491d880ab364c3e080550473046c4e6868905f508ae770918880ab1f0402a8063023e3c640eec25706660a8208ac389071e284a029c5c700a5025e12b809680ab048c3e0805509ce016c02a833b04560d541ba889110b6392410886311ad6045202ac05504560d5412c805b0ec2225c3d081dd010a0dc425982110dea0f9c8f1405580aa08ac02d84e706b10156115835504b2016c39987611122225c42d835906ca093402a86c504c208e413b85d92159015602a913d06a10936108805b049a0d9a115c22b05cb4654172435182e61922115c281030208ac10e8f130a56163489e835086571dd43f5832a827b06c42b4813c858f0e3c63a41b1871e06c205fc577017e14141af803d058d0e561ca83a18e8a0e3c526439584961d84448883505390e0e6f69239071e291214ec29d07030e3c521411d8aee047405f8f3885ff1ddc17f437b8eae0ddc338811f20b50dd61c490f886e7048c609437187122d1c599857b164d0c361c4830c86cf195c1aa8761112e1e8421b877307121bd458343659ad608e48ec4115871204521acc181042209641aa87c723b10d561c4854486830064129906885cb018c8cd858d161e10b420d872d0a16380c3448253041e0a6425e8da306810a062128d9d0501014e789805285031b142e6842500c61634356847b04e203cc39688c30d12094c140829905ca467a1a8c1730302084402d8ee11eba4624207805b09320394053873317ce1eac31d87170c161fe41ae8b5a868b103c7ae81738ee22d0a077c01302e603bc8f043418b1a03fc61a4303860611c219ec485003d0bd62e288e313a90b7631d90bd0f5501d603a82dd077e0bd20d7c44b035d0cde391871c866340446c082bf003d0cbe18d90f48307060c616420184023872191c5cd0b1a235218ec73304323c8a18dc2bf07510c567a884e91f610c36593856316650156243805f17c21cb402a4309877a0ec44e143059f2204d4383418186be06020bcc39102f106060c08043193106061af913d06be0602180c8fd1f0506060c0826f87122c6a100c3550f5506061af81810712080413781d783ae159c59b426f84da016c0c08389040209bc0ee858d16962cdc702834483bb0e240ee420184de048c13641dd80b60b720c0c26d03ba0c141c4920900b61d74398893f05f648242c48b5b09e22d8c0c08b3f0ee20804324840f11060c047578b5e830348242958d9d04a6103c355818116be0b0c58541dd98f20c1413683890246016c0028b2b0f520772182c75d0342304a180c4f100c6171c23d824309e61c9c39685090bde094c1408299113a0dda17fc73d0a0e424c295426d84da3d920f4c07303d10bf61c4838115e109b63ae80050749085e30587bb0f8609b46b54193842e476206fc219032502d630580b501da037a17dc25b0b5d077620881dc85eb476410c807485bb2d2c595847f163509d613a8b2b08222c6a162ce05086d037e38880de8587188418640d58c3e0352138c50912d909a643c887c8427113c41842018e661f3a0f4c3c1093d06ee1de90ce817b159405e41a5876e0e0a0c0c77309dd015623b80550301067e7ac866f19c1062619482e08307330c23f8c64822b2c542088b2280eb2b4c559847f157d010e0218213002b010c5338043033e0d7c3ae80150192232200ac19f008603241af875d00ea427c3b781150eae00548fa8183081e12b40f44183a3de079c2294115808647d4021835f2206067c00a840f0192282c091824703b903268f78e5b04b6466414f80c9034901d60c180438086062403a82370a6903ee1c4909080eb10ac021c35f0eba03ec03a804322ee232203ac35f022a364a021c0fb0312067c08a80750086308208ac0fb22da067c63c8063053e0a8c12b891281f7067c1af875d01f61b0c1008115119204dc0938270822b080407d819f06be04540dd420181f61b0c207818906be00543ae82011192198c19a9059026e1d0c210876103ba224441a85271b0e0d6447a420181f6103c0cf835f002a0454505812304b228346968760822b1b0c2da40fb881e06240cf835f002a416420e842f01f612b403782bd058a07a408a82690cc507a63ae8a0b0646285207dc35f01f610742178d9306be067c08a81bb8246091a08ac06302362fe414f40fb881e0d7c00a80fb07960b0c1af80fb0796416415e819f002a048c12c843681f70d7c207801501f616ec16140fb83d241640cf8189085e0d7c207801503ce164c08d8cf301f6484409182590ec2224444b88350f42045469d88af01ca080208ac115072a13ec0728523037507a61af9059081e06240cf873b0d76435415e83cb09e20b146c9812303d10b1600a843703ba472a161c1dd0cc508063b08891106a08042938683086d03ee0f385cb2402181a021c08101f6010a0c4c18904dd0af61c48b04849f28342b38a1483130624127428184a61b3213ec2530619093e127835f04fa005482c8259052e0a02154c76f19150a5e1c487a8850344f43e0843705021ff213ec24f033e0d7c13e8297141509f61c4827c852f1b0c2f1427d86be44f41af819f20b21d74127827d002a0a5c2b68b6321322d7c2af87310c7a1d8c154856b16b62c6c8f88b3e85530d7c5a54297a27a1f043fd828183ba) (ReplayFast.packedGroup 6 0xfc025810300a6094c00e80890b2a00148e9873300ae0b54068863d113a0d1c38d8143009206dc1878d0b041e103c10880b680af2404006805706263c6202bc03f001a012c044859501ca00148e98057211a045202bc00d0096040c029831b007e0034044804b0b2a039400291d30f6a0452025c5890b8e126c89b806309e610b4025825303ae050a006c00d00c6015c0ee878a80af015c00682810b1a3e3401f80ff0246001489c823901ca06d41cf81e902a62d34152820b19d9054e399908d0c863dd41cf81ad1f4207240a941e980c614ac0f2c21d0d5d06d62c680630d721eb40da841b035e11a20e4c473195d06d607985ef0d121b3a0d6c8dd17fa0bc207fc05701fd064e12984bd0325037e2f2868a801b037c2c680630d5a10944368271001a3d8a0c2c7f307e9054e6068c17179e27143018c1081bf464441780570c4a03fc0068541007e015c002910301fe03940068e8101be0454399864d0ef618f43d081ad024618bc0a98184835b1ccc31e871b1ad601d45ac415384322d9208ac7330c761fe431e871b00c600142958d9d04a6103c14f821108821c5c305835d16b1037e06f89f519922d945758c33042207640f4400d81e6040c031875704b648d400689de81ff018c2c6815281bf27d45b28aeb01be30ca02bc2e5232a464401f800523a603fc3998aeb00ae084422b82d50c7a190c38d91511eea00fc8c884571ef618bc07f85cf019a056c2d38cae80af464401f8457161e1cb439584fb01fe3dec2e7873d000a1ccc8e9862f05aa06b4037827d1e26015c1518115064a0aac35984710b4611ac152897d063a2cf20d6cb0f03263c4c216919a8327094c7f181b5028506165688ae70bee0fac37a4183843201d639982dc807f00fc0d0807483030e441c78184827b03648344075807e364a02ac00505f100fe0918075007e06c402a8075000a3e4c1c7896900b620cc8ec403f80ea1ac401f4075827a01d41c7805b00aa091c1c485110325050635b848709b60d2c396920d1a0207248e3413d807e139401f807500c604f402d805506aa0dd4448885b0282084414f8257023e201a0a0cd6b1672476209ec05505f6084403a803f00b61394399835506ea224442d862d0e1e13b203ac03f09ce015403a9103007e016c3ae813d141a1d142c682c50ace139450a413d80aa01d4881803f00b6163403188f11f32094c3968143023e13a444e8299042208141158d810642201a03ad195007d017636e8d80807f015402d803f00ba01d47c98181042204f40a081b1030505060d8814083071cfc312884523b20a5416488f9060905060c082110c4a25ec8ec409589e20226031923509e60bbc1a3407580b600fc02a829706ea22441c48b2b04ea43b453d405d80aa016c02e80051f2604f412581810ec208448ec82e71121017602a835500b601d201fcf79007e13c401f862500aa02540c085c70b1202240298205040e440c39e805b03ca017407281830eee141c0a088550751060e0c0821122061ccc0b9826f0c761eac3fc87170c160d74543899d0f1e2d5a0a0c05b007e015404a91030302017407282111b3a103c31888630f363d743b9871306ba2c2a04ac5c703ce03fc0d6844280bb06041088f15068a090a01fcf790e7a015402d8625007e163404a823f00c60db40a084f500ba054c01e8245003a080c7b182a10a661c0a0a9c159023e060a02ec58d01fe173c8cd80cd10f602242e4841b038a01bc10686b300b9050602a821100b61d5c17f8141095a08aa04ac05500b61d740c0815323362854506840f0e8a159c2dd8496801f0c1c2ce84d3001d00fe04a875d00aa016c31282ff03ca060417d80ff0b9e466c5878a15141a103c21686370a163c4c3a2856717c600fc12e82c3213d079611f816380c648d41778912822b0a7c1518257068e3d0c75f40958eba015402d8095042206040a9919b142a283408a840f0ace0c0204ac58d00aa016c3ae80951d4e054c12740958b1a0154312823f00c602540ac8d3509a2047c0c185cf233607940448163240a106c037832f04a6075e44e82a08307033c0f9409580b6015407280ff220602548ec4153830203fc2e7919b161e115c254841b085a1cb42858f13007e094c107820d00dd025632e860b1ad61eac43187130f360d740eb405580aa06840c184e5012904f600283a0812b025402d80551f220d7c09187dd01e2087c0c18211007a1cfc2c9813d0eae293c225878d03f2443a04ac0551f2203c41af803d06c21dd43ee81830e7e164c0c384f10d7201547c880f106be00f41b087dd035e060c2c98223000a016c13b91bb08d209340a986a9012909de26f834a849b015409181b1043f060c02a835f04463e4401e8250830f1d5c3c6407786da087c03b418380aa06840c386c50d72060a0aac77702a9061e02a8f9101e204147c9835f044600f4072800500b61f740918187072a170c40c88ad090626bc02741f980660db20c3c1870307016c02a800506be08447c98f91020a060c1638ee0830f01543ee875d1f2203c40828f9306be088c01e80e5000a1cfc02d877506c23434125824d0f0a1e4c19585690ec2224441a809104960a72048c81913aa12340488187109a2f840fc424d80aa3e44078835f007a0d843ee873f0eea343408280e5000a016c049824d08da0e52126c055000a))) (q (ReplayFast.packedGroup 6 0x72e003818d06be088c7c880810e4a00fc04a821100c23b840e586b903ca069c12482e30b45069e0f881a71d1107960038095007e194a0e5c95f071a29b202ec095031a1cfc003803f0e66189415681570686075c108838b02d207943ab81f903d2039401e810500aa40fc52783771dc21f640e583f709863d3c02e83af0b66056c100820ba11a0bc2100c2ad1b92220c23a86c90de233ba02ecee10f6a3e8c7ae8ced00ba01220fcc757000e18940b49069004a00f40f4cf910319079600381d704220d0c01f809502ae0ab46e981dd8f56182c67341d786be063209ec7570279073676f8ec5073a22ac73841c9873e3ba203ec9cf00fa2f5a0cbc7330f5618ec38a860b106e31740cb8520835b15bc2288c5c834b3514050859902861c940a0821b0d72123418182f4833f3a040ac419594ea19dc673418d812a001c49f417b980a069465741759b8e42ea0b2c7570f3e3ca48e44163918a0b84273891c812b1d4c2c880948287058c7c8808104460d7a062c14b1f1102568e181430ea602548c980071f220d7c1118f7f018a020202fc75308de1df47bf8d611f221ce402f40c58ea611bc3be8f7f1ac23e4439c800d12de017e06083f90e5e348c20483ff0896097c0bb818c801b1d4c237877d0f063dfc6b0835f046a3e4439c8619099e1cbc2ee83f902f6102404d84f9018a017c051800c8287001c073c143070a0e3447f4095a3861d4c0038625012a464c6b080e71efe041c6cf4163820e023c1b18169025b41a47d280a90259041e1af8f91020e03d4012906881cf001c312823f0686191c07381439aba2362073c0e70d020ca475040e7871a0e1446d409f813e0e341c288f6813f23441c38a0e812b0844003835f0329023e14180818102408409e408186ee027c490400d92421bf2003c03f000a039c0038d63011d001e04a869d01ce00340028007035a108a003c0e70392001c0068005039a02046fa90bf0f0a072c0a1913c810300145af8081001a44f447f81630ce61b2c1f386f11106216c437819f237a3d0420782a508d622a41d78b1b02ea11cc42341439efe248460f4081800a35b2003c1c901ce003400286b903ae2f8468282b9079e050c00380812279050e3ba873904b616dc0a186190a96443a040c61f02e20d84344808102c9075e0028d6d01cd07361dc80e68393039c00285ba836f058459e419b83360bca0a0c5e50c5e3bfa073c0951efe025434e8141012a0034002873301ce464c7c68df50abe1e140db8d51129a2cc4326876b0c863dd419f8d3703a224b446383f3128106de5988733070e217c711819881cf02546b18141001a00140738df50f061e140db83870e66426431e8b5f035a058c33982cf0d9627f454741b78eee096c83981cd0ea61ce43968d2281cf02540a0800d1f1a37d42c58785129a0034002873312c21dbc326876b01cd064e49c895d11fe24b43a4819281cf24e44968d6901ca307c0734141812a3dfc04a869d036e02546b1800d000a050c7c6855f0392058c2af81ad033219cc1c381db166e129c58d81410bca217c704916e8393058c4b2860b0e6623fc4a689390e92129c0c9891f0ee205044a041b7812a00340028f8d0b16251a0dac387165506b61c38b6283330e1c5a5416392ba0e1c5ad41438eea1d4c39c825b0c32348a095cb35070e24da074c95b070e2d62068c2711c0610cc084849a816f45545af4095801a0014609408986720a82025cc6f1255003601f8005001a012c2ca808e801b0014006804b00c602242788595007e18942a0859309ca31ac6738acd01fe03945b2815901da079c4fa408984720252025c00d000a00fc0258d630112474c068833b0472392409180e90422182c05b841109ce2c6205bcb2f02850226091804b1ac6003401f808918d6332405b833b1c920844399812b022902260258d63007e332401f800d009600146b180890332058c5b241999ac61044273803f1865058e3998c9115d6158410c8114816f10442738c32809700fc02580052386023e1dc8b648097470c091804a80af0b5418a908c809700340258163000a00fc04781990112015c5a48cbd18ee19cc27e8749035a182c1004057811e00fc05b81ad0ce6182c002803f0e6618f43d587a1042212cc0da805721b2268a0dac7330c9a1dac30586730f5600fc1ad8d691921066601f80050096058c0478199035b0b540a0908c83331ccc31d87bb19ce066484b419389fa0d5c48241638096018c11c923512020bbc403415396ca053c389862913e9053e27e8ad513e9050e06883b900ae3fe459a412b8ac2324208ac12b0e1e1c44707844081ff182c399862b1bca2184388911c811f00fc677404b801a470c025803f0091022601f8c6a809700fc8e1804b04720014044808f01d219cc450885b11060f9c37a40e987722d62068c3b91651023e1dc8b608113470c006804b047200140448123011d02d65aa809a811f00fc6358733016e19cc45088950d5621843b987110ed6147c02b8069011e03a405a82b913ea41d416a40b7807e339a044c03f238633ba02bcb4921522ca2025c00d02c600fc8e181230095014e2b08c6a8097053c648404998661044635400d801a13c4006804900c6012c08181e500a5012e2c485c7226e126c2858509085a1a240c9845880930034025810300c6014c12982a1001a) (q (ReplayFast.packedGroup 6 0x3e242af8df50f0a1e0c0238fa70e7204dc0348077007e01860378bff00c2074478d872f0c1201f40ed88fe80fb1cdc1c3819280c301f459588ff00c207da03ec7370c9a34dc3b585d511c635440da91fb108d01de39c861320b21a8c3978ab501c60332034c0130e720f2c25681710c261a8c55a91e080c31754471885e80ab000484d40478ea611bc3c18f4d201e1df4308873904b63fb475283fb0725001e003803f83322532003c00701cd00d63a9873920b2184c2ae802f946200d469140079efe00bc3a980071f4e1ce441d83d1007e184c487402f9efe001c8818f8d0abe37d43c18b110f0a1d4c39c9193026e004c0178bff17ce184c40f402f93ba00bc39a81b50fdd00be69b85d5005e1454839859e805f35441c3885e800f0004003802e807f0d048398cdc805f2d041c38942800f440c000810b03e2464c08989c91a8e00047c6855f031e1cd439b8b20800306340008077007e001c7c98f9101e204043ee801d02aa00bc383811f05663c62017c7dd0c36112c1bd825f023e3c62003c03f00ee00040c6800703ae18941c5875700aa0e641bb8207040a047c069802f07ad00fe00084f1012a00fc0c68007000201dc0eb804700c242347c8810504223e4c3128a61073e1394034807d02ba0ef424089f080c33e4408287dd04223e4c27280990f6a018427880698c4a2984049404783ae063403b8f930002025439f8007007e18941c581e9020204140908207008e18942788068808f189481f8169071608443ba80a70d6623e40a882af091e011a053c2ad0c4a29840ab83431ba6024c35b81e309ba360438388490f5607343058bf681273d743d5860b2095012646b804912e901a6530806881230e34495407d8282037a034c15706860722024ca4b017a2902000c001024601da000c18d021a0d7c111823504223e440728049012a1cfc003803f01221d5c0008f930fba03c4082832b0c36055453a908d19da17943178093051e0a2c03487790e0e226c0fe910f00663882034c9310e660184321863b1eea20dc03e85211232139c03440938c3605ec3bc870711360a943c38110800302440c6810d06be088c7c880950e7e00fc09e803300021664050841312de252c0608186800335140004091812a001c01f8195031a04341af82111f22039404a803f01223e4c3ee8105012602646768ee1077a27d2027c5130b86013a04cc61f014d024e10880ac81230634086835f044608447c880e5012a001c01f80810e4e02442cc80a114ea047404987b501320e34059411d807e001c04a818d1f22039453a80a10b320d7c11a821119c6047468283af209a3714139411d807e0254056c7b500c2065a048c007031a04341af82231f2208d402486bf012a00fc6a280f9015a024408e8141071a0ef44624141877a25d2048c2d5211a1704048411d94ea084408e4129871a2472086c129024606340948f93021a012404a873f000e00fc31281630eae075c1088169071605940a087791f22130c02a839902023d3c4ef8f6914ea1f642d682ab15c1050604a803f055a001c39987b502822bac3288c050f320b6c1458a7482cb04a47bc818c82c7025401f810d000e0652094c10d0092063404a8007007e18940eb838b02ca1d640b18f911296081c102820306ee04a40ca8c190f3e01bc1eb4163809204340eb803f000e02540c68625032a367c04a803f02ca0844003805d0ab642343998a7505160e340b14165800e18940b4803f012a06340ca875720d2009401e8f9080bb0174502410d80ee048c312800703ae0e2c1088095007e063403b8f93055a01243998ee1021a05047c8839901ca08147b4879f02b6082a0a0c095007e0594676410d812a063403b8f93007e001c0eb8f790c4a0e2c10882ad02823e441cc80e5040a2bac53a810d032e1c3c84689f502ce05ac6194141855a1ed40ee411d8f56182c1c6895a81bf24d453440998f561c5430581ac812733fc0a04077812a001c01f8a75071a259a02ec38d11d501260c680950e7e001c01f879300ba048c0498d4506be3e4401e80bf013220f439f8f9101ea0d7c01e875907f2143c0bf82231a8a0124572917b0efe01da024c6e1073e3844799881100923bf204cc625004a0904103809923da298204cc34302ae026205fca71071a258a04ccdd50aa60f0c772409380ba02540c680070c4a024c530809906be088c08e896e8133001c04a86250126298402e844f031a3e440eb8169007a0094665409380ba06340498f9106be088c05f896e81270254003803f0686055c0d3400186be04f401987570e7e070c32d88f30bca18bc000897280bb017404a8007007e212a02ec18d012a001c01f862500ba3e4c6a2835f1f2203d42cc80a1007a024c1fc8223034a05540a0409382ae0d0c772405d812a06343c9803f00ba3e441af82350446026406f80f1020a05540bd8779023e1c1c17482b30126201c2e9417b926218bc399817b13e9037e04c818d00ba3e4409e835f00663e4439f836d12e602b44b74099831a01741af823504223e4404a8793000e00fc0e580f10fba04143298cef03ca092417182ed060e0e7c06f9047013201220f2c0e51ba6065c03081c906c2029e64f80a683931b840e441cb800e02540c6835f044608d47c88793007e020439181cb03ca069c17182ed075e1c1c04985c119c5) (ReplayFast.packedGroup 6 0x6c400283810ec2224441a8383006a00ba016c003001600b4025402f871e00c2016c1050341002e0018043009e08ec025800b01b201e2005c0030086341c027802f1b42084402980050686055c00586b50dc20e7c84681c91bae39340308147029200b2005c0030086341c029802f009e012c00580770476089c0788a3c806b06bc0ff400b844e08ec6d08057000a055c1a182ad04220394207841d1e7a048406e80db00ba02fc005815f006a374c024c67b14e900d6024809102520e3439a80548017001439f8073006a15240c585fd1b9a372c024828d001500d616a803511ca0242039ca750b3202446e6828c80af0014072810504a201740f8809c806b0b544728a40806325a463d8436805f012c001804f008608ec11380e51a0e0014039803500b601f407884e50242092c018811f005e07bc06a8806806b010c213804b0006013c11d82270422014c683800500ae01f407884e5024201e41a182ad02ae2bac03f811f005e17943178b4d1b9e00d203fc17d08521b841cf85e50c5e3b9a03ec4270d8201de00282630a7501ce02186c10096000c027823b044e014c002810504a203e42e6808100f21e4c19b4031852a05f42148bff00610156462832705c1014e0218003009600143a982692386023a027c35f0005012e7c880028087000c0218005008f0004532838f008d010e001803b0ea603147c8403b800a000401d803f82f2298c1c68952807700143a981431f2203e4096835e8047049c79e400380061f9400180e6802b1854093801e800f1b0c30b82250a01000e0018015000e008c0a2803f1cf2049c6794023800600542ab803e802b000c00a803b000e048c00a80012191005600381230006001c01f86c3008a08b40218f7f097245dc09b87bd002a23bc05b840f085610bc30786cb20c2008c2108b9923d611cc85c882a804744e401182a506d1010e00183f1007f00048758f7f000d00ee116803e800f010c00380031cf2185c8bb86bf067608b417b803b0c2a007c82c829b098a40ec8384043800e358c025403f887a010a003c003007e1b0c2da800680970004875403f800e00048e190ea800f001c34e8c12802b0cd407440078006005402a822d008a1b0c01f8007008645dc8958137085639e42108609126223bc09587bd0caa03a405b8b990d96175c7ce403f800601543a981a322ed0056001800700aa08b4361804322ee44ac09b840f0856005489c80b70142012c075880e802b39e439287290e5a08b404b9177085e44ac361873b1f1a1194011911320761eca003c00307e20152001c05300061f0400384f100e601f4003859300c6047c001805b0e6201dc39d81fb002a0db41198221007e079c08d8137072633cc79e86b508d23c6445e840504ae43a442a82a107960af4192804f1a7a0c32027ce9507c63bda01fc00300fa001c03b803f00e60054110825903f6164c02d873122060b14186804f0ff6158c03f9189055207546f3407f80c6164c30986b5026e024c0e385ff12fd013e0fd859304b2440c162830d009e0054110806302e61fec2b1807f0dc222f48c481d501763b5c72c82d1159d01fe30986b50aba137c2be407780023264001407389ca001a001c003000e01cc2ca893e80e732a4464406195ce27c41708c2e8007000c029c00719520dca001c00309e2001a001c0610e76014c001800719522d92001c007195233bc0038061195201f403b91d300e6000c64840739952018c2c9811f20c2079c0e381370d6a3c64846839f04ae0a841928de0800713940318593009e31ac27e8aeb13ea30cc076807300061a847b1840f248a3cec0e881c680fb001c6548c1280ef01840fd800680c30004003869d19b5002e6338c090312273a003c007001624fa027c959011a067a01ac2a51e45002e01a800b009e00d40058001158203ec030892f06aa42043d7805b06ea224441a874500fe3fe2027c12301f5002e02780770d76178c02780770d7600d402d800700fa04dc0058569166e16ec609856700c20dd43fd889109fa20d428f807f881e1574130400b80361cec3ab84e121de01fc30884911d4a04940054077809e00d402d807707122b3c2dd8b63007e12e4196865d21322d7c36580ba80ef013c01a805b0e6200fc03e865d166e2d8c2b3807706e901f61c4803480ef22444378077213208c4324806f220501de44888350aba103c213842b1ff2074c605403f8e761d5c4e690ef04b618448cc803f0029013e01a8001193100d60038cc9006a001c02786bb026e046c6094035806a048c03e4069885601da01ac007006a2d92029c757139a096c0648611233200fe1bb83930ab2038442a4035809e01f403480071922013c39b807d00c2001c8e98095211a00fc037805300690256027807d00c2001c2ae9059081e107421382110726474c63585610e3e054c65785c501dd024e42e82c121160a8203ec007182501de11b8dfa80d30bec4e6811b072500fe1cf803e80c316340e7826b1f3e219c308822106dd00fe6768e9d007e339a027c007008f000466d403f8c1e0da201ac14f18d500be241804e800f470c3a98739000200fc2fd8f7f08de1e0c3be80070c223d34017900e800f000401f85fb1efe1d4c237877d0f0600d425687851f12157c43e809f000e1ce40309069025a21dc68d403f9efe001c02a91930ea6)))) (q (q (ReplayFast.packedGroup 6 0x1cd403d82d71106221486582168057000403b86eb005224444cf8bbd1ef22e2403d804b16f61b2401590110d462edc03881b30c420e62038c60b0cf61cd403b800107ca02e40388a9b04220adc09083628097009c000807700963de44cf807900fa01fc0728f8080ff00045c48bbd176e104407f407d80ee000403dc3bd1f0a26d203cc6810cf62eba025c07704d2009c2cb835f1e923e2411d87830e4a3e447c9853b01e210740254077870a0004580407380861094138919e80d301cc0348b3e80e700040028a5506fa2e82034c00121b900e603480f90072142479a835e80d310ac1b1823b044e010c7e4403988562adc012403788621b0429c855d00d2105c01c803680db4654012406b83221f14919406586fe00a2030c1b71611017e0b883610d6e0ea408785a280bb0de4013405b91fe001446c40598b2e28bc1bf88d880af173c0684055800224a2029c0010749013600081b8809320945394045861600045b54015802a2a62021c58b0b1a009201cc5070b3e22e48c38d30802b00545da403584aa16ba019c22d008a0004257402f80022f1a013c027005300041c3838d16020014517402780022442012c043182500861b58033009228d401485b11c4a3a3c09f802101fa03d401a80531b1900860148033009228d401085b11c490086014802f06d600a40128033009228d475d83531d1e008401c80270eba20044558dde80733944009834302320b2c6ef804c804f01240198a3500520d4c0128ebb1d1e008451a80291ca222ac6ef8039009a3e2c1658fbf10c9008617580871d460b2c010802680a73f5c0978f8b002501260148025009220140298ebb04f63bda029c02507c639ec13d8e9480930094024827b04f2389a024ce1b051e3b0a01cc02910023e3c6ef403380520ea41af8f91075600f406d803303fa0b8c7598079068500ce0148f91005f0dac6c64029804a12d41e9892906be00340148273051609ec758402b978a2ef43658bc0805324a41e98f91005203c47c98f7901ca0d7c01e82111eca25dc63a8a4314ea1cd40198a73005e08a4152899f14d601240158a6e805f1cd41e980a906320c846a9815b005e31ec48281bb149a15fc52e402f8e6a46bc1b08d8114ca00bc51c40339eca202453a402b80da04d2014c929105a3e42006c02b0019009601280290b6e099a014c03906be00e401280290066082402a8ea900a619047a44055806628d410483a880a727dc1bc89f8807300942db8264804b00cc104805b1f52099418f80251d6e002453a4025806608244148053075228d402d90571db609947d480a51d9601541688e510072022c877802480ab209c502403380aa20a4019905706bd00ce02a805700b20a2c02d80331c4d016e1af882880b30824414805307523b6c1368f8e80af082402a882900a60ea41448edb071e3e3a02ac02900aa015a014d05f06221d3c20a80c31ee60d0c3c1802880af015c02c828704fe3b9202cc0331d3e0a2c75340579c3e0a2c713405585120a141478ee520ae3a9a029cfab06bd013e2cd85e680973cd408b40498c1e0162023c00103c2011c0028a68808f00040634043800a00d2020c00105fa441459a403f82123c4a01dc1751b8e268a01ac001099500c6098812f01462202017c411022900b6000826c8047000400440158432085457f80051459004e05480a30691003611483130751002e3998735147d000e00c80130489000600581230006002c0008f911a0e1d64002800d0e520d7c01e8227005a00540119002802b0d0c00a402d80ca00cc7f28376802b0fdc1f083eb072e0f547e3839a801b000c000800b06be3e4401e8227002a2d12000c00b0246002c001800500023dfc01f400b80060014005802d001a341c3f4802f0ef240046d38dab1026356a017c00b0eae003430880030e7e00b48f787e90082089c40f91d7087e3e42016c04b000600140068d070686002c3ab802f1f2600b43be846f06be00c401983f702ae016c1b640318ef21d5c00283770fb23e8c7d8839a805b00bc025800d00161d5c001873f12f2048444d802d1fd900be0258003000a0034683834300161d5c09e835f006600b43be836d07ee11bc017402d8eae184439f825d01ae207c12f91d7156a01ac21f8213005900be02d8156801b000c0028047001a267c005400d8016000c0028001007e3504001802f00161d5c0028107000200fc6a2800d00bd00be001804b12de002c001813d04ba0004002803f0e7e23cc4b9877d0b7900b6827855d02ed002e0168003000a002c7c98d45005e0e3c1c8807a805f0d7c7c980051f2203d4096805b0e8203946a28761112220d40c0402d8006002c7c9835f1f2203d401e803b00f2000c002800b1f260d7c7c880f5025a1d4c01d8d07044e00f46a280bf005a057c0558049073e055c1a186e11bae423402e8293017d00b6001800500163e4c1af8f9101ea04b43a9803b1a0e089c0ab834301ca35140168f3d0aba1b841cf802f000a3e4c1af8f9101ea04b43a987e714ea09ec75a402fa11a04ec53a8c91120a0242016c157068600b435a81c8805b3cf486d400b8006010c025804f0476002c016807901e20682016c003001615a402d80431a0e00b401886b50362001401740318086000c02782270096341c11d800b005a06840788f3d19e604842b4805b01ca) (q (ReplayFast.packedGroup 5 0x1403b8f91005a00241e283ab0f9235ca01bc005009229aa018c03118da04e201ac69d001100ce0028a4d000a175c52e402d82960a9a015ce971d0e1bb474c40258b6e0022011d10d24420eba010c59f00d1007e0028020803b019402e400d800a003200ac37900b50026029802d0011003e29e8068801300140254007800e162c8ef8f5e800f0094272806d0012010c0348001084a1734436858d0d5a041423d80e509f6001c36086c50d6e008c11782b10ee2193432186510c761db43ff879b001e007c00e801506ba0d340224015802a086431384d51585007603a8183003a00543a68ac2803f2d2c4d18b090c062cd200ec63b0f76190c03a8183002a2b8c1a682de801f334c5a989e317de0b3456c4007805a0024356810500da1734212858d08f613ec2728043000221b400785cd084a163423d80070d5a041403680090e6e010c2728103030a11ac11784fb00d221b4026897d0bae00aa003c5cd084a163423d84fb0d5a039408284e500da00240218069000221b432b802d001e001c00f801d16d61d345ed401f93661d344e9401d82c20de45ca8bab0bae0764035400f8cae01a45a589a316122bfc59a8061015d001e0048001005a37f40218069001201b4356810506461094003802d21d6195c2e6858d08f613ec13880f30ee20d3c49f8689006a3874023400980860024272801d084a014427485cd000211e416c872d0a16007c11e800f010a01bc197889f021e0cc2007d01f233e0cbc15f800e803f173421284e92336020c15d81ab02da07d200ec4250012139402180f70212007402b803f003e00cc042806f090a0d8422d40338012173421284e500a2010c00e810901ee0fd419e8072803b042421280510b9a000400e8033233e0afc02f889e806702140ce889f00dd0026272800100661adc0048025008621b400080330d6e1b1436080690ee210942e6858d0d5a041423d82b1007613ec31d8cdb16ca32446768bc70c1a1352019c04310da01a43b884250b9a00b43178033004a16343568103064611ec15a84fb030a11ac2d2876d020a00ec158864c8067019c021886d0b9a179401b916700661e4a01bc039127e43bc2e6886d039e00dc43f40438086355203cc5c300d101de0138a3480bb017447f405b804e0dfc02d40678e721cfc02940339a0e00ca025c02714e901060e082d2806700cc49f402f99262d54871914703e500ae1a98040805330a4033400d87a612d4006402786fa009c1c7802e804f009c01480010b2e20245e24029809600040148b7b1222165c038802b176d01c621391a50e4a3e22015c02b000201dc0148911133e2ef433d8f791712) (ReplayFast.packedGroup 4 0x6c00b88a9022e07b2005c0090046009c014802b00c611a40058317002204ca005c0030016018c234804f019e136c25881bf0052009400f878300321c941a586e1245a022414888568017008c013801f0f06000c005802507560ea40de8f0b2226018c90c400b87a612d46148f550082439c0cd802e8007009c0048023005600940148003120200140a6800b0265000e013800900560014016800303d500b672480128057009c00c801f0052009401187250f0614ec73c881b019500263e480088053202400440279f1a0022011c5b9001100862cb8008803f3d2400440199f12002200acf7f0011004e002801c801b001402a4001800a000438c400b8032000c0584005800200247bf8009004e00d40028013096a30a41e9802906be3e44006803d0062202400f8a7309f2001c0388039001600b400a899f1f0a03c442487e11f121c9401d83310066008c01b802100560a9430683e906d100ee03c8027000a1c9c392800f066211ac01b802118ea3e82018c009004e001402c402d949228fc2b08a568043009c5374013801200b42cb847d1ae6009c01a8005007600c44dc816f1f123d2400987270f0a00840198d28807700142d88f90806300b401a81bf019e3e4c0f9402d804e00b400288d9241600c201cca211446158450f402d8002))) (q (ReplayFast.packedGroup 2 0xd1a000c0190e4e007c3c28027006a005400180290002001c23d831708c626e2001c01300321c9c00f8785004e002401180250052018c067800b0006004426d8a09001e485c25284688023311c18b8db7201a003a005c1df000e02d2001c0270052009401180090006018c002800b242e11542648f630136) (q (ReplayFast.packedGroup 1 0xa40028063137205640e281c7062e001c25881a92489001e0148035062e028c05480010a32009c00a8003004a00140318159038a3d8c37186a10dbe) (ReplayFast.packedGroup 0 0x800500420072000c00d0026000428c801f0f0a009c01a80150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39342 : (runProg 6 (evenMask 217) (s39342,get4 s39342 0) p39342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h63 h64 h69 h75 h89 h94 h96 h100 h104 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s39342 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),Z5069,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1695 65),Z5584,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u104 Z2495 104),Z6672,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z290,Z3825,Z290,Z290⟩,⟨Z982,Z5200,Z982,Z982⟩,⟨Z1899,(R (R Z5806 u63 63) u127 127),Z1899,Z1899⟩,⟨Z2679,Z7435,Z2679,Z2679⟩⟩,⟨⟨Z480,Z4799,Z480,Z480⟩,⟨(R u7 Z1139 7),(R (R Z5326 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2093 57),Z5968,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u104 Z2920 104),(R Z7851 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R Z649 u69 69),Z4927,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5467,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2275,Z6340,Z2275,Z2275⟩,(R u126 Z3198 126)⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨Z894,Z5093,Z894,Z894⟩,⟨Z1744,(R (R Z5742 u63 63) u127 127),Z1744,Z1744⟩,⟨(R u121 Z2551 121),Z6836,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3874,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5227,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5830,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2757,(R Z7520 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u75 Z526 75),Z4859,(R u75 Z526 75),(R u75 Z526 75)⟩,⟨(R u71 Z1175 71),Z5376,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2159 u46 46),Z6040,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z2952 121)⟩,⟨⟨Z691,Z4949,Z691,Z691⟩,⟨Z1469,(R (R Z5487 u63 63) u127 127),Z1469,Z1469⟩,⟨Z2310,Z6420,Z2310,Z2310⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z913,Z5155,Z913,Z913⟩,⟨(R Z1789 u36 36),Z5763,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2614,(R Z6899 u116 116),Z2614,Z2614⟩⟩,⟨⟨(R u71 Z362 71),Z4746,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1070 u69 69),Z5278,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1995 7),Z5848,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2815 126),(R Z7616 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z564,(R (R Z4882 u63 63) u127 127),Z564,Z564⟩,⟨(R Z1229 u96 96),Z5397,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2194,(R Z6096 u116 116),Z2194,Z2194⟩,Z3018⟩,⟨⟨(R u71 Z739 71),Z4977,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u62 Z1519 62),(R (R Z5505 u63 63) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2380 126),Z6489,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3446⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3782,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z964 u67 67),Z5180,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5783,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2657,Z7142,Z2657,Z2657⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4774,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R Z1102 u54 54),(R (R Z5306 u63 63) u127 127),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5865 u63 63) u127 127),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z2872 u127 127),Z7719,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z609,(R (R Z4900 u63 63) u127 127),Z609,Z609⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z5415,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨Z2243,Z6260,Z2243,Z2243⟩,(R Z3092 u64 64)⟩,⟨⟨Z788,Z5044,Z788,Z788⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5561,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2431,Z6588,Z2431,Z2431⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z5073,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z5715,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R Z6703 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R Z295 u69 69),Z3830,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z987 28),Z5204,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1908,Z5812,Z1908,Z1908⟩,⟨(R Z2690 u36 36),(R Z7442 u116 116),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z484,Z4807,Z484,Z484⟩,⟨(R u7 Z1146 7),Z5338,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z5988,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2938 57)⟩,⟨⟨Z653,Z4933,Z653,Z653⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z5472 u63 63) u127 127),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2281,Z6352,Z2281,Z2281⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z901,Z5098,Z901,Z901⟩,⟨(R u100 Z1751 100),(R (R Z5746 u63 63) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2576,Z6885,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z330 71),Z3878,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1044,Z5232,Z1044,Z1044⟩,⟨Z1957,(R (R Z5834 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2766,Z7563,Z2766,Z2766⟩⟩,⟨⟨(R u75 Z538 75),Z4865,(R u75 Z538 75),(R u75 Z538 75)⟩,⟨Z1195,Z5380,Z1195,Z1195⟩,⟨Z2163,Z6047,Z2163,Z2163⟩,(R u121 Z2958 121)⟩,⟨⟨(R Z702 u94 94),Z4956,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1495 u89 89) u94 94),Z5491,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R Z2320 u46 46),Z6440,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,Z5159,Z926,Z926⟩,⟨(R u100 Z1793 100),Z5769,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2622,Z6942,Z2622,Z2622⟩⟩,⟨⟨(R u71 Z366 71),Z4752,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1075 u69 69),Z5286,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5852 u63 63) u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2825,Z7653,Z2825,Z2825⟩⟩,⟨⟨(R u75 Z574 75),Z4886,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R Z1233 u96 96),Z5401,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2213 u11 11),Z6112,(R Z2213 u11 11),(R Z2213 u11 11)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z746 71),Z5015,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u32 Z1555 32),Z5534,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u126 Z2388 126),Z6512,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3799,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z969 u67 67),Z5185,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5787 u63 63) u127 127),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2661 u116 116),Z7303,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z453,Z4781,Z453,Z453⟩,⟨Z1109,(R (R Z5311 u63 63) u127 127),Z1109,Z1109⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5869,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R Z2877 u127 127),(R Z7732 u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z623,Z4904,Z623,Z623⟩,⟨(R u28 Z1346 28),Z5428,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2249,Z6280,Z2249,Z2249⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z799,Z5049,Z799,Z799⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5570,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R Z2451 u127 127),Z6608,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z5082,Z864,Z864⟩,⟨Z1729,Z5730,Z1729,Z1729⟩,⟨(R u121 Z2535 121),(R Z6712 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3859,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z997,Z5208,Z997,Z997⟩,⟨(R Z1920 u69 69),(R (R Z5816 u63 63) u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2732,Z7458,Z2732,Z2732⟩⟩,⟨⟨Z488,(R (R Z4812 u63 63) u127 127),Z488,Z488⟩,⟨(R u71 Z1161 71),Z5366,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),Z6016,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2943 57)⟩,⟨⟨(R Z675 u46 46),Z4937,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5476,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u100 Z2285 100),Z6376,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z905,Z5110,Z905,Z905⟩,⟨Z1755,(R (R Z5751 u63 63) u127 127),Z1755,Z1755⟩,⟨(R Z2586 u54 54),Z6889,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z334,Z4179,Z334,Z334⟩,⟨Z1050,Z5266,Z1050,Z1050⟩,⟨(R u104 Z1963 104),Z5838,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2771,Z7584,Z2771,Z2771⟩⟩,⟨⟨(R u75 (R Z544 u67 67) 75),Z4870,(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨Z1205,Z5386,Z1205,Z1205⟩,⟨Z2177,Z6060,Z2177,Z2177⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z707 7),Z4963,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5495,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2336,Z6457,Z2336,Z2336⟩,Z3375⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3759,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z943,Z5167,Z943,Z943⟩,⟨Z1805,Z5774,Z1805,Z1805⟩,⟨Z2631,Z7005,Z2631,Z2631⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4761,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1079,Z5296,Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R (R Z5856 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2851 u63 63),Z7659,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u75 Z581 75),Z4891,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R u57 Z1248 57),Z5405,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,Z6148,Z2223,Z2223⟩,(R u121 Z3047 121)⟩,⟨⟨Z758,(R (R Z5020 u63 63) u127 127),Z758,Z758⟩,⟨Z1591,(R (R Z5541 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u126 Z2394 126),Z6524,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3488⟩⟩,⟨⟨⟨Z261,Z3805,Z261,Z261⟩,⟨Z974,Z5190,Z974,Z974⟩,⟨Z1876,(R (R Z5795 u63 63) u127 127),Z1876,Z1876⟩,⟨Z2665,(R Z7351 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z469,Z4789,Z469,Z469⟩,⟨(R Z1124 u94 94),Z5318,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5878,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7780 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z631,Z4917,Z631,Z631⟩,⟨Z1385,Z5455,Z1385,Z1385⟩,⟨Z2258,Z6296,Z2258,Z2258⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z807 u96 96),Z5054,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u1 Z1663 1),(R (R Z5576 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z6628,Z2461,Z2461⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z5086,Z882,Z882⟩,⟨(R u100 Z1739 100),(R (R Z5737 u63 63) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2544 121),Z6807,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3863,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1017 u92 92),Z5220,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1924,(R (R Z5822 u63 63) u127 127),Z1924,Z1924⟩,⟨(R Z2741 u54 54),Z7487,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z492,Z4852,Z492,Z492⟩,⟨(R u71 Z1169 71),Z5371,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z6029,Z2136,Z2136⟩,(R u57 Z2947 57)⟩,⟨⟨Z679,Z4945,Z679,Z679⟩,⟨Z1455,Z5481,Z1455,Z1455⟩,⟨Z2291,Z6400,Z2291,Z2291⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,(R (R Z5147 u63 63) u127 127),Z909,Z909⟩,⟨Z1763,Z5756,Z1763,Z1763⟩,⟨(R Z2610 u116 116),Z6894,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4709,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1058,Z5271,Z1058,Z1058⟩,⟨Z1977,(R (R Z5842 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u126 Z2807 126),Z7598,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4875 u63 63) u127 127),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1220,Z5390,Z1220,Z1220⟩,⟨Z2186,Z6076,Z2186,Z2186⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z720 7),Z4971,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5500,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨Z2345,Z6472,Z2345,Z2345⟩,Z3386⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3775,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z950,Z5174,Z950,Z950⟩,⟨(R u100 Z1848 100),Z5779,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2651,(R Z7036 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z4767 u63 63) u127 127),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1088,Z5301,Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R (R Z5861 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2857,Z7698,Z2857,Z2857⟩⟩,⟨⟨(R Z598 u92 92),Z4895,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1300 28),Z5410,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u75 Z2234 75),Z6240,(R u75 Z2234 75),(R u75 Z2234 75)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u32 Z774 32),Z5036,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5550 u63 63) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2425 u63 63),Z6532,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3501⟩⟩,⟨⟨⟨Z270,Z3821,Z270,Z270⟩,⟨(R u28 Z978 28),Z5194,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1893,(R (R Z5801 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2671,Z7414,Z2671,Z2671⟩⟩,⟨⟨Z476,Z4793,Z476,Z476⟩,⟨Z1129,Z5322,Z1129,Z1129⟩,⟨(R u104 Z2080 104),Z5926,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2908,Z7795,Z2908,Z2908⟩⟩,⟨⟨Z641,Z4921,Z641,Z641⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5462,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2271,Z6316,Z2271,Z2271⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z811,Z5058,Z811,Z811⟩,⟨(R u1 Z1675 1),(R (R Z5580 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6648 u116 116),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z5070,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R (R Z5585 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u104 Z2498 104),Z6692,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z291,Z3827,Z291,Z291⟩,⟨Z983,Z5201,Z983,Z983⟩,⟨Z1902,Z5807,Z1902,Z1902⟩,⟨Z2681,Z7437,Z2681,Z2681⟩⟩,⟨⟨Z481,Z4802,Z481,Z481⟩,⟨(R u7 Z1141 7),Z5332,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z5972,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u104 Z2924 104),(R Z7852 u116 116),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R Z650 u69 69),Z4928,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u28 Z1404 28),Z5468,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2276 100),(R Z6343 u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z895,Z5095,Z895,Z895⟩,⟨Z1746,Z5743,Z1746,Z1746⟩,⟨Z2556,(R Z6837 u116 116),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z320 71),Z3875,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5229,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5831 u63 63) u127 127),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2758,Z7535,Z2758,Z2758⟩⟩,⟨⟨(R u75 Z529 75),Z4861,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1177,Z5377,Z1177,Z1177⟩,⟨Z2160,Z6041,Z2160,Z2160⟩,(R u121 Z2954 121)⟩,⟨⟨Z696,Z4950,Z696,Z696⟩,⟨Z1470,Z5488,Z1470,Z1470⟩,⟨Z2313,Z6424,Z2313,Z2313⟩,Z3337⟩⟩,⟨⟨⟨Z87,Z3733,Z87,Z87⟩,⟨Z914,(R (R Z5156 u63 63) u127 127),Z914,Z914⟩,⟨(R Z1790 u36 36),Z5766,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2617,Z6900,Z2617,Z2617⟩⟩,⟨⟨(R u71 Z363 71),Z4748,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1072 u69 69),Z5283,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1996 7),(R (R Z5849 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2816 126),(R Z7628 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u28 Z565 28),Z4883,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1230 u96 96),Z5398,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2200,Z6100,Z2200,Z2200⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z740 71),(R (R Z4978 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 Z1520 62),Z5506,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2382 126),Z6492,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3447⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3783,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z966 u67 67),Z5181,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5784,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2658,Z7298,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z431 65),Z4775,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1103,Z5308,Z1103,Z1103⟩,⟨(R u104 Z2064 104),Z5866,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2873 u127 127),Z7727,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z615,Z4901,Z615,Z615⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5416 u63 63) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2245,Z6264,Z2245,Z2245⟩,(R Z3118 u116 116)⟩,⟨⟨Z791,Z5045,Z791,Z791⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5562,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2440,Z6592,Z2440,Z2440⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z5078,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),(R (R Z5716 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),(R Z6704 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z296 u69 69),Z3833,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z988 28),Z5205,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1909,(R (R Z5813 u63 63) u127 127),Z1909,Z1909⟩,⟨(R Z2691 u36 36),Z7453,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z485,Z4809,Z485,Z485⟩,⟨(R u7 Z1148 7),(R (R Z5339 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z5996,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2939 57)⟩,⟨⟨Z654,Z4934,Z654,Z654⟩,⟨(R u28 Z1410 28),Z5473,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2282 100),Z6356,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3671,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z902,Z5099,Z902,Z902⟩,⟨(R u100 Z1752 100),Z5748,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2581 u54 54),Z6886,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u71 Z331 71),Z3879,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1046,Z5233,Z1046,Z1046⟩,⟨Z1960,Z5835,Z1960,Z1960⟩,⟨Z2767,Z7569,Z2767,Z2767⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4866,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u32 Z1196 32),(R (R Z5381 u63 63) u127 127),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2166,Z6048,Z2166,Z2166⟩,(R u121 Z2959 121)⟩,⟨⟨(R Z703 u94 94),Z4959,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1496 u89 89) u94 94),Z5492,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2326,(R Z6444 u116 116),Z2326,Z2326⟩,Z3357⟩⟩,⟨⟨⟨Z141,Z3741,Z141,Z141⟩,⟨Z938,Z5163,Z938,Z938⟩,⟨(R u100 Z1794 100),Z5771,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2623,(R Z6944 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4753,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1076,Z5287,Z1076,Z1076⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5853,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2826,Z7656,Z2826,Z2826⟩⟩,⟨⟨(R u75 Z576 75),Z4887,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R Z1234 u96 96),(R (R Z5402 u63 63) u127 127),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2217,Z6116,Z2217,Z2217⟩,(R u57 Z3033 57)⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5016,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u32 Z1556 32),Z5537,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u126 Z2390 126),Z6517,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3800,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z970,(R (R Z5186 u63 63) u127 127),Z970,Z970⟩,⟨Z1871,(R (R Z5788 u63 63) u127 127),Z1871,Z1871⟩,⟨(R Z2662 u116 116),Z7323,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z456,Z4782,Z456,Z456⟩,⟨Z1114,(R (R Z5312 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u104 Z2070 104),(R (R Z5870 u63 63) u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2878,Z7772,Z2878,Z2878⟩⟩,⟨⟨Z625,Z4905,Z625,Z625⟩,⟨Z1352,Z5429,Z1352,Z1352⟩,⟨Z2252,Z6284,Z2252,Z2252⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z802,(R (R Z5050 u63 63) u127 127),Z802,Z802⟩,⟨(R u32 (R u28 Z1623 28) 32),(R (R Z5571 u63 63) u127 127),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R Z2452 u127 127),Z6616,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z5083,Z868,Z868⟩,⟨(R Z1734 u36 36),(R (R Z5731 u63 63) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2538 121),Z6713,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z303 7),Z3860,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z999,Z5212,Z999,Z999⟩,⟨(R Z1921 u69 69),Z5818,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2735,(R Z7459 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z489,Z4822,Z489,Z489⟩,⟨(R u71 Z1163 71),Z5367,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z6020,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2944 57)⟩,⟨⟨(R Z676 u46 46),Z4938,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1414 28),Z5478,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u100 Z2286 100),Z6380,(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z906,Z5111,Z906,Z906⟩,⟨Z1756,(R (R Z5752 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2596,Z6890,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4365 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1051,(R (R Z5267 u63 63) u127 127),Z1051,Z1051⟩,⟨(R u104 Z1965 104),Z5839,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z2800 126),(R Z7586 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z4871,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1209,Z5387,Z1209,Z1209⟩,⟨Z2180,Z6067,Z2180,Z2180⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z713 7),Z4964,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1507 62),Z5496,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2339,Z6460,Z2339,Z2339⟩,Z3382⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3760,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z945,Z5168,Z945,Z945⟩,⟨(R Z1817 u67 67),Z5775,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2632,Z7006,Z2632,Z2632⟩⟩,⟨⟨Z387,Z4762,Z387,Z387⟩,⟨Z1081,(R (R Z5297 u63 63) u127 127),Z1081,Z1081⟩,⟨(R u71 Z2019 71),Z5858,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2852,(R Z7683 u116 116),Z2852,Z2852⟩⟩,⟨⟨Z583,Z4892,Z583,Z583⟩,⟨Z1288,Z5406,Z1288,Z1288⟩,⟨(R u75 Z2225 75),Z6160,(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u32 Z770 32),Z5027,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5545,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2396,(R Z6527 u116 116),Z2396,Z2396⟩,Z3495⟩⟩,⟨⟨⟨Z267,Z3806,Z267,Z267⟩,⟨(R u28 Z975 28),(R (R Z5191 u63 63) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1879,Z5796,Z1879,Z1879⟩,⟨Z2667,Z7366,Z2667,Z2667⟩⟩,⟨⟨Z470,Z4790,Z470,Z470⟩,⟨(R Z1126 u94 94),Z5319,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5890,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z7783,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z632,Z4918,Z632,Z632⟩,⟨(R u75 Z1386 75),Z5457,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2261,Z6300,Z2261,Z2261⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z808 u96 96),(R (R Z5055 u63 63) u127 127),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u1 Z1666 1),Z5577,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6632,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z885,(R (R Z5087 u63 63) u127 127),Z885,Z885⟩,⟨(R u100 Z1740 100),Z5738,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2547 121),Z6814,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3866,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5221 u63 63) u127 127),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1931,Z5826,Z1931,Z1931⟩,⟨(R Z2743 u54 54),(R Z7488 u116 116),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u75 Z522 75),Z4853,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u71 Z1171 71),(R (R Z5372 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2138,Z6030,Z2138,Z2138⟩,(R u57 Z2948 57)⟩,⟨⟨Z680,Z4946,Z680,Z680⟩,⟨Z1459,Z5482,Z1459,Z1459⟩,⟨Z2295,Z6404,Z2295,Z2295⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z910,Z5148,Z910,Z910⟩,⟨Z1765,Z5758,Z1765,Z1765⟩,⟨Z2611,Z6895,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z340 7),Z4733,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1060,Z5272,Z1060,Z1060⟩,⟨(R u7 Z1990 7),Z5843,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2809 126),Z7601,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u28 Z560 28),Z4876,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1221,Z5393,Z1221,Z1221⟩,⟨Z2187,Z6080,Z2187,Z2187⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z725 7),Z4972,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5501,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2346,Z6480,Z2346,Z2346⟩,Z3388⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3776,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z952,Z5176,Z952,Z952⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5780,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2652,Z7064,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z418 65),Z4768,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1098 u54 54),(R (R Z5302 u63 63) u127 127),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R (R Z5862 u63 63) u127 127),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z2858,Z7701,Z2858,Z2858⟩⟩,⟨⟨Z599,Z4896,Z599,Z599⟩,⟨(R u28 Z1302 28),(R (R Z5411 u63 63) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u75 Z2235 75),Z6244,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u32 Z777 32),Z5040,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1605 u127 127),Z5557,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2427 u63 63),Z6572,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3503⟩⟩,⟨⟨⟨Z271,Z3822,Z271,Z271⟩,⟨(R u28 Z979 28),Z5197,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1895,Z5802,Z1895,Z1895⟩,⟨Z2673,Z7419,Z2673,Z2673⟩⟩,⟨⟨Z477,Z4796,Z477,Z477⟩,⟨(R u7 Z1132 7),Z5323,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z5930,Z2083,Z2083⟩,⟨(R u104 Z2912 104),(R Z7796 u116 116),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z644,Z4922,Z644,Z644⟩,⟨(R u28 Z1398 28),(R (R Z5463 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2272,Z6320,Z2272,Z2272⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u1 Z814 1),Z5059,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5581,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2485 104),Z6652,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3609,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z5071,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R (R Z5586 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u104 Z2500 104),(R Z6695 u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨Z293,Z3828,Z293,Z293⟩,⟨(R u28 Z984 28),Z5202,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1903,Z5809,Z1903,Z1903⟩,⟨Z2684,Z7440,Z2684,Z2684⟩⟩,⟨⟨Z482,Z4803,Z482,Z482⟩,⟨(R u7 Z1143 7),Z5336,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),Z5980,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z2926 u116 116)⟩,⟨⟨(R Z651 u69 69),Z4931,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5470,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u100 Z2277 100),(R Z6344 u116 116),(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,Z5096,Z897,Z897⟩,⟨(R u100 Z1749 100),Z5744,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2560,Z6852,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z321 71),Z3876,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1023,Z5230,Z1023,Z1023⟩,⟨(R u104 Z1951 104),Z5832,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2761,Z7553,Z2761,Z2761⟩⟩,⟨⟨(R u75 Z531 75),Z4862,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨Z1182,Z5378,Z1182,Z1182⟩,⟨(R Z2161 u46 46),Z6043,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z699 u94 94),(R (R Z4951 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1472,Z5489,Z1472,Z1472⟩,⟨(R Z2316 u46 46),Z6428,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,Z5157,Z915,Z915⟩,⟨Z1791,(R (R Z5767 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2619,Z6928,Z2619,Z2619⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4749,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1073 u69 69),(R (R Z5284 u63 63) u127 127),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1997 7),Z5850,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2818 126),(R Z7641 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u28 Z566 28),Z4884,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1231,Z5399,Z1231,Z1231⟩,⟨Z2206,Z6108,Z2206,Z2206⟩,(R u57 Z3021 57)⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5010,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1553,(R (R Z5507 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u126 Z2384 126),Z6500,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3451⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3787,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z967 u67 67),(R (R Z5182 u63 63) u127 127),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u100 Z1859 100),(R (R Z5785 u63 63) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2659,Z7299,Z2659,Z2659⟩⟩,⟨⟨Z440,Z4777,Z440,Z440⟩,⟨Z1105,(R (R Z5309 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u104 (R u100 Z2067 100) 104),(R (R Z5867 u63 63) u127 127),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R Z2875 u127 127),(R Z7728 u116 116),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z620,(R (R Z4902 u63 63) u127 127),Z620,Z620⟩,⟨Z1341,(R (R Z5417 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2246,Z6268,Z2246,Z2246⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z795,(R (R Z5046 u63 63) u127 127),Z795,Z795⟩,⟨(R u32 Z1614 32),Z5564,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2448 u127 127),(R Z6596 u116 116),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z5079,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,Z5723,Z1706,Z1706⟩,⟨(R u57 Z2512 57),Z6705,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z297 u69 69),Z3837,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z989,Z5206,Z989,Z989⟩,⟨Z1914,Z5814,Z1914,Z1914⟩,⟨Z2719,Z7454,Z2719,Z2719⟩⟩,⟨⟨Z486,Z4810,Z486,Z486⟩,⟨(R u7 Z1149 7),Z5363,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),Z6004,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2940 57)⟩,⟨⟨Z657,Z4935,Z657,Z657⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5474,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u100 Z2283 100),Z6360,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z903,Z5100,Z903,Z903⟩,⟨(R u100 Z1753 100),(R (R Z5749 u63 63) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2582 u54 54),Z6887,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u71 Z332 71),Z3881,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1047,(R (R Z5234 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u104 Z1961 104),(R (R Z5836 u63 63) u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2769,(R Z7576 u116 116),Z2769,Z2769⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R (R Z4867 u63 63) u127 127),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R u32 Z1197 32),Z5383,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2171,Z6052,Z2171,Z2171⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z704 u94 94),Z4960,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1497 u94 94),(R (R Z5493 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2328,Z6448,Z2328,Z2328⟩,Z3359⟩⟩,⟨⟨⟨Z162,Z3754,Z162,Z162⟩,⟨Z940,(R (R Z5164 u63 63) u127 127),Z940,Z940⟩,⟨(R u100 Z1797 100),Z5772,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2626,Z6991,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z368 71),Z4758,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1077,Z5290,Z1077,Z1077⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5854,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2848,Z7657,Z2848,Z2848⟩⟩,⟨⟨(R u75 Z577 75),(R (R Z4888 u63 63) u127 127),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u57 Z1239 57),Z5403,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u75 Z2219 75),Z6124,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5017,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R Z1579 u63 63),Z5538,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2391 126),Z6519,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3801,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z972 28),Z5188,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1873,Z5791,Z1873,Z1873⟩,⟨(R Z2663 u116 116),(R Z7330 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z459,(R (R Z4783 u63 63) u127 127),Z459,Z459⟩,⟨Z1115,Z5316,Z1115,Z1115⟩,⟨(R u104 Z2071 104),(R (R Z5871 u63 63) u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2885,Z7776,Z2885,Z2885⟩⟩,⟨⟨Z628,Z4906,Z628,Z628⟩,⟨Z1359,(R (R Z5430 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2254,(R Z6288 u116 116),Z2254,Z2254⟩,Z3124⟩,⟨⟨(R Z805 u96 96),Z5052,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5573,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2453 u127 127),Z6620,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z877,Z5084,Z877,Z877⟩,⟨(R Z1735 u36 36),Z5735,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2541 121),Z6739,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3861,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1002,Z5216,Z1002,Z1002⟩,⟨(R Z1922 u69 69),Z5819,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2738,(R Z7484 u116 116),Z2738,Z2738⟩⟩,⟨⟨Z490,Z4824,Z490,Z490⟩,⟨(R u71 Z1165 71),Z5368,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),(R Z6024 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z677 u46 46),Z4941,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1447,Z5479,Z1447,Z1447⟩,⟨Z2287,Z6388,Z2287,Z2287⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,(R (R Z5114 u63 63) u127 127),Z907,Z907⟩,⟨Z1757,Z5754,Z1757,Z1757⟩,⟨(R Z2607 u116 116),Z6892,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4633,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1054,Z5268,Z1054,Z1054⟩,⟨(R u104 Z1966 104),Z5840,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z2803 126),Z7587,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z546,Z4873,Z546,Z546⟩,⟨Z1212,Z5388,Z1212,Z1212⟩,⟨Z2183,Z6068,Z2183,Z2183⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z714 7),(R (R Z4965 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1509 62),Z5497,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2342,Z6464,Z2342,Z2342⟩,Z3384⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3762,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z947,(R (R Z5171 u63 63) u127 127),Z947,Z947⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5777,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2633,(R Z7007 u116 116),Z2633,Z2633⟩⟩,⟨⟨(R u1 Z392 1),Z4765,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1082,Z5298,Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R (R Z5859 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2854,Z7686,Z2854,Z2854⟩⟩,⟨⟨Z585,(R (R Z4893 u63 63) u127 127),Z585,Z585⟩,⟨(R u28 Z1290 28),(R (R Z5407 u63 63) u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2232,Z6168,Z2232,Z2232⟩,(R u121 Z3058 121)⟩,⟨⟨Z771,Z5031,Z771,Z771⟩,⟨(R (R Z1602 u96 96) u127 127),Z5546,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2401,(R Z6528 u116 116),Z2401,Z2401⟩,Z3498⟩⟩,⟨⟨⟨Z268,Z3809,Z268,Z268⟩,⟨Z976,(R (R Z5192 u63 63) u127 127),Z976,Z976⟩,⟨Z1885,Z5799,Z1885,Z1885⟩,⟨Z2668,Z7367,Z2668,Z2668⟩⟩,⟨⟨Z472,Z4791,Z472,Z472⟩,⟨(R Z1127 u94 94),Z5320,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5902,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z7791,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z635,Z4919,Z635,Z635⟩,⟨(R u75 Z1387 75),Z5458,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2269,Z6304,Z2269,Z2269⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R Z809 u96 96),(R (R Z5056 u63 63) u127 127),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u1 Z1672 1),Z5578,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6640,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3647,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z891,Z5088,Z891,Z891⟩,⟨(R u100 Z1741 100),Z5740,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2548 121),(R Z6816 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3868,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1019 u116 116),Z5224,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5827 u63 63) u127 127),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R Z2744 u54 54),Z7508,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u75 Z523 75),Z4857,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u71 Z1172 71),Z5373,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,Z6031,Z2145,Z2145⟩,(R u121 Z2949 121)⟩,⟨⟨Z683,Z4947,Z683,Z683⟩,⟨Z1461,Z5485,Z1461,Z1461⟩,⟨Z2306,Z6408,Z2306,Z2306⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z911,Z5150,Z911,Z911⟩,⟨(R Z1787 u36 36),Z5759,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2612 u116 116),Z6897,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4734,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1064,Z5275,Z1064,Z1064⟩,⟨(R u7 Z1992 7),Z5845,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2812 126),(R Z7603 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z561,Z4880,Z561,Z561⟩,⟨Z1224,Z5395,Z1224,Z1224⟩,⟨Z2188,Z6092,Z2188,Z2188⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z733 71),Z4975,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R Z5502 u63 63) u127 127),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2347,Z6484,Z2347,Z2347⟩,Z3390⟩⟩,⟨⟨⟨Z184,Z3778,Z184,Z184⟩,⟨Z958,(R (R Z5177 u63 63) u127 127),Z958,Z958⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5781,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2655,Z7073,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z422 65),Z4769,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1100 u54 54),Z5304,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u104 Z2058 104),Z5863,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2863,Z7702,Z2863,Z2863⟩⟩,⟨⟨Z603,(R (R Z4897 u63 63) u127 127),Z603,Z603⟩,⟨Z1313,Z5413,Z1313,Z1313⟩,⟨Z2236,Z6248,Z2236,Z2236⟩,Z3071⟩,⟨⟨Z780,(R (R Z5041 u63 63) u127 127),Z780,Z780⟩,⟨(R u32 Z1608 32),(R (R Z5558 u63 63) u127 127),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2428,Z6576,Z2428,Z2428⟩,Z3505⟩⟩,⟨⟨⟨Z288,Z3823,Z288,Z288⟩,⟨Z980,Z5198,Z980,Z980⟩,⟨Z1897,Z5803,Z1897,Z1897⟩,⟨Z2675,Z7423,Z2675,Z2675⟩⟩,⟨⟨Z478,Z4797,Z478,Z478⟩,⟨(R u7 Z1135 7),Z5324,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z5942,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2913,(R Z7817 u116 116),Z2913,Z2913⟩⟩,⟨⟨(R Z646 u69 69),Z4923,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5464,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u100 Z2273 100),Z6324,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u1 Z817 1),Z5067,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5582,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2486,Z6664,Z2486,Z2486⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3610,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z5072 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),Z5714,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2503,(R Z6696 u116 116),Z2503,Z2503⟩⟩,⟨⟨(R Z294 u69 69),Z3829,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z985 28),Z5203,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1905,(R (R Z5810 u63 63) u127 127),Z1905,Z1905⟩,⟨(R Z2689 u36 36),Z7441,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z483,Z4804,Z483,Z483⟩,⟨(R u7 Z1145 7),Z5337,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z5984,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2933 57)⟩,⟨⟨Z652,Z4932,Z652,Z652⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5471,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u100 Z2279 100),Z6348,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,Z5097,Z899,Z899⟩,⟨(R u100 Z1750 100),Z5745,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2564,(R Z6879 u116 116),Z2564,Z2564⟩⟩,⟨⟨(R u71 Z322 71),Z3877,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1032,Z5231,Z1032,Z1032⟩,⟨(R u104 Z1954 104),Z5833,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2764,(R Z7562 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u75 Z535 75),Z4863,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u32 Z1193 32),Z5379,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2162 u46 46),Z6044,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z701 u94 94),Z4955,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1487,Z5490,Z1487,Z1487⟩,⟨(R Z2318 u46 46),Z6436,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3738,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z916,Z5158,Z916,Z916⟩,⟨(R u100 Z1792 100),Z5768,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2620,Z6932,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4750 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1074 u69 69),Z5285,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5851 u63 63) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2821,Z7652,Z2821,Z2821⟩⟩,⟨⟨(R u75 Z573 75),Z4885,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R Z1232 u96 96),Z5400,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2212 u11 11),Z6111,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z745 71),(R (R Z5011 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u32 Z1554 32),(R (R Z5508 u63 63) u127 127),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u126 Z2386 126),Z6508,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3793,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z968 u67 67),Z5184,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5786,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R Z2660 u116 116),Z7300,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z452,Z4778,Z452,Z452⟩,⟨Z1108,Z5310,Z1108,Z1108⟩,⟨(R u104 (R u100 Z2068 100) 104),(R (R Z5868 u63 63) u127 127),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R Z2876 u127 127),Z7731,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z621,(R (R Z4903 u63 63) u127 127),Z621,Z621⟩,⟨(R u28 Z1342 28),Z5427,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2248,Z6272,Z2248,Z2248⟩,(R Z3120 u92 92)⟩,⟨⟨Z797,Z5047,Z797,Z797⟩,⟨(R u32 (R u28 Z1617 28) 32),(R (R Z5565 u63 63) u127 127),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R Z2450 u127 127),Z6600,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3619,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z859 u89 89),Z5081,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1712,(R (R Z5724 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z6708,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z298 u69 69),Z3854,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z990 28),(R (R Z5207 u63 63) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1919 u69 69),(R (R Z5815 u63 63) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2731,Z7457,Z2731,Z2731⟩⟩,⟨⟨Z487,Z4811,Z487,Z487⟩,⟨(R u71 Z1158 71),Z5364,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),Z6008,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2942 57)⟩,⟨⟨Z663,(R (R Z4936 u63 63) u127 127),Z663,Z663⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5475,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2284,Z6368,Z2284,Z2284⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z904,(R (R Z5101 u63 63) u127 127),Z904,Z904⟩,⟨(R u100 Z1754 100),Z5750,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2585 u54 54),Z6888,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4171,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1049,Z5261,Z1049,Z1049⟩,⟨(R u104 Z1962 104),(R (R Z5837 u63 63) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2770,Z7579,Z2770,Z2770⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z4869,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u32 Z1200 32),Z5385,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2175,Z6056,Z2175,Z2175⟩,(R u121 (R Z2964 u89 89) 121)⟩,⟨⟨Z705,Z4962,Z705,Z705⟩,⟨(R (R Z1498 u89 89) u94 94),Z5494,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2330,Z6452,Z2330,Z2330⟩,Z3372⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3756,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z942,Z5165,Z942,Z942⟩,⟨(R u100 Z1799 100),(R (R Z5773 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2629,Z7002,Z2629,Z2629⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4759,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1078,(R (R Z5291 u63 63) u127 127),Z1078,Z1078⟩,⟨(R u71 Z2016 71),Z5855,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2850 u63 63),(R Z7658 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u75 Z579 75),Z4889,(R u75 Z579 75),(R u75 Z579 75)⟩,⟨(R u57 Z1242 57),Z5404,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u75 Z2222 75),Z6136,(R u75 Z2222 75),(R u75 Z2222 75)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z751 71),Z5019,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1590,Z5540,Z1590,Z1590⟩,⟨(R u126 Z2393 126),Z6521,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3469⟩⟩,⟨⟨⟨Z247,Z3803,Z247,Z247⟩,⟨Z973,(R (R Z5189 u63 63) u127 127),Z973,Z973⟩,⟨Z1874,Z5794,Z1874,Z1874⟩,⟨(R Z2664 u116 116),(R Z7341 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z467,Z4788,Z467,Z467⟩,⟨(R Z1123 u94 94),Z5317,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2072 104),(R (R Z5872 u63 63) u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7778,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z629,Z4915,Z629,Z629⟩,⟨(R u75 Z1384 75),Z5454,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2255,Z6292,Z2255,Z2255⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z806,(R (R Z5053 u63 63) u127 127),Z806,Z806⟩,⟨Z1659,Z5575,Z1659,Z1659⟩,⟨Z2454,(R Z6624 u116 116),Z2454,Z2454⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,Z5085,Z879,Z879⟩,⟨(R Z1736 u36 36),Z5736,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2542 121),Z6784,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3862,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1008,Z5219,Z1008,Z1008⟩,⟨(R Z1923 u69 69),Z5821,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2740 u54 54),(R Z7486 u116 116),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z491,(R (R Z4825 u63 63) u127 127),Z491,Z491⟩,⟨(R u71 Z1167 71),Z5369,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2131,Z6028,Z2131,Z2131⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z678 u46 46),Z4942,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1450,(R (R Z5480 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u100 Z2288 100),Z6392,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,Z5146,Z908,Z908⟩,⟨Z1758,Z5755,Z1758,Z1758⟩,⟨(R Z2608 u116 116),Z6893,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4707 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1056,Z5270,Z1056,Z1056⟩,⟨Z1975,Z5841,Z1975,Z1975⟩,⟨(R u126 Z2806 126),Z7597,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z557,Z4874,Z557,Z557⟩,⟨Z1215,(R (R Z5389 u63 63) u127 127),Z1215,Z1215⟩,⟨Z2185,Z6072,Z2185,Z2185⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z719 7),Z4968,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1510 62),(R (R Z5498 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2344,Z6468,Z2344,Z2344⟩,Z3385⟩⟩,⟨⟨⟨Z181,Z3763,Z181,Z181⟩,⟨Z948,Z5172,Z948,Z948⟩,⟨(R u100 Z1846 100),(R (R Z5778 u63 63) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2635,(R Z7032 u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z405 1),Z4766,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1087,Z5300,Z1087,Z1087⟩,⟨(R u71 Z2022 71),Z5860,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2855,(R Z7687 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z590,Z4894,Z590,Z590⟩,⟨(R u28 Z1291 28),Z5409,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u75 Z2233 75),Z6236,(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R u121 Z3059 121)⟩,⟨⟨Z773,(R (R Z5035 u63 63) u127 127),Z773,Z773⟩,⟨(R (R Z1603 u96 96) u127 127),Z5549,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2402,Z6529,Z2402,Z2402⟩,Z3500⟩⟩,⟨⟨⟨Z269,Z3818,Z269,Z269⟩,⟨Z977,Z5193,Z977,Z977⟩,⟨Z1888,Z5800,Z1888,Z1888⟩,⟨Z2670,Z7412,Z2670,Z2670⟩⟩,⟨⟨Z473,Z4792,Z473,Z473⟩,⟨(R Z1128 u94 94),Z5321,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2076 104),Z5906,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2907 104),(R Z7792 u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z637,(R (R Z4920 u63 63) u127 127),Z637,Z637⟩,⟨(R (R Z1389 u89 89) u92 92),Z5459,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u100 Z2270 100),Z6308,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R Z810 u96 96),Z5057,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u1 Z1674 1),Z5579,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6644,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3649,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z892,Z5092,Z892,Z892⟩,⟨Z1743,Z5741,Z1743,Z1743⟩,⟨(R u121 Z2550 121),Z6835,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3873,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5225,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5828,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2749,Z7518,Z2749,Z2749⟩⟩,⟨⟨(R u75 Z525 75),(R (R Z4858 u63 63) u127 127),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R u71 Z1174 71),Z5375,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2157 u46 46),Z6032,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z2950 121)⟩,⟨⟨Z689,Z4948,Z689,Z689⟩,⟨Z1464,Z5486,Z1464,Z1464⟩,⟨Z2308,Z6416,Z2308,Z2308⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z912,Z5151,Z912,Z912⟩,⟨(R Z1788 u36 36),(R (R Z5760 u63 63) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2613,Z6898,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z361 71),Z4745,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1067,(R (R Z5276 u63 63) u127 127),Z1067,Z1067⟩,⟨(R u7 Z1993 7),(R (R Z5846 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2813 126),(R Z7610 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u28 Z563 28),Z4881,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1227,(R (R Z5396 u63 63) u127 127),Z1227,Z1227⟩,⟨Z2189,(R Z6095 u116 116),Z2189,Z2189⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z4976,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u62 Z1518 62),Z5503,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2377 126),(R Z6488 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3443⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3780,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z961,Z5178,Z961,Z961⟩,⟨(R u100 Z1853 100),(R (R Z5782 u63 63) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2656,Z7078,Z2656,Z2656⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4770,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R Z1101 u54 54),Z5305,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5864,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2864,(R Z7703 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z606,Z4899,Z606,Z606⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R Z5414 u63 63) u127 127),(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨Z2242,Z6252,Z2242,Z2242⟩,(R u28 Z3091 28)⟩,⟨⟨Z785,Z5042,Z785,Z785⟩,⟨(R u32 Z1609 32),Z5560,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2429,Z6580,Z2429,Z2429⟩,Z3506⟩⟩,⟨⟨⟨Z289,Z3824,Z289,Z289⟩,⟨(R u28 Z981 28),Z5199,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1898,Z5805,Z1898,Z1898⟩,⟨Z2677,Z7425,Z2677,Z2677⟩⟩,⟨⟨Z479,(R (R Z4798 u63 63) u127 127),Z479,Z479⟩,⟨(R u7 Z1137 7),Z5325,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z5956,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u104 Z2914 104),(R Z7849 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R Z647 u69 69),Z4926,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5466,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2274,Z6328,Z2274,Z2274⟩,(R u126 Z3197 126)⟩,⟨⟨(R u1 Z823 1),Z5068,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),(R (R Z5583 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2489 104),(R Z6668 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39342 ok39342)
