import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s32493 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080962874132037643) (lf 90117) (lf 90117)) (node (lf 3154468903) (lf 954857686116761644) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1130493675550572552) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 909801898499457032) (lf 2056439) (lf 2056439))) (node (node (lf 1695889) (lf 112160655638556) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 837769594705231926) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 138000118136864) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 7010510426915794632724) (lf 3227907) (lf 3227907))) (node (node (lf 119859250970780) (lf 125357211287616) (lf 119859250970780) (lf 119859250970780)) (node (lf 1581121) (lf 981890278997311552) (lf 1581121) (lf 1581121)) (node (lf 12913148743045081579550) (lf 1103489673193881656) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3440955) (lf 8781397866791225835556) (lf 3440955) (lf 3440955))) (node (node (lf 100066766635142) (lf 8412490002516081475612) (lf 100066766635142) (lf 100066766635142)) (node (lf 7896134315035445444742) (lf 112158642618444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243913) (lf 6493929528659879837704) (lf 62129454243913) (lf 62129454243913)) (node (lf 3441003) (lf 1071953475720249392) (lf 3441003) (lf 3441003)))) (node (node (node (lf 106663500726406) (lf 105562176995392) (lf 106663500726406) (lf 106663500726406)) (node (lf 132503030833297) (lf 1116987273641803820) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174932169) (lf 134699302060040) (lf 16174932169) (lf 16174932169)) (node (lf 8523817079) (lf 7969660049559096819724) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187977) (lf 117659287601196) (lf 1187977) (lf 1187977)) (node (lf 9076653868811560468630) (lf 8043735279319965663286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 1103486373316771876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244303) (lf 8191246162823429537812) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 116561923440716) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 8043699260418551283784) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 1103492972534120516) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 891802893152731172) (lf 3342663) (lf 3342663))) (node (node (lf 7046832165) (lf 864776898818342940) (lf 7046832165) (lf 7046832165)) (node (lf 12101532535098123534404) (lf 9150621005030519259220) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 58830516477995) (lf 6789140484234552836104) (lf 58830516477995) (lf 58830516477995)) (node (lf 3449251) (lf 8781623057767711047736) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1630343) (lf 963886877550231636) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 9150485879449511854132) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 1130512367516958732) (lf 6107619411) (lf 6107619411)) (node (lf 1117028512710705334) (lf 7969759128750899150860) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10182981059645553156100) (lf 12080463924) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 105565532897460) (lf 7896071256936496496698) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311441764553) (lf 1130500274633703462) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178785) (lf 7010591492808599076886) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 14228111444) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 1026930673317609544) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307497681093) (lf 1130534361910591562) (lf 130307497681093) (lf 130307497681093)) (node (lf 3490133) (lf 828753597881057318) (lf 3490133) (lf 3490133))) (node (node (lf 11544125602) (lf 1026906485403975708) (lf 11544125602) (lf 11544125602)) (node (lf 99739700883462732043010058) (lf 1080981565830152278) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856897103) (lf 8781397851398063046664) (lf 62129856897103) (lf 62129856897103)) (node (lf 13422878792) (lf 1071964470836527172) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 81000833945388945089052676) (lf 1117018060974129252) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1098979476296319124) (lf 981883681927544884) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12544182333624451366932) (lf 1130493676490096662) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007261) (lf 6051207677487115059220) (lf 2007261) (lf 2007261))) (node (node (lf 118209782145171) (lf 12214845494) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823350956091) (lf 9150485886046581620800) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070931) (lf 1130507971483648042) (lf 14967070931) (lf 14967070931)) (node (lf 3506477) (lf 891803990382395424) (lf 3506477) (lf 3506477))) (node (node (lf 125906229436579) (lf 136354743648356) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276964864197) (lf 9150539935839179931724) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 108203214755541699262988326) (lf 7305541231908302716936) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342687) (lf 1071947978162110502) (lf 3342687) (lf 3342687))) (node (node (lf 130304007577771) (lf 8486367059599694495788) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980237) (lf 1117018060370149476) (lf 13758980237) (lf 13758980237)) (node (lf 132507192107185) (lf 7969822176946659196936) (lf 132507192107185) (lf 132507192107185)) (lf 1032203)))) (node (node (node (node (lf 155659) (lf 864791193073483830) (lf 155659) (lf 155659)) (node (lf 7449468967) (lf 8043744281021662281772) (lf 7449468967) (lf 7449468967)) (node (lf 1695943) (lf 1130500272620437512) (lf 1695943) (lf 1695943)) (node (lf 2056419) (lf 1071931485487693832) (lf 2056419) (lf 2056419))) (node (node (lf 113260302041222) (lf 125354795368476) (lf 113260302041222) (lf 113260302041222)) (node (lf 101717107859607) (lf 8486367065097252634678) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 138002265882656) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 7305703368091958116372) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 136352327729216) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362543137) (lf 1026926275271098432) (lf 4362543137) (lf 4362543137)) (node (lf 14967070879) (lf 134702523285560) (lf 14967070879) (lf 14967070879)) (node (lf 3277119) (lf 6789194542823244169252) (lf 3277119) (lf 3277119))) (node (node (lf 3288653861) (lf 774704906270769180) (lf 3288653861) (lf 3288653861)) (node (lf 8486466157489704943750) (lf 8043744303011894837332) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 7453160220494521352200) (lf 66528037642341) (lf 66528037642341)) (node (lf 3285391) (lf 855785091249979448) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 1026930675263766600) (lf 1409392645) (lf 1409392645)) (node (lf 131953275011216) (lf 1116987274044571692) (lf 131953275011216) (lf 131953275011216)) (node (lf 1974477) (lf 1130484879725854732) (lf 1974477) (lf 1974477)) (node (lf 8523800679) (lf 6124994649384040972300) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422724115) (lf 11543593004) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 8855401025763917086774) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061472918) (lf 1103490771363348516) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178773) (lf 8191327227616722354196) (lf 3178773) (lf 3178773))) (node (node (lf 12819095703) (lf 126457528238156) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 918844283602698312) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 1103512763743715396) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 765703203097755686) (lf 3195211) (lf 3195211))) (node (node (lf 3825606665) (lf 9150485866255372320796) (lf 3825606665) (lf 3825606665)) (node (lf 110514274869385) (lf 9150666041026793046100) (lf 110514274869385) (lf 110514274869385)) (node (lf 1630361895557480490) (lf 7969732104954111623176) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3187075) (lf 7969885257028256448574) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9664798854) (lf 1117009263874179083) (lf 9664798854) (lf 9664798854)) (node (lf 6863008549520194945170) (lf 8412634130898297126964) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916691) (lf 1130534357749841932) (lf 14295916691) (lf 14295916691)) (node (lf 66527500640313) (lf 792710507210866700) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 117110136348821) (lf 102266795671606) (lf 117110136348821) (lf 117110136348821)) (node (lf 136352328261814) (lf 8486403096093294919738) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762043081) (lf 1103489671985922086) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211559) (lf 7969849206241004863510) (lf 3211559) (lf 3211559))) (node (node (lf 12013854883) (lf 14362165334) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 1035937872572366920) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820260036) (lf 138003608305758) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178841) (lf 7305793449980110340134) (lf 3178841) (lf 3178841))) (node (node (lf 1417261) (lf 1116978477951549468) (lf 1417261) (lf 1417261)) (node (lf 113263389532354) (lf 9150612001129799385178) (lf 113263389532354) (lf 113263389532354)) (node (lf 110620845065368920025317422) (lf 7453250292487068925960) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 14227767307) (lf 972886378143219782) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 94568470151309) (lf 136347495776267) (lf 94568470151309) (lf 94568470151309)) (node (lf 1499191) (lf 1026919679543509044) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 1130507970141470742) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523604031) (lf 8191029990041315360788) (lf 8523604031) (lf 8523604031))) (node (node (lf 963870385950048390) (lf 117660227125306) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 69823216705591) (lf 8412634137495366893632) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810651) (lf 134701583761450) (lf 1810651) (lf 1810651)) (node (lf 3375413) (lf 101162049536032) (lf 3375413) (lf 3375413))) (node (node (lf 125356406513826) (lf 136354877866086) (lf 125356406513826) (lf 125356406513826)) (node (lf 56630151028807) (lf 963882478899740748) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 6124985639985762959368) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 828755796904312874) (lf 3424613) (lf 3424613))) (node (node (lf 130304007577765) (lf 8412616112101741101100) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832738501) (lf 1117019159881777254) (lf 14832738501) (lf 14832738501)) (node (lf 974947) (lf 7305766411889671651336) (lf 974947) (lf 974947)) (lf 918828887084204043)))) (node (node (node (node (lf 548883) (lf 1116992771199516683) (lf 548883) (lf 548883)) (node (lf 4362477613) (lf 963864886713696300) (lf 4362477613) (lf 4362477613)) (node (lf 14966972619) (lf 1103489669972656136) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 6124985642184786214924) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 136349911810076) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841239) (lf 8412616117599299239990) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110881943) (lf 138004682096672) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260681) (lf 7305739396888977145876) (lf 3260681) (lf 3260681))) (node (node (lf 121506572181645) (lf 117661166649416) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953567408) (lf 8855473088855513284672) (lf 12953567408) (lf 12953567408)) (node (lf 1004422578034032798) (lf 1130514569895690302) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195205) (lf 7969786163542802956324) (lf 3195205) (lf 3195205))) (node (node (lf 3825606695) (lf 8486313007608072929308) (lf 3825606695) (lf 3825606695)) (node (lf 40136939708425) (lf 9150566961834990714964) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032805) (lf 747672307484590088) (lf 8121032805) (lf 8121032805)) (node (lf 3359091) (lf 8781532985775163473976) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1105927) (lf 954875280248963148) (lf 1105927) (lf 1105927)) (node (lf 3691421747) (lf 819754096684089396) (lf 3691421747) (lf 3691421747)) (node (lf 16174882961) (lf 1103472078054785036) (lf 16174882961) (lf 16174882961)) (node (lf 7986798647) (lf 7453223273088327909388) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 100067638165556) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 981884782781349942) (lf 4362543157) (lf 4362543157)) (node (lf 66526426882133) (lf 1103503965503078436) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162391) (lf 6125057705276382412822) (lf 3162391) (lf 3162391))) (node (node (lf 1297054836638056464) (lf 13691240524) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15235375299) (lf 954873079279550536) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 134703462809670) (lf 1876069) (lf 1876069)) (node (lf 3440973) (lf 7969786164642314584102) (lf 3440973) (lf 3440973))) (node (node (lf 10920940896786848202788) (lf 9150503880653881835548) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 13490495625) (lf 8855419057754612645974) (lf 13490495625) (lf 13490495625)) (node (lf 15906676941) (lf 6494001586253917896712) (lf 15906676941) (lf 15906676941)) (node (lf 3539327) (lf 8781623061066245931070) (lf 3539327) (lf 3539327)))) (node (node (node (lf 109960827576454) (lf 1080981567373705302) (lf 109960827576454) (lf 109960827576454)) (node (lf 11363446580124630417428) (lf 8043735278220454035508) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698569923) (lf 1130507970007253012) (lf 14698569923) (lf 14698569923)) (node (lf 136905708437688) (lf 8191237151226128269324) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 954862087519248530) (lf 116560447045686) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 172627486793778) (lf 963872583295090746) (lf 172627486793778) (lf 172627486793778)) (node (lf 16711885001) (lf 1103492970520854566) (lf 16711885001) (lf 16711885001)) (node (lf 3457321) (lf 8191246163922941165590) (lf 3457321) (lf 3457321))) (node (node (lf 8338730055520019054755) (lf 125358956118106) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 1080973869248757832) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099008066820014244) (lf 5460866824533992112136) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359067) (lf 7969885243834116915238) (lf 3359067) (lf 3359067))) (node (node (lf 26941055082509) (lf 810742499382820908) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1117012562812010586) (lf 1679437) (lf 1679437)) (node (lf 131957436235982) (lf 7305703361494888349704) (lf 131957436235982) (lf 131957436235982)) (node (lf 15301927012) (lf 972888577166475338) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 112161730035853) (lf 131949851967499) (lf 112161730035853) (lf 112161730035853)) (node (lf 30239992635415) (lf 98964503085108) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510599237781) (lf 1130514567211335702) (lf 121510599237781) (lf 121510599237781)) (node (lf 1040497) (lf 7010501419716539875348) (lf 1040497) (lf 1040497))) (node (node (lf 14698143901) (lf 131953878499386) (lf 14698143901) (lf 14698143901)) (node (lf 106115691405471) (lf 8043735284817523802176) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810645) (lf 1130507971886301232) (lf 1810645) (lf 1810645)) (node (lf 3506485) (lf 111057654333472) (lf 3506485) (lf 3506485))) (node (node (lf 3154436131) (lf 1032298) (lf 3154436131) (lf 3154436131)) (node (lf 98531217821732469624815622) (lf 1026932872340865100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071983720075411622) (lf 7231790284410349322248) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359079) (lf 7010591507102250238000) (lf 3359079) (lf 3359079))) (node (node (lf 1062946280693907620) (lf 8412634126500250615852) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15906480269) (lf 1117024657439916144) (lf 15906480269) (lf 15906480269)) (node (lf 811059) (lf 8191237149027105013768) (lf 811059) (lf 811059)) (lf 1116987274648551468)))) (node (node (node (node (lf 1597575) (lf 963875882433953856) (lf 1597575) (lf 1597575)) (node (lf 7583703057) (lf 8855464070661142249516) (lf 7583703057) (lf 7583703057)) (node (lf 16040845519) (lf 1130514566271811592) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 7010429357724455305228) (lf 2007269) (lf 2007269))) (node (node (lf 9731940489) (lf 105564659515436) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 8855355989767643299894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631447) (lf 1130496975964553252) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244301) (lf 7969876226739257507860) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 13422641224) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 105561572851776) (lf 5033730115) (lf 5033730115)) (node (lf 1810649) (lf 138001460822078) (lf 1810649) (lf 1810649)) (node (lf 3211591) (lf 828752498369429540) (lf 3211591) (lf 3211591))) (node (node (lf 7046897703) (lf 8486322014807327686684) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745221) (lf 8855464092651374805076) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161865) (lf 74773770272776) (lf 7584161865) (lf 7584161865)) (node (lf 3539315) (lf 8781541992974418231352) (lf 3539315) (lf 3539315)))) (node (node (node (lf 581639) (lf 112157300195339) (lf 581639) (lf 581639)) (node (lf 12550840499) (lf 9150449850652492824628) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 1130500272888872972) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 6789149493632830849036) (lf 16712130743) (lf 16712130743))) (node (node (lf 1728659) (lf 116560312827956) (lf 1728659) (lf 1728659)) (node (lf 106115288719541) (lf 100064014712886) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549304248486510676) (lf 1103512761596231716) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3326231) (lf 7305658333195195957270) (lf 3326231) (lf 3326231))) (node (node (lf 1335331) (lf 126458065109076) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 981894677043822664) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603338648727339044) (lf 1130522267282505802) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3375445) (lf 7305739406784581795878) (lf 3375445) (lf 3375445))) (node (node (lf 58827831877675) (lf 954848891365916700) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 8855464093750886432854) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 7305658325498614562824) (lf 1957999) (lf 1957999)) (node (lf 10469212171) (lf 909834883848290372) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 614411) (lf 1080983764853276683) (lf 614411) (lf 614411)) (node (lf 101716973740181) (lf 954862085505450036) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369429) (lf 134700107366420) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056379) (lf 8191264172823892541452) (lf 2056379) (lf 2056379))) (node (node (lf 10256777031044682629126) (lf 126456051843126) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819325099) (lf 102263037968442) (lf 12819325099) (lf 12819325099)) (node (lf 190221820584018) (lf 137999850209318) (lf 190221820584018) (lf 190221820584018)) (node (lf 3326251) (lf 747687700647411744) (lf 3326251) (lf 3326251))) (node (node (lf 6778429477) (lf 136354072559706) (lf 6778429477) (lf 6778429477)) (node (lf 954875284611965122) (lf 1117002667207360584) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 57731273252903) (lf 6124949611188743929864) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490139) (lf 8781559997477323096102) (lf 3490139) (lf 3490139))) (node (node (lf 1351104630041640972) (lf 9150404810258172526636) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495237412451287052) (lf 1117018059967381604) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974385) (lf 8781442887394336833544) (lf 1974385) (lf 1974385)) (node (lf 16107233392) (lf 1071975465952804952) (lf 16107233392) (lf 16107233392)))) (node (node (node (lf 647199) (lf 100066027552796) (lf 647199) (lf 647199)) (node (lf 93696104730989123407855638) (lf 7379535399074901999670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 1130534358420930582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 925761) (lf 8191093040436098662420) (lf 925761) (lf 925761))) (node (node (lf 14698373279) (lf 112163071557696) (lf 14698373279) (lf 14698373279)) (node (lf 105565935583414) (lf 8043744292016778559552) (lf 105565935583414) (lf 105565935583414)) (node (lf 14832803997) (lf 1130525564072607792) (lf 14832803997) (lf 14832803997)) (node (lf 3424567) (lf 7305658340891777351716) (lf 3424567) (lf 3424567))) (node (node (lf 56628003266595) (lf 6641602571436743295004) (lf 56628003266595) (lf 56628003266595)) (node (lf 127007486189767) (lf 8855473095452583051340) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243941) (lf 8191020976244990836744) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539303) (lf 882802290967740464) (lf 3539303) (lf 3539303))) (node (node (lf 3288719403) (lf 918828890439909420) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 1103464381204840456) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 8191246156226359771144) (lf 2056437) (lf 2056437)) (lf 900818890580885556))))) (node (node (node (node (node (lf 155653) (lf 1116991672695062580) (lf 155653) (lf 155653)) (node (lf 4228243499) (lf 8855392013067104190508) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1130494775062216712) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 8191327221019652587528) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 116558702215196) (lf 1302663) (lf 1302663)) (node (lf 105015777091751) (lf 7379562420672666271798) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775721031) (lf 138000520839200) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 7305658332095684329492) (lf 3252619) (lf 3252619))) (node (node (lf 119859250954386) (lf 126456722931776) (lf 119859250954386) (lf 119859250954386)) (node (lf 35738356228145) (lf 8855419045659984740416) (lf 35738356228145) (lf 35738356228145)) (node (lf 12913288357382309134366) (lf 1103490772705525816) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3473723) (lf 7453250307880231714852) (lf 3473723) (lf 3473723))) (node (node (lf 126455045701766) (lf 774704904928591900) (lf 126455045701766) (lf 126455045701766)) (node (lf 8486430125394151096454) (lf 9150666036628746534988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584161895) (lf 7010438362724686807048) (lf 7584161895) (lf 7584161895)) (node (lf 3457387) (lf 7231979461982978293816) (lf 3457387) (lf 3457387)))) (node (node (node (lf 872488965) (lf 105561572507659) (lf 872488965) (lf 872488965)) (node (lf 132504104607889) (lf 94566456573996) (lf 132504104607889) (lf 132504104607889)) (node (lf 1974479) (lf 137997836943368) (lf 1974479) (lf 1974479)) (node (lf 8121147495) (lf 8191020978444014092300) (lf 8121147495) (lf 8121147495))) (node (node (lf 1450129) (lf 119858310889516) (lf 1450129) (lf 1450129)) (node (lf 1515577) (lf 9150539923744552026166) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 1130507971080994852) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260687) (lf 891794097059708948) (lf 3260687) (lf 3260687))) (node (node (lf 1302679) (lf 117661435084876) (lf 1302679) (lf 1302679)) (node (lf 13624713411) (lf 8486421118188385828936) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 1103500669115629636) (lf 7181492323) (lf 7181492323)) (node (lf 3408201) (lf 972867686445547556) (lf 3408201) (lf 3408201))) (node (node (lf 3825508361) (lf 7527172387765978988572) (lf 3825508361) (lf 3825508361)) (node (lf 12101532535098123534344) (lf 1035944470984310868) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1630363545429098570) (lf 7231862342004387381256) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3473785) (lf 1071957873766760504) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122313) (lf 1026937272333533268) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 900818889976905780) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 1103503963892465676) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 765688909446594572) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626131) (lf 131953475846196) (lf 99516339626131) (lf 99516339626131)) (node (lf 1116998273120780468) (lf 8043645209526441345082) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136903762043093) (lf 1103483074916057126) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211553) (lf 828744801788035094) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 119861129461846) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 8855464086054305038408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497681061) (lf 134704670769240) (lf 130307497681061) (lf 130307497681061)) (node (lf 3539285) (lf 8781478932684030279718) (lf 3539285) (lf 3539285))) (node (node (lf 12483657899) (lf 1116978477548781596) (lf 12483657899) (lf 12483657899)) (node (lf 99740291179273090748661770) (lf 117656200757334) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 6494019600652427411464) (lf 69826438324327) (lf 69826438324327)) (node (lf 13422362635) (lf 909835983359918150) (lf 13422362635) (lf 13422362635)))) (node (node (node (lf 81000834017446539126980612) (lf 1117018059967332363) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002839869819446395028) (lf 9150566944242804670516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1531270608053633044) (lf 1130494776001740822) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941725) (lf 6493929535256949604372) (lf 1941725) (lf 1941725))) (node (node (lf 118209782210711) (lf 105565599039546) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356211759) (lf 900825487046672448) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070923) (lf 1130512369530224682) (lf 14967070923) (lf 14967070923)) (node (lf 3522861) (lf 91266444738592) (lf 3522861) (lf 3522861))) (node (node (lf 125906229502117) (lf 15301853284) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 954875279644983372) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 630578721601978376) (lf 131407143526567) (lf 131407143526567)) (node (lf 3514795) (lf 7453277332776530870314) (lf 3514795) (lf 3514795))) (node (node (lf 95119232770189) (lf 9150449846254446313516) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1117019159479009382) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194289) (lf 828737105206640648) (lf 16175194289) (lf 16175194289)) (lf 1080949679992307723)))) (node (node (node (node (lf 286731) (lf 963870384875814966) (lf 286731) (lf 286731)) (node (lf 7449600047) (lf 8412679162496524402732) (lf 7449600047) (lf 7449600047)) (node (lf 1827023) (lf 1103483072902791176) (lf 1827023) (lf 1827023)) (node (lf 2056403) (lf 5534689831825006821388) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 126454307012636) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 9150449851752004452406) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 138003608223776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178761) (lf 792714905257377812) (lf 3178761) (lf 3178761))) (node (node (lf 156132798865428) (lf 12885934144) (lf 156132798865428) (lf 156132798865428)) (node (lf 106115691389105) (lf 9150611986836148224064) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967038159) (lf 1130534360702631992) (lf 14967038159) (lf 14967038159)) (node (lf 3350935) (lf 7231916400593078714404) (lf 3350935) (lf 3350935))) (node (node (lf 3825524773) (lf 7379508363183486566428) (lf 3825524773) (lf 3825524773)) (node (lf 1646665) (lf 9150548947436481200212) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 7969669054559328321544) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309935) (lf 7305793459875714990136) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483134469) (lf 1080973869248479243) (lf 2483134469) (lf 2483134469)) (node (lf 1080969475564863632) (lf 7527091336166825705524) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1679505) (lf 1130485979237498892) (lf 1679505) (lf 1679505)) (node (lf 8523800663) (lf 675616916899020812) (lf 8523800663) (lf 8523800663))) (node (node (lf 3422740499) (lf 131952938975276) (lf 3422740499) (lf 3422740499)) (node (lf 4362543159) (lf 963870384271835190) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 1130512369127571492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 972858890352525332) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 13691076684) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 7896161336625625464904) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 1130514570432561222) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 6789194543922755797030) (lf 3244363) (lf 3244363))) (node (node (lf 7046897713) (lf 900805695837372444) (lf 7046897713) (lf 7046897713)) (node (lf 14564270279) (lf 1080980467258097748) (lf 14564270279) (lf 14564270279)) (node (lf 16175177957) (lf 738665112659066888) (lf 16175177957) (lf 16175177957)) (node (lf 3219847) (lf 8191246185913173721150) (lf 3219847) (lf 3219847)))) (node (node (node (lf 109960827576454) (lf 1026938371845161046) (lf 109960827576454) (lf 109960827576454)) (node (lf 1482805) (lf 9150503893848021368884) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1130485979774369812) (lf 14698602707) (lf 14698602707)) (node (lf 13872496543862660726840) (lf 828739304229896204) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 98966516703378) (lf 105565330604086) (lf 98966516703378) (lf 98966516703378)) (node (lf 136352328261812) (lf 900822188511789114) (lf 136352328261812) (lf 136352328261812)) (node (lf 14564368585) (lf 1130511269750145062) (lf 14564368585) (lf 14564368585)) (node (lf 3227943) (lf 8191210135125922136086) (lf 3227943) (lf 3227943))) (node (node (lf 15235080355) (lf 131955757547606) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 8855473093253559795784) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099008066820260004) (lf 1130534363252768862) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227993) (lf 8191237165519779430438) (lf 3227993) (lf 3227993))) (node (node (lf 26941055131685) (lf 6715425585324827770924) (lf 26941055131685) (lf 26941055131685)) (node (lf 119860593524939) (lf 119855224012890) (lf 119860593524939) (lf 119860593524939)) (node (lf 110621361578709332299202606) (lf 7969759126551875895304) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 14362402902) (lf 999907975907491910) (lf 14362402902) (lf 14362402902)))) (node (node (node (lf 112160656195725) (lf 8456585227) (lf 112160656195725) (lf 112160656195725)) (node (lf 34638441930791) (lf 1035926877456089140) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330785989) (lf 1103489670912180246) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826438225983) (lf 675621314945531924) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 963870386419851398) (lf 125356808634426) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 96111964126363120197550110) (lf 9150503900445091135552) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 138000118644778) (lf 14832853205) (lf 14832853205)) (node (lf 3391797) (lf 891820483057057824) (lf 3391797) (lf 3391797))) (node (node (lf 1026919682631049378) (lf 15436071014) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56630687899719) (lf 9150566957436944203852) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 6493920521460625080328) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457381) (lf 882798992432857130) (lf 3457381) (lf 3457381))) (node (node (lf 130304007577741) (lf 8486403088396713525292) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480325) (lf 1117024657037197418) (lf 15906480325) (lf 15906480325)) (node (lf 974931) (lf 855758702970912776) (lf 974931) (lf 974931)) (lf 1026915279751708683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080966172666970123) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288702993) (lf 9150566939844758159404) (lf 3288702993) (lf 3288702993)) (node (lf 16040714443) (lf 1130511267736879112) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 6272559594774731063308) (lf 1728691) (lf 1728691))) (node (node (lf 2214731785) (lf 10470015004) (lf 2214731785) (lf 2214731785)) (node (lf 105015642742935) (lf 900819989488533558) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 1103473179177041956) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326217) (lf 8191183112428646236180) (lf 3326217) (lf 3326217))) (node (node (lf 120956816359564) (lf 119860189937736) (lf 120956816359564) (lf 120956816359564)) (node (lf 12953518256) (lf 1035933475868033088) (lf 12953518256) (lf 12953518256)) (node (lf 14967087321) (lf 1103500668712976446) (lf 14967087321) (lf 14967087321)) (node (lf 3227973) (lf 792723701350400036) (lf 3227973) (lf 3227973))) (node (node (lf 3288653833) (lf 9150395794262824747036) (lf 3288653833) (lf 3288653833)) (node (lf 57730333745223) (lf 981901275455766612) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258185) (lf 792708304429383688) (lf 7047258185) (lf 7047258185)) (node (lf 3391859) (lf 7969885253729721565240) (lf 3391859) (lf 3391859)))) (node (node (node (lf 73735) (lf 963882479503720524) (lf 73735) (lf 73735)) (node (lf 3959857203) (lf 9150422829054728552500) (lf 3959857203) (lf 3959857203)) (node (lf 1974417) (lf 1103473177566429196) (lf 1974417) (lf 1974417)) (node (lf 7986667575) (lf 7969732107153134878732) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 105565196386356) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 8855464076158700388406) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426882121) (lf 1130525563267301412) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211543) (lf 6493992586751244533782) (lf 3211543) (lf 3211543))) (node (node (lf 10625612834976808796176) (lf 117661971955796) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8338874188302428700867) (lf 9150539933640156676168) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139264581) (lf 138001997692998) (lf 57731139264581) (lf 57731139264581)) (node (lf 3457357) (lf 792724800862027814) (lf 3457357) (lf 3457357))) (node (node (lf 10920940896786848202760) (lf 918820094346887196) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 119310502109321) (lf 9150566962934502342742) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676909) (lf 6789149491433807593480) (lf 15906676909) (lf 15906676909)) (node (lf 131950455947275) (lf 7969885260326791331908) (lf 131950455947275) (lf 131950455947275)))) (node (node (node (lf 13422952585) (lf 1117010364392734806) (lf 13422952585) (lf 13422952585)) (node (lf 1387137825643986964) (lf 8412670159695316156468) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569875) (lf 1103489670777962516) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521802424) (lf 882782499758440460) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 116560313417877) (lf 117659958689846) (lf 116560313417877) (lf 116560313417877)) (node (lf 172627285393450) (lf 981886981804605498) (lf 172627285393450) (lf 172627285393450)) (node (lf 1117012018962530504) (lf 1130514568285077542) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3522857) (lf 891795196571336726) (lf 3522857) (lf 3522857))) (node (node (lf 1351717) (lf 126458467762266) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 109959619362888) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 5534653800828964536328) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 8191246172719034187814) (lf 3391835) (lf 3391835))) (node (node (lf 1351106279510458404) (lf 7822239236948668891180) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 42336231399437) (lf 1035953265735155812) (lf 42336231399437) (lf 42336231399437)) (node (lf 16108085454) (lf 7453277314084833198088) (lf 16108085454) (lf 16108085454)) (node (lf 15436144742) (lf 999910174930747466) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 385041) (lf 136348502573176) (lf 385041) (lf 385041)) (node (lf 34638307581975) (lf 9150666023434607001652) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 1130525562327777302) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040449) (lf 7231862348601457147924) (lf 1040449) (lf 1040449))) (node (node (lf 12550643859) (lf 136351925076026) (lf 12550643859) (lf 12550643859)) (node (lf 106115691372703) (lf 8855392024062220468288) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810637) (lf 1103489672657010736) (lf 1810637) (lf 1810637)) (node (lf 3522869) (lf 118754235842592) (lf 3522869) (lf 3522869))) (node (node (lf 3691307043) (lf 136355548954736) (lf 3691307043) (lf 3691307043)) (node (lf 98531217821735768159698950) (lf 8855464088253328293964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108012517094375590) (lf 7305577260705321746440) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408231) (lf 828759095439196208) (lf 3408231) (lf 3408231))) (node (node (lf 1062946280693907596) (lf 8486421102795223040044) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121509793800333) (lf 1130480481410842632) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 882780300735184904) (lf 679987) (lf 679987)) (lf 1116987273641295883)))) (node (node (node (node (lf 1335443) (lf 1035933476472012864) (lf 1335443) (lf 1335443)) (node (lf 91882494649641645491191824) (lf 9150611975841031946284) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 13893214409) (lf 1103500665089097736) (lf 13893214409) (lf 13893214409)) (node (lf 2007253) (lf 7231790286609372577804) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 109962706092076) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 9150503894947532996662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1103478676735262756) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260685) (lf 8191237155624174780436) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 131954818023496) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 9150666030031676768320) (lf 5033746499) (lf 5033746499)) (node (lf 14899970264) (lf 1130534361105285182) (lf 14899970264) (lf 14899970264)) (node (lf 3227975) (lf 7453367401470543560740) (lf 3227975) (lf 3227975))) (node (node (lf 7046750217) (lf 819740902544556060) (lf 7046750217) (lf 7046750217)) (node (lf 48933166948361) (lf 9150611997831264501844) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032777) (lf 6125057697579801018376) (lf 8121032777) (lf 8121032777)) (node (lf 3252619) (lf 7969903268128231079992) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122439) (lf 1080976068271767563) (lf 1122439) (lf 1122439)) (node (lf 12148170915) (lf 864790092957876276) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 1130507969470382092) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 7453232280287582666764) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 117659824472116) (lf 1220629) (lf 1220629)) (node (lf 136901614297269) (lf 1080963974583681078) (lf 136901614297269) (lf 136901614297269)) (node (lf 1549304248486510664) (lf 1130534359360454692) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3473693) (lf 747680008495218710) (lf 3473693) (lf 3473693))) (node (node (lf 2885984291) (lf 14227947604) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 9150566955237920948296) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134550210374361710628) (lf 1130525565817438282) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391829) (lf 7453313359374526644262) (lf 3391829) (lf 3391829))) (node (node (lf 90067113590792198824411146) (lf 8043744272225569259548) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829040083011) (lf 1026938371241181270) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129856929895) (lf 7453232278088559411208) (lf 62129856929895) (lf 62129856929895)) (node (lf 12080701492) (lf 8191327254005001420868) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 1155085) (lf 1117012562409111563) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 8043744285419708792884) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 137998642249748) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056429) (lf 909804097522712588) (lf 2056429) (lf 2056429))) (node (node (lf 10256777044239291965446) (lf 12214681654) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1126004372998078634) (lf 1080966173606936634) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 190221820584010) (lf 1103512761730449446) (lf 190221820584010) (lf 190221820584010)) (node (lf 3375405) (lf 90166933094432) (lf 3375405) (lf 3375405))) (node (node (lf 55528894341157) (lf 14630764634) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649893058) (lf 7896161338824648720460) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 61029808136231) (lf 6272523563778688778248) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162463) (lf 972868785957175334) (lf 3162463) (lf 3162463))) (node (node (lf 1351106279510409228) (lf 819749698637578284) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 182524098150412) (lf 125352782151780) (lf 182524098150412) (lf 182524098150412)) (node (lf 7584211049) (lf 7010591485112017682440) (lf 7584211049) (lf 7584211049)) (node (lf 16644104312) (lf 1071978764487688286) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 81605370723245044590002182) (lf 102265050841116) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 93696104703966975552176150) (lf 7896044233139708969014) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9002984002601856041108) (lf 134701180551200) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3187075) (lf 738671709728833556) (lf 3187075) (lf 3187075))) (node (node (lf 14698373267) (lf 116561118134336) (lf 14698373267) (lf 14698373267)) (node (lf 105565935583390) (lf 963875880487796800) (lf 105565935583390) (lf 105565935583390)) (node (lf 14832738461) (lf 134701986414640) (lf 14832738461) (lf 14832738461)) (node (lf 3522871) (lf 7453232293481722200100) (lf 3522871) (lf 3522871))) (node (node (lf 56628540203047) (lf 6715389547731715719196) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 9150621000632472748108) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 666607518621007880) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309929) (lf 7969885249331675054128) (lf 3309929) (lf 3309929))) (node (node (lf 3288719399) (lf 7896161321232462676012) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1130485978969063432) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 891787499989942280) (lf 2007267) (lf 2007267)) (lf 918833285130780683))))) (node (node (node (node (node (lf 548869) (lf 1116991671687872523) (lf 548869) (lf 548869)) (node (lf 7449468971) (lf 9150539918246993887276) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1130496974085505032) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 972852293282758664) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 117658213859356) (lf 1695879) (lf 1695879)) (node (lf 105015777091735) (lf 7896071254737473241142) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775720983) (lf 138001460477984) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 8191102047635353419796) (lf 3260675) (lf 3260675))) (node (node (lf 119859250970770) (lf 12885770304) (lf 119859250970770) (lf 119859250970770)) (node (lf 35738356162593) (lf 9150566950839874437184) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070935) (lf 1130514569493037112) (lf 14967070935) (lf 14967070935)) (node (lf 3522875) (lf 7969759141945038684196) (lf 3522875) (lf 3522875))) (node (node (lf 1035927981061849222) (lf 8855211860285916020764) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466154191170060422) (lf 1080976069211586636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121032807) (lf 7231799291609604079624) (lf 8121032807) (lf 8121032807)) (node (lf 3506539) (lf 7305766438277950718008) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1409359877) (lf 918844284206678088) (lf 1409359877) (lf 1409359877)) (node (lf 105564995944592) (lf 9150666019036560490540) (lf 105564995944592) (lf 105564995944592)) (node (lf 1679561) (lf 1130534357481406472) (lf 1679561) (lf 1679561)) (node (lf 8121147479) (lf 666609717644263436) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 125355869110316) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 954863185017077814) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 1103489671851704356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293455) (lf 7969903248337021779988) (lf 3293455) (lf 3293455))) (node (node (lf 1564831) (lf 119860458373196) (lf 1564831) (lf 1564831)) (node (lf 14161584323) (lf 918844282260521032) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 1130525565414785092) (lf 15504023779) (lf 15504023779)) (node (lf 3490121) (lf 1071946878650482724) (lf 3490121) (lf 3490121))) (node (node (lf 7046897701) (lf 7896107269240841109532) (lf 7046897701) (lf 7046897701)) (node (lf 13490512069) (lf 1117009263874359380) (lf 13490512069) (lf 13490512069)) (node (lf 1630363545429098538) (lf 7305649318299359805448) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506553) (lf 7305793463174249873470) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4899086345) (lf 1080980466318344203) (lf 4899086345) (lf 4899086345)) (node (lf 12550824099) (lf 7822338320538517733428) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 1130525561656688652) (lf 14698586323) (lf 14698586323)) (node (lf 8121032793) (lf 7453277316283856453644) (lf 8121032793) (lf 8121032793))) (node (node (lf 117108525670547) (lf 136351522422836) (lf 117108525670547) (lf 117108525670547)) (node (lf 1116998273120780468) (lf 8486367067296275890234) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14564384969) (lf 1130504672680280102) (lf 14564384969) (lf 14564384969)) (node (lf 3244321) (lf 8781478923887937257494) (lf 3244321) (lf 3244321))) (node (node (lf 15235063971) (lf 125358687682646) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115941660810297348) (lf 9150611991234194735176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 125909316706469) (lf 1130534362850115672) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359063) (lf 7305766428382346068006) (lf 3359063) (lf 3359063))) (node (node (lf 102266125508770) (lf 85770363551772) (lf 102266125508770) (lf 102266125508770)) (node (lf 99740291233317385788735498) (lf 1080981566769725526) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833871) (lf 7231889363602151653384) (lf 61030076833871) (lf 61030076833871)) (node (lf 13691314252) (lf 8781560015069509140550) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 95118293082253) (lf 125352782102539) (lf 95118293082253) (lf 95118293082253)) (node (lf 1098977826827436180) (lf 981883683269722164) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1531272257522401300) (lf 1130496975025029142) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 137455329968348) (lf 6789077440436839301140) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 819742003734659206) (lf 109963645616186) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956087) (lf 7896125303430559924288) (lf 69823350956087) (lf 69823350956087)) (node (lf 14698569931) (lf 1130514568553513002) (lf 14698569931) (lf 14698569931)) (node (lf 3211569) (lf 96764002959392) (lf 3211569) (lf 3211569))) (node (node (lf 98967590576290) (lf 15435907174) (lf 98967590576290) (lf 98967590576290)) (node (lf 56629748359235) (lf 8043744298613848326220) (lf 56629748359235) (lf 56629748359235)) (node (lf 127008828350631) (lf 5534689829625983565832) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375461) (lf 7969786166841337839658) (lf 3375461) (lf 3375461))) (node (node (lf 130303739125925) (lf 864785694911365164) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793849485) (lf 9150666050922397696102) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177905) (lf 8781478916191355863048) (lf 16175177905) (lf 16175177905)) (lf 1116978477548142603)))) (node (node (node (node (lf 548875) (lf 1026920779659116598) (lf 548875) (lf 548875)) (node (lf 1450033) (lf 8486466138791496826924) (lf 1450033) (lf 1450033)) (node (lf 1958095) (lf 1130504670667014152) (lf 1958095) (lf 1958095)) (node (lf 2056371) (lf 666609712812425228) (lf 2056371) (lf 2056371))) (node (node (lf 1140957193) (lf 10469851164) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669463) (lf 7527172402059630149686) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 16442523680) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211529) (lf 7010591491709087449108) (lf 3211529) (lf 3211529))) (node (node (lf 156132597465100) (lf 112163608428616) (lf 156132597465100) (lf 156132597465100)) (node (lf 106115624272048) (lf 1026926276613275712) (lf 106115624272048) (lf 106115624272048)) (node (lf 14967038111) (lf 1103489673596534846) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 7305703376888051138596) (lf 3547567) (lf 3547567))) (node (node (lf 2617548809) (lf 7822230220953321111580) (lf 2617548809) (lf 2617548809)) (node (lf 48933166964805) (lf 963886876946251860) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161893) (lf 675614717875765256) (lf 7584161893) (lf 7584161893)) (node (lf 3342703) (lf 7969876246530466807864) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630618117) (lf 1117002667811340360) (lf 4630618117) (lf 4630618117)) (node (lf 131954281685136) (lf 8412535051706494795828) (lf 131954281685136) (lf 131954281685136)) (node (lf 1974473) (lf 134699569905676) (lf 1974473) (lf 1974473)) (node (lf 8523800631) (lf 6125057699778824273932) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 136350985551916) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 8412697182392592056374) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 1103492970386636836) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 8781623037976501747732) (lf 3227925) (lf 3227925))) (node (node (lf 14966841503) (lf 131955086458956) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 8043735289215570313288) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 1103500669249847366) (lf 15504007331) (lf 15504007331)) (node (lf 3293515) (lf 7305703377987562766374) (lf 3293515) (lf 3293515))) (node (node (lf 7046832137) (lf 7896125283639350624284) (lf 7046832137) (lf 7046832137)) (node (lf 13490512009) (lf 1117009264277127252) (lf 13490512009) (lf 13490512009)) (node (lf 16175177933) (lf 8781388844198808289288) (lf 16175177933) (lf 16175177933)) (node (lf 3416479) (lf 891817186803892286) (lf 3416479) (lf 3416479)))) (node (node (node (lf 109960827576454) (lf 1035945571099918422) (lf 109960827576454) (lf 109960827576454)) (node (lf 1387139475112869924) (lf 918833288486420532) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134467) (lf 137998641659924) (lf 14430134467) (lf 14430134467)) (node (lf 136905775325369) (lf 7453340366678639755276) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 116558702747794) (lf 109963377180726) (lf 116558702747794) (lf 116558702747794)) (node (lf 1531963) (lf 918836587021303866) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 1103490771497566246) (lf 16711885013) (lf 16711885013)) (node (lf 3260711) (lf 855766399552307222) (lf 3260711) (lf 3260711))) (node (node (lf 12013887651) (lf 136353804124246) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 9150620998433449492552) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099004218327990436) (lf 134706147213416) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277145) (lf 882796793409601574) (lf 3277145) (lf 3277145))) (node (node (lf 26941055131661) (lf 7822230229749414133804) (lf 26941055131661) (lf 26941055131661)) (node (lf 119860459299010) (lf 9150666044325327929434) (lf 119860459299010) (lf 119860459299010)) (node (lf 132507192058063) (lf 765686710423339016) (lf 132507192058063) (lf 132507192058063)) (node (lf 14362001419) (lf 8781650087062056714310) (lf 14362001419) (lf 14362001419)))) (node (node (node (lf 112161729937549) (lf 1117024657037197323) (lf 112161729937549) (lf 112161729937549)) (node (lf 34638441930775) (lf 1035926878798266420) (lf 34638441930775) (lf 34638441930775)) (node (lf 117112149942421) (lf 1103490770423824406) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884494345342271550) (lf 828743699054985236) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10671595667) (lf 126456320278586) (lf 10671595667) (lf 10671595667)) (node (lf 96114251527134608588390430) (lf 918839885556187200) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832853197) (lf 1130534359763107882) (lf 14832853197) (lf 14832853197)) (node (lf 3424565) (lf 107759119400992) (lf 3424565) (lf 3424565))) (node (node (lf 125356406571173) (lf 16107044970) (lf 125356406571173) (lf 125356406571173)) (node (lf 98530627489893313900199942) (lf 981896877409255500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846534) (lf 6789068426640514777096) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3506533) (lf 891806191687614506) (lf 3506533) (lf 3506533))) (node (node (lf 130303739076749) (lf 9150485875051465343020) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758931085) (lf 131949851967594) (lf 13758931085) (lf 13758931085)) (node (lf 974899) (lf 7305793433487435923464) (lf 974899) (lf 974899)) (lf 94565113888779)))) (node (node (node (node (lf 1204359) (lf 1116994970222805003) (lf 1204359) (lf 1204359)) (node (lf 7583703085) (lf 981879285223211052) (lf 7583703085) (lf 7583703085)) (node (lf 14966972615) (lf 1103490769484300296) (lf 14966972615) (lf 14966972615)) (node (lf 9224480056518695862450) (lf 6493920523659648335884) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473609) (lf 98967589650476) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322647) (lf 7822338321638029361206) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415255) (lf 1130494776941264932) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178765) (lf 828743702276407316) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 125357748158536) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1080969471202246720) (lf 1597507) (lf 1597507)) (node (lf 1827037) (lf 1130525565012131902) (lf 1827037) (lf 1827037)) (node (lf 3260741) (lf 8781442902787499622436) (lf 3260741) (lf 3260741))) (node (node (lf 7046832167) (lf 810733703289798684) (lf 7046832167) (lf 7046832167)) (node (lf 48933166964745) (lf 8486529211176512684116) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642313) (lf 882780298318970888) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424627) (lf 8191246182614638837816) (lf 3424627) (lf 3424627)))) (node (node (node (lf 188423) (lf 1026932874287022156) (lf 188423) (lf 188423)) (node (lf 3959873587) (lf 8412580087702768582708) (lf 3959873587) (lf 3959873587)) (node (lf 1080977173958426768) (lf 1130494775330652172) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16712130791) (lf 738667311682322444) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237139) (lf 109963242962996) (lf 1237139) (lf 1237139)) (node (lf 8120639541) (lf 1026920779055136822) (lf 8120639541) (lf 8120639541)) (node (lf 66526426865737) (lf 134701181108260) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 6494001593950499291158) (lf 3227927) (lf 3227927))) (node (node (lf 1297071879269629968) (lf 119860995244116) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1613893) (lf 954873080621727816) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1103512763877933126) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490125) (lf 7010591501604692099110) (lf 3490125) (lf 3490125))) (node (node (lf 1400875) (lf 954848890023739420) (lf 1400875) (lf 1400875)) (node (lf 14564270217) (lf 981902374967394390) (lf 14564270217) (lf 14564270217)) (node (lf 15906480301) (lf 7010510420318724866056) (lf 15906480301) (lf 15906480301)) (node (lf 136348502523915) (lf 8191246189211708604484) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 106507) (lf 1117010363385823243) (lf 106507) (lf 106507)) (node (lf 1387139475112755220) (lf 954862084163272756) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8043744303020015894674) (lf 1130514567077117972) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905573990584) (lf 7969885229540465754124) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1237015) (lf 119858981978166) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 1026922978078392378) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 1130525563401519142) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 909809595080851478) (lf 3195179) (lf 3195179))) (node (node (lf 3557138469) (lf 14630600794) (lf 3557138469) (lf 3557138469)) (node (lf 125908377215173) (lf 9150666034429723279432) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616135) (lf 630578716770140168) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440987) (lf 891803992664358950) (lf 3440987) (lf 3440987))) (node (node (lf 11068262641749675245580) (lf 8412535047308448284716) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 182524098199620) (lf 8855473108646722584676) (lf 182524098199620) (lf 182524098199620)) (node (lf 131957436235982) (lf 7969786148149640167432) (lf 131957436235982) (lf 131957436235982)) (node (lf 15435874315) (lf 1071967769371410506) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 647185) (lf 136347898544139) (lf 647185) (lf 647185)) (node (lf 65424633159703) (lf 1080962875072053300) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 134700241584150) (lf 121510330671253) (lf 121510330671253)) (node (lf 991345) (lf 7305649324896429572116) (lf 991345) (lf 991345))) (node (node (lf 14698127507) (lf 12483280954) (lf 14698127507) (lf 14698127507)) (node (lf 105015911309471) (lf 9150539929242110165056) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810589) (lf 1130512369932877872) (lf 1810589) (lf 1810589)) (node (lf 3359031) (lf 6494001601647080685604) (lf 3359031) (lf 3359031))) (node (node (lf 3691372583) (lf 16107159664) (lf 3691372583) (lf 3691372583)) (node (lf 118210990497987) (lf 9150611993433217990732) (lf 118210990497987) (lf 118210990497987)) (node (lf 1108016365720617126) (lf 7453151213295266594824) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424615) (lf 7305793455477668479024) (lf 3424615) (lf 3424615))) (node (node (lf 1062944631225090188) (lf 8855355984270085161004) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 1103463281693196296) (lf 130305886822541) (lf 130305886822541)) (node (lf 1666396739890462770) (lf 7453376393276635529224) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 94566456066059)))) (node (node (node (node (lf 1597587) (lf 1080969472745799744) (lf 1597587) (lf 1597587)) (node (lf 106114751766673) (lf 1026915281496997932) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695949) (lf 1130522262853320712) (lf 1695949) (lf 1695949)) (node (lf 2007221) (lf 7305577262904345001996) (lf 2007221) (lf 2007221))) (node (node (lf 1187981) (lf 112161729380396) (lf 1187981) (lf 1187981)) (node (lf 9076626847213796245654) (lf 918834387998048310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 1130500274499485732) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162383) (lf 882786897804951572) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 136352864600136) (lf 4228112407) (lf 4228112407)) (node (lf 5570617411) (lf 1080969472141819968) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 1103490773510832196) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 882795693897973796) (lf 3260743) (lf 3260743))) (node (node (lf 3825606693) (lf 7527136358968959959068) (lf 3825606693) (lf 3825606693)) (node (lf 57729259970569) (lf 1026937271729553492) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820872) (lf 6272631650169745866760) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375481) (lf 909828286778523704) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1237127) (lf 1117004865827602443) (lf 1237127) (lf 1237127)) (node (lf 12148170899) (lf 7822320306140008218676) (lf 12148170899) (lf 12148170899)) (node (lf 5704933443) (lf 1103489670241091596) (lf 5704933443) (lf 5704933443)) (node (lf 16577781943) (lf 747674510937079820) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 125356405981236) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184567) (lf 1116992771602710582) (lf 136902151184567) (lf 136902151184567)) (node (lf 1549304248486494280) (lf 1103475378334548006) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3490077) (lf 7969786155846221561878) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 131955623329876) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 981894678385999944) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603336999258325028) (lf 134703731245130) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424597) (lf 7969822193439333613606) (lf 3424597) (lf 3424597))) (node (node (lf 90068884478223274941366282) (lf 9150548916650155622428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 8855473100950141190230) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574827) (lf 7969741112153366380552) (lf 69826572574827) (lf 69826572574827)) (node (lf 12214919222) (lf 972885278631592004) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 42334217805837) (lf 125351439925259) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973625493) (lf 963869283418030132) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257522516036) (lf 137998775877654) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056413) (lf 8781559983183671934988) (lf 2056413) (lf 2056413))) (node (node (lf 84023517546408279781031942) (lf 131953610063926) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 7527172407557188288576) (lf 1564735) (lf 1564735)) (node (lf 190221619183690) (lf 1130534359494672422) (lf 190221619183690) (lf 190221619183690)) (node (lf 3440941) (lf 792724797103849504) (lf 3440941) (lf 3440941))) (node (node (lf 99517413499043) (lf 126459138850916) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276696404162) (lf 8043735291414593568844) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108203214782563847118798918) (lf 6493884492663606050824) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277151) (lf 999890383721447462) (lf 3277151) (lf 3277151))) (node (node (lf 97318390292645) (lf 7379562415175108132908) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980293) (lf 9150666049822886068324) (lf 13758980293) (lf 13758980293)) (node (lf 7584210993) (lf 7231952413996934955016) (lf 7584210993) (lf 7584210993)) (lf 1032199))) (node (node (node (lf 1187975) (lf 105563585773596) (lf 1187975) (lf 1187975)) (node (lf 105015777091763) (lf 8043618185729653817398) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002017000365523092) (lf 137999715434528) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 6494001592850987663380) (lf 3195139) (lf 3195139))) (node (node (lf 102265185861778) (lf 117660629778496) (lf 102265185861778) (lf 102265185861778)) (node (lf 105565935550622) (lf 9150548936441364922432) (lf 105565935550622) (lf 105565935550622)) (node (lf 1826911) (lf 138000521297968) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 7969741127546529169444) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120685952352403462) (lf 7379472334386467536924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044291) (lf 1080976068272013388) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498697) (lf 6051207670890045292552) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359083) (lf 891809490222497840) (lf 3359083) (lf 3359083))) (node (node (lf 4228259887) (lf 8043735273822407524396) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 137997836353544) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 8781541966586139164680) (lf 2007251) (lf 2007251)) (lf 1026919677798285323))))) (node (node (node (node (node (lf 155655) (lf 98964502642699) (lf 155655) (lf 155655)) (node (lf 4228243495) (lf 954857687458938924) (lf 4228243495) (lf 4228243495)) (node (lf 1695947) (lf 1103478674856214536) (lf 1695947) (lf 1695947)) (node (lf 2023603) (lf 999873891047030792) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 119857237147676) (lf 1695903) (lf 1695903)) (node (lf 135802505339063) (lf 8043645207327418089526) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106488855) (lf 138001997414432) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 747678908983590932) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 131954281152576) (lf 1286173) (lf 1286173)) (node (lf 35737953509409) (lf 981890280339488832) (lf 35737953509409) (lf 35737953509409)) (node (lf 14967070927) (lf 1130522266074546232) (lf 14967070927) (lf 14967070927)) (node (lf 3244351) (lf 765702103586127908) (lf 3244351) (lf 3244351))) (node (node (lf 126456052375686) (lf 9150359765465805717532) (lf 126456052375686) (lf 126456052375686)) (node (lf 8486466157489772093574) (lf 1117004866230616140) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7047274569) (lf 7305586267904576503816) (lf 7047274569) (lf 7047274569)) (node (lf 3539307) (lf 8191210153817619808312) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630585349) (lf 954873077803057159) (lf 4630585349) (lf 4630585349)) (node (lf 131954281685164) (lf 1080958477025542188) (lf 131954281685164) (lf 131954281685164)) (node (lf 16174915785) (lf 1103463281961631756) (lf 16174915785) (lf 16174915785)) (node (lf 8121147447) (lf 8781316788803793485836) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 126455380754476) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 8043744286519220420662) (lf 3825655861) (lf 3825655861)) (node (lf 9076770979996205891734) (lf 1130511269615927332) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326223) (lf 909808495569223700) (lf 3326223) (lf 3326223))) (node (node (lf 1826975) (lf 125358016593996) (lf 1826975) (lf 1826975)) (node (lf 15235326147) (lf 9150503904843137646664) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 134703328591940) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 6789167522324991524902) (lf 3162443) (lf 3162443))) (node (node (lf 7046733833) (lf 8855337961075482624028) (lf 7046733833) (lf 7046733833)) (node (lf 119310502125765) (lf 116556689129556) (lf 119310502125765) (lf 119310502125765)) (node (lf 1630363545428901930) (lf 7453223270889304653832) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539321) (lf 882809987549134910) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9740205138888510980100) (lf 1117009264881107028) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550824083) (lf 7896125296833490157620) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 134699570495500) (lf 14295916739) (lf 14295916739)) (node (lf 8120901689) (lf 7969786150348663422988) (lf 8120901689) (lf 8120901689))) (node (node (lf 117110136283283) (lf 12080627764) (lf 117110136283283) (lf 117110136283283)) (node (lf 136351858475188) (lf 864793391492759610) (lf 136351858475188) (lf 136351858475188)) (node (lf 16711885015) (lf 1130507971215212582) (lf 16711885015) (lf 16711885015)) (node (lf 3277089) (lf 7305766419586253045782) (lf 3277089) (lf 3277089))) (node (node (lf 11476983971) (lf 126458199326806) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 1026930674659786824) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307497435301) (lf 134705073422430) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424599) (lf 855775195645329446) (lf 3424599) (lf 3424599))) (node (node (lf 12483649698) (lf 1080949680932519964) (lf 12483649698) (lf 12483649698)) (node (lf 981897982156300482) (lf 8486529214475047567450) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 69826438324303) (lf 7305676339897124077576) (lf 69826438324303) (lf 69826438324303)) (node (lf 14228185172) (lf 8191327255104513048646) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 112711552966797) (lf 131948912394251) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098979476296204436) (lf 9150611980239078457396) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311307530437) (lf 1130500273559961622) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523735135) (lf 7305586274501646270484) (lf 8523735135) (lf 8523735135))) (node (node (lf 963857191810515078) (lf 116560715481146) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 69823350956079) (lf 8043699256020504772672) (lf 69823350956079) (lf 69823350956079)) (node (lf 9224371956933029675210) (lf 1130525563669954602) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309873) (lf 855785088431357984) (lf 3309873) (lf 3309873))) (node (node (lf 125355869642914) (lf 131956831289446) (lf 125355869642914) (lf 125355869642914)) (node (lf 47834058006599) (lf 8412679180088710447180) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941351) (lf 6051198663690790535176) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391845) (lf 792726999885283370) (lf 3391845) (lf 3391845))) (node (node (lf 97318390243469) (lf 7527172396562072010796) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 1080990362862747750) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507124990128) (lf 7231979435594699227144) (lf 132507124990128) (lf 132507124990128)) (lf 810742494416699403)))) (node (node (node (node (lf 286739) (lf 1116992772206690358) (lf 286739) (lf 286739)) (node (lf 3288719405) (lf 9150548925446248644652) (lf 3288719405) (lf 3288719405)) (node (lf 13893198023) (lf 1130507969201946632) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 6051198665889813790732) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 131951865233436) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841255) (lf 7822320307239519846454) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610110881991) (lf 16845176864) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227913) (lf 7231952420594004721684) (lf 3227913) (lf 3227913))) (node (node (lf 10537312397) (lf 116561655005256) (lf 10537312397) (lf 10537312397)) (node (lf 12953567416) (lf 1035933474525855808) (lf 12953567416) (lf 12953567416)) (node (lf 122610245099727) (lf 1130512370872401982) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178821) (lf 7453277329477995986980) (lf 3178821) (lf 3178821))) (node (node (lf 7046750245) (lf 8412526031313100505116) (lf 7046750245) (lf 7046750245)) (node (lf 57729259987013) (lf 981901274113589332) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 738665108095631368) (lf 66527500738633) (lf 66527500738633)) (node (lf 3482023) (lf 882806689014251576) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 109960223506504) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 8855256909476329340980) (lf 1466419) (lf 1466419)) (node (lf 1646737) (lf 137998104789004) (lf 1646737) (lf 1646737)) (node (lf 7986798679) (lf 6272631652368769122316) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220755) (lf 11543756844) (lf 1220755) (lf 1220755)) (node (lf 8120639543) (lf 9150566945342316298294) (lf 8120639543) (lf 8120639543)) (node (lf 48934106603593) (lf 1130514568150859812) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277077) (lf 999880488116797460) (lf 3277077) (lf 3277077))) (node (node (lf 10625612834976808796176) (lf 136353133035596) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 8412670170690432434248) (lf 14161633475) (lf 14161633475)) (node (lf 1035953273856082082) (lf 1130525565549002822) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375437) (lf 7453277330577507614758) (lf 3375437) (lf 3375437))) (node (node (lf 7046897673) (lf 8412634117704157593628) (lf 7046897673) (lf 7046897673)) (node (lf 14564270277) (lf 8412697199984778100822) (lf 14564270277) (lf 14564270277)) (node (lf 16175177901) (lf 6272640657369000624136) (lf 16175177901) (lf 16175177901)) (node (lf 3383707) (lf 8191327250706466537534) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13422895238) (lf 1035945568885194763) (lf 13422895238) (lf 13422895238)) (node (lf 1387139475112869908) (lf 7896161325630509187124) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430134419) (lf 1130494775867523092) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437720) (lf 7305793435686459179020) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 116560313360530) (lf 112162400469046) (lf 116560313360530) (lf 116560313360530)) (node (lf 1414164371814629418) (lf 954865384040333370) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136903762026697) (lf 1130512369261789222) (lf 136903762026697) (lf 136903762026697)) (node (lf 3309863) (lf 882787997316579350) (lf 3309863) (lf 3309863))) (node (node (lf 15235113123) (lf 14362329174) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 1035937873914544200) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 138004682096744) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342681) (lf 7453376409769309945894) (lf 3342681) (lf 3342681))) (node (node (lf 24741897609229) (lf 9150395803058917769260) (lf 24741897609229) (lf 24741897609229)) (node (lf 119860593516738) (lf 1080983765792981082) (lf 119860593516738) (lf 119860593516738)) (node (lf 16108085478) (lf 6789194527430081380360) (lf 16108085478) (lf 16108085478)) (node (lf 14630469643) (lf 1071965570348154950) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 918828892453732493) (lf 131950456062064) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 31339772698647) (lf 1116991671688314932) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237829) (lf 1130512368188047382) (lf 121510599237829) (lf 121510599237829)) (node (lf 1040505) (lf 6125057704176870785044) (lf 1040505) (lf 1040505))) (node (node (lf 12550660253) (lf 12483117114) (lf 12550660253) (lf 12550660253)) (node (lf 106115691405495) (lf 7896161332227578953792) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832853149) (lf 1103483075587145776) (lf 14832853149) (lf 14832853149)) (node (lf 3473717) (lf 108858631045152) (lf 3473717) (lf 3473717))) (node (node (lf 1368103) (lf 16643981418) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 8486529206778466173004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 7010429355525432049672) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539301) (lf 972870984980430890) (lf 3539301) (lf 3539301))) (node (node (lf 792728653582860428) (lf 900814491930394668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14832738445) (lf 136347898544234) (lf 14832738445) (lf 14832738445)) (node (lf 811091) (lf 7969876220142187741192) (lf 811091) (lf 811091)) (lf 1080958476085461003)))) (node (node (node (node (lf 1335431) (lf 900825487650652224) (lf 1335431) (lf 1335431)) (node (lf 7583834161) (lf 8486529189186280128556) (lf 7583834161) (lf 7583834161)) (node (lf 16040714439) (lf 1130512367248523272) (lf 16040714439) (lf 16040714439)) (node (lf 2040053) (lf 6789068428839538032652) (lf 2040053) (lf 2040053))) (node (node (lf 3288604689) (lf 102266124582956) (lf 3288604689) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 8412634131997808754742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976631495) (lf 1103475378200330276) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195149) (lf 7305793440084505690132) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 126457259802696) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 1116998268758081600) (lf 4765294659) (lf 4765294659)) (node (lf 1827033) (lf 134702925938750) (lf 1827033) (lf 1827033)) (node (lf 3162439) (lf 7969822192339821985828) (lf 3162439) (lf 3162439))) (node (node (lf 3825524745) (lf 7527091322972686172188) (lf 3825524745) (lf 3825524745)) (node (lf 57729259986953) (lf 1026937270387376212) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121098345) (lf 891787497707929608) (lf 8121098345) (lf 8121098345)) (node (lf 3506547) (lf 891813888269008952) (lf 3506547) (lf 3506547)))) (node (node (node (lf 319495) (lf 1026932871938015243) (lf 319495) (lf 319495)) (node (lf 12282405043) (lf 864790091615698996) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 1130496974353940492) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 6494001588452941152268) (lf 16712130775) (lf 16712130775))) (node (node (lf 1466515) (lf 112162266251316) (lf 1466515) (lf 1466515)) (node (lf 8120705081) (lf 1035927978309894198) (lf 8120705081) (lf 8120705081)) (node (lf 1549287205854937160) (lf 137999715991588) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3277079) (lf 6789149499130388987926) (lf 3277079) (lf 3277079))) (node (node (lf 1297071879269613584) (lf 125358553464916) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 46734412128323) (lf 963880279876485192) (lf 46734412128323) (lf 46734412128323)) (node (lf 1603338648727339076) (lf 1130534361642156102) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3539277) (lf 7231952430489609371686) (lf 3539277) (lf 3539277))) (node (node (lf 58827026571307) (lf 9150539909450900865052) (lf 58827026571307) (lf 58827026571307)) (node (lf 972888033719779464) (lf 1026938369899003990) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1080994217999302828) (lf 7231871349203642138632) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 10470088732) (lf 891820485338775620) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 352267) (lf 117656200593419) (lf 352267) (lf 352267)) (node (lf 101716973740197) (lf 9150539922645040398388) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 1130525562193559572) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 891789699013197836) (lf 2056411) (lf 2056411))) (node (node (lf 10256632915856606773254) (lf 125356540198966) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819325107) (lf 1035930177333149754) (lf 12819325107) (lf 12819325107)) (node (lf 1558297154224275530) (lf 134701315325990) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309867) (lf 972859989864153110) (lf 3309867) (lf 3309867))) (node (node (lf 6778363941) (lf 131956025983066) (lf 6778363941) (lf 6778363941)) (node (lf 125908377247941) (lf 1080973870188331080) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 6051162634893771505672) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473755) (lf 909818391173873702) (lf 3473755) (lf 3473755))) (node (node (lf 1351106279510458380) (lf 8855256905078282829868) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 182524098199564) (lf 9150621013826612281444) (lf 182524098199564) (lf 182524098199564)) (node (lf 16040902862) (lf 792708308187611144) (lf 16040902862) (lf 16040902862)) (node (lf 868363) (lf 999917871512141912) (lf 868363) (lf 868363)))) (node (node (node (lf 647179) (lf 94568469331996) (lf 647179) (lf 647179)) (node (lf 93696104730989123407855654) (lf 1116991672091082804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 137998776467478) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 991297) (lf 7969732111551181389844) (lf 991297) (lf 991297))) (node (node (lf 14698373277) (lf 109964048269376) (lf 14698373277) (lf 14698373277)) (node (lf 864796144299327646) (lf 954868682575216704) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832804045) (lf 1130514568956166192) (lf 14832804045) (lf 14832804045)) (node (lf 3408183) (lf 6789149506826970382372) (lf 3408183) (lf 3408183))) (node (node (lf 6912663591) (lf 16644030584) (lf 6912663591) (lf 6912663591)) (node (lf 127007083520195) (lf 1026932873683042380) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870067985174806694) (lf 7969660047360073564168) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 7969876242132420296752) (lf 3457383) (lf 3457383))) (node (node (lf 1062946280693858444) (lf 9150503889449974857772) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854107422429315212) (lf 1130484879457419272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 7969885227341442498568) (lf 2023669) (lf 2023669)) (lf 819754097288069172)))) (node (node (node (node (lf 1597603) (lf 1116998269764829248) (lf 1597603) (lf 1597603)) (node (lf 132504104607917) (lf 9150620983040286703660) (lf 132504104607917) (lf 132504104607917)) (node (lf 1695945) (lf 1130525561388253192) (lf 1695945) (lf 1695945)) (node (lf 2023543) (lf 7453151215494289850380) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 116559775957036) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 7896161326730020814902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 1103483074781839396) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211535) (lf 7969885233938512265236) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 13422805064) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 1116998269160849472) (lf 6644359235) (lf 6644359235)) (node (lf 6913040483) (lf 1130512371275055172) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 8191246171619522560036) (lf 3293511) (lf 3293511))) (node (node (lf 3288637449) (lf 9150449837458353291292) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745161) (lf 8855473099850629562452) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076604459) (lf 6493992579054663139336) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408249) (lf 972878681561825336) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1368199) (lf 112158642372619) (lf 1368199) (lf 1368199)) (node (lf 12550856883) (lf 8043681235024925491252) (lf 12550856883) (lf 12550856883)) (node (lf 5704933395) (lf 1103490769752735756) (lf 5704933395) (lf 5704933395)) (node (lf 16577650871) (lf 7453250294686092181516) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046450943836164) (lf 126455917625396) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184565) (lf 7379562422871689527354) (lf 136902151184565) (lf 136902151184565)) (node (lf 14564384981) (lf 1130496976098770982) (lf 14564384981) (lf 14564384981)) (node (lf 3522845) (lf 792716004769005590) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 136353669906516) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 8486529204579442917448) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727093284) (lf 138002266128458) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3473749) (lf 8191183122324250886182) (lf 3473749) (lf 3473749))) (node (node (lf 102815948431523) (lf 9150611967044938924060) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979639883) (lf 1035945570495938646) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574823) (lf 747672311913824264) (lf 69826572574823) (lf 69826572574823)) (node (lf 12885426187) (lf 999906876395864132) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 80999653353768227677749252) (lf 1080989262411497483) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1098979476296319140) (lf 963869284760207412) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1531272257522515988) (lf 1103472078725873686) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007277) (lf 972854492306014220) (lf 2007277) (lf 2007277))) (node (node (lf 100615985488019) (lf 136351656640566) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356244535) (lf 8412616123096857378880) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853195) (lf 1130500274902138922) (lf 14832853195) (lf 14832853195)) (node (lf 3457325) (lf 828753594659684384) (lf 3457325) (lf 3457325))) (node (node (lf 125905692565667) (lf 131956697071716) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839618) (lf 954875278302806092) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 108203214782563847118798886) (lf 7231754255613330292744) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3318163) (lf 8781650069469870669862) (lf 3318163) (lf 3318163))) (node (node (lf 97318390292621) (lf 8043645201829859950636) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906480331) (lf 1080989263351119972) (lf 15906480331) (lf 15906480331)) (node (lf 16175194349) (lf 7305739390291907379208) (lf 16175194349) (lf 16175194349)) (lf 1106046))) (node (node (node (lf 1302673) (lf 109961632350236) (lf 1302673) (lf 1302673)) (node (lf 101717107957927) (lf 8486340043499488362550) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834291348) (lf 137999849668640) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3219847) (lf 6789149498030877360148) (lf 3219847) (lf 3219847))) (node (node (lf 119857371906194) (lf 119859653066816) (lf 119857371906194) (lf 119857371906194)) (node (lf 105015844192414) (lf 963875881829974080) (lf 105015844192414) (lf 105015844192414)) (node (lf 69825364451415) (lf 1130534360165761072) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391803) (lf 747687705076613156) (lf 3391803) (lf 3391803))) (node (node (lf 127005875298467) (lf 7527046286976412385308) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023109831) (lf 1117004865827848268) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274597) (lf 6124994647185017716744) (lf 7047274597) (lf 7047274597)) (node (lf 3391851) (lf 972874283515314224) (lf 3391851) (lf 3391851))) (node (node (lf 7449485359) (lf 8412670155297269645356) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1103472077786349576) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 7969903241739952013320) (lf 2007219) (lf 2007219)) (lf 98963160465419))))))
set_option maxRecDepth 524288 in
private def p32493 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x335286ac24d207e0b42869c7af0df9434604382fe9883195c81083cb07c23102867c097012a2ff2866cb170cde2c62865ccd30ab634aa864c7ab0d2d1b2636490c78f561b52025c3ad0095431634e87a90d2942f620390bca1870ffc2018d2aa1831a8403d50bf8f361c6a367c6cf0ebe1c7a85ec65720f542ee18d848906e542e600d81c6a16f195c1ff8403216b33dc8108cf4a167259c4ba85c312d942c635a80d68d0f1a1c03d50af880e0222856c12505fd42ae847807a8dcf1b9c03d50a98f361ad2588cb1d162a170c588508f8d6a1e6c35046e78d46405406b46878d4a086c34386e6a0db1964092908e8d631ea4358506180f641b43454d0b807e0a0c0c04a1f8cb201fc50f4ca7994e30041c88caa8cff1964853441b8cb6196420d867f20c2342c0f890a7828e071a852c3a506b5426e180812e9a1719fc83090a31a1600fc65d909b0346012461250a38cb20c2c850c28305f1418633f8cbb213633740c69060a12f060413480d6a11f0bfc17d8283062519fe33f841b03ce33fc84d908f19ba064c830508f8cfe106c0f38cff007e04fc0c082831a1606a4612803b21360122830d003184919fe092867e9893423c358467f883642746488c490392196417d8301212e023c8308055025e1b0c33f869700be008c8128c24a13f071c00d9084a13b196c83cc65920f1426e20d865b0cb201fc17d821d013a41e60f981f720cf05040e347178f521c5a6a2c7ab0d3d106e09290970835192632c8d4488371924849907905263374685865908360bec189809f032e309220dd07119da192484990790526337410080371922418483380570836196417d808906020fe4097807b213341b4360441b99221924833808f01263124612808900da106c02550798c92424c1348c9120c2419c32c8c79006a0bec180831320f2035c358867b0d82425c097808b011e024c6248c25009a08a4213806ca12f041c84ac6590cae0402849c65905fd419e3068601007a00fc14e90668c931924848c0150106414a324c6590c9233fc185908d85f6422e03f82248c9341c46768649039a31246489087184a4234083806921164192846c033012e41840fc8057211a04b46a5906b00f61a74847c67b0d8204c2846c65905fe422e141908983263372843c099009142160929052a10702b407250818d6e1e24366507f8d621ea434546ab8d861eac35546498cb2049483e907f0c920ae417f4649a0fa41fc1858cff024a192432c816d1976062466e828305fd41fe3248d0b20fe05b465d81a51a9d41fe68586490c1a17e412f8167027e33740c88197184a409467f507d824a41d283dc3e1079541e605290528eff1eb43bf5077850a039283ac65905f541ce32c865720dd41c632c81c287670ecc0275061822a196432b811720de31e2324c64920ce4182837c0b5020941b63d4869ca0d7195c20083fd20d334dc8108d40a0cf196404182fea0c31924832865905f2012461290611a160c2c67f8193033e33745068cbaa0cb1964831c07f05fd41860d181971976337482fc03f141b04fc0c0404f8076013a324c65b0c1217e43248a0d184a00ec02783b30a91283650686010bf2353c32882830336337282dc03f027e060a6a2c09f143f0c4c17d4a0d8c92196c30485f90a92283450f83af0cde27ba50fc59b1a9d283630485f90cb615246a78601141a27b47fa8587184a287c0d7856f0506342a506c6571419192632d86090c0217e46a2864920b615243278d4f13da0e7c7fa8c24a0bb007c0b2505b8cb6195c30486010bf215243278a0d86a60d245108a1313ee0f341de8d408c93351450682850c91416632e860b0bf20d5423b50538cb2195c0824a0da0a6351432d860b0c1218042fc8c790a92353c2b78a0d20af3fdc2534a0d8cae283424284871a9634dc09684150a2128362c28a0ca0ab19d451350539a8a0a0c324cd0b0c92353a828c60b0c020e0c1c284150949413e32c85d7209b021c17d46fb8c360d4427b84768d131a2437d503fa07e1bf2825c61b0986194a0a5c14902961852824c617099e193a823c79f0dd71eb437550458c3a08dc13050438c72185c15e8652a083404401046f58f5e1bd281fc7af0dd11e563ca85f48e7b1e8439e503d8c2e194281dc7390ea31ebc3a850398c2e193a3a2c48b0e721ebc3a246ed8f421bb281bc223011140d600d801d0a5d40ce0a781c0a06318642a4866308ed40be31682e504ed40b6257902b88721172814c01d06b1409e0a081c0a04b00ec811c09f009140862078329079d407e05680ca8af715ec2bc858916f515ee5c1857b16f14076065901b803605a280cc041070618ec1c050178e3a40563c486b6a02708e412f50118286051430a500f8082103c1c0500d88220f3a805c25d0195402620c8088a00f02cc22a50058c06183c2524ea99d5239a42438ea0a00700ec024475b8f521d6a800c0ad0199195626886549fff16d43324ffd8c2e1952254c03b013e0132251c4a90c0a128a7fdc5150cc93fe625284a30c763fda7f9c3231fe53fde2048041074a0c841c14ff5807602841d8804a9fe70f7420383c69fe310241d683809fdf05840104fed89f619927f5c79f0ecf1eb43b34fe98c1617f42da8fe789e619927f2c3bd09b93f8e20f842f01113f8605c80fe9fbf183c30281810ae53f7622384490041) (ReplayFast.packedGroup 6 0x20c35287b1141a021c01980430cae32bc81083cf19560c541918489194e0db246dc67f0d9632623d8c6a50e1309a404380830cae060400f83cf034e34fa352c67f04d217e4352859f0d963264366c1a719d51b2e0418a0c8d4b09a42e58083006606040c3813f0aa642ec3528cbb034e353a352c5691956069c69945cb8b9609a436645cba0e6236c839812718e631bc0928c690776318c33f8c650406317404981150066015c03d86a50ebe1e2c35187890e12021c04186cb18c204fc0c185532282045403f866b0b960bb42ec830104591b2e83986ca8d9b41cc1dd8c630106283463086cb834e31da1ddc5f9024e04948398115010e00cc32b860d0c0219640b782a118961b3462e8c6918e6024c1038c6f191e44fc3d8807b18561a7434f86a100461ea43d5879b0d2a19f4365818d18c244ac632813d077605f40818553020e175c02f8c79037219ac5404c8fa0e61b340c98c668d9b010c64786cd193b024c8678c828d9b323c62585f9024e04540438033032606346418c9d0d9a1e248a24cb7946e3242647c18d033644f462585f9024e04540438033196e1b343c49145191d29f632b865915620b8453e51479912408464351458d8e1adc08a80330cae196406b80a50206041c0984cb7996e44ac67551438f121c2289ec093191d346608a80330cae196406b812f014a44f2625c125189609cc0cd8d18a13301ec84c8134989704948398c4b0326426a8a0ca3718f1312e83987b11856008c0938c7318de0494634820718ba024c08a8033227e01ec34f87ab0cfa1a743d486c10d2a17e403f86570cb205cc1dd8103020e04bc02f8301039208921ddd07318ba021c32b801d014a02bc1e78013189631c41dd810900c11ec6839812718e631bc0928c69040e31740498115006644fc03d869d0f521b04628818d18c21ec488b513f80ae01546329135185531be32b83fd080231c48108c6ea27b041c081509b99e209cc63347b1820e41cc08a8c6118ba426c3d8513b822a01fc32d81f518fa426c11246cd840204f402b86a30d9a01ec0be85530b8a175c8358d4a8daf1d7c36b4c9d8cb232748338cdea25705048954491807a04ac24880e68e271e6c3895139828207ca89bc0ad20ed1c863858720a26b19640ef81c2a18b431403d513383c605040b251318d3e01ea897c09318fd44b6053907318c5428632c90a0a25719640ee81c4a2530a0c1884d0b827e342a893c66f17bd4496019808d00be011c891c68f0d3106ee02b81ba8dfb173430486010df9448632e86570cb2089403f809b0202441e82980af02251bf6204856c8bf3035488386fd0bf11bfe3d686fea23f00cc0498117025e035c328d0a90d8917e630085f912e219bc328511d89fe25c288dc09b03ce089288cc6711631445e04d81e700d1441e4b8867312091bf615e86fc99fb2304584c93b017a2232328c65112dd23be37786d18f1e1b4246dcc67035a31da06ac8ef01aa236c174897094d701fc041804894bb103451bc5e30ba51ec632e807f0f620892477c65911dd1d4e32c830b05f1035632c88ef11b6446448280d5061e09e6092909281ab196406a82ff024a03563a98279222628dc6788a5d01aa0b1a52ec6570cb2041452e810081ab0354093911b1a29297632e801b015e1ec40b24a37841a0c423d8c1e702251d4e15f86fda20e25c213cc5f90c1a09e413290f70c1a17e41328ca3015e414c041807f0092303c37cc1a71a3109e688c85f90c12196c32c86f904f20be451b8ca302b2152c58446f9854e2302336c7ad0ea509e64b8862d046a17e4304865b0cde09e416886fd0e021ebc3d086e90df2093413b8159031e0624336854b17b119b62fc86010ca234641858cfc84f325c43378a6f0c5a08d4304860105a21c0438287a10e1a1be43d8827904ee03540b7817714ba29ac33685b90add297632b8a610c02182c27e84ff222e297288dc4fd0cae1804305897112aa13fc88b8948a23319cc4b85117898e129288ac6a500f5444e8398c688e771eb439d51118466093a887c23305a1443633c8beca21719d45f6510984660932883c66f12dd441633b8beea0e7048c8394c518cae19648824c3b8cae1964011802518763144882c0af021e040a881c23505d20b42324c07f0c9143ce32c812505f643cc880c20d0625283e50984ff141d43fe2068088a1fb07e40fd8cbea1e743cc87e50df88020ff486f50fd8cb2049484282ff05f6006c14182b921b2300c0b290fb833e325287cc09900d143de0579084a1eb04fc87850f3a1b2439a83bc03d025241da878c25d02c943be644811718e1435611990d49a8b0454640811720e6319233dc20d0cf51b560de807b1a8a1b5233dd0d90cf543b620383cea1d7144428b84a6a1d300ec050804a8cf719ec873c193032a308a872c65719ca408467150e3827a156c0be50e181ae319286dc1890326300286cc03b0142012284fc6c50d1f1e6c34746838cae30648108c168cf7196433d8129050a0bfa33dd06d213e1a0c631867b022e31fa84fc65900ae427c65f468381160254601803b21b519ee8368c63006a106c87081ff00f61a74350867b0d061b0435a8c7f21b200d432c80d704d20be41808134a1c3195c1ff840321bf334c8108ccea1bb00d403d908f01b9436e04a8049180543660529084a1af195c24084890a22)) (q (ReplayFast.packedGroup 6 0x540578089013a044a641c19319a5320608e811918b9236e049809519051a9663190d701b10eee46d86a519bd04862fc80030cae196452e81211796041400e83bb0b3e31be8768d10877704841dd4c6599ba066c6a746b78cae19640018105014a41cc2fc803300b20ffc2cf8cbf18ca09cc06b86b70f121a8c03d80931901048609080031503197432b8659194504862fc8003024219fc6448a8118dd32260428a5d0cae196400181050036060c304860106c615b2634cc65223e3202090c40b0bf2000c32b8659024231bc082801b038e2a06634859f15021024695412180062a040908a5d0d3e17e400186570c1a180432c9073020a0a8400d80a5038e32640498ca71922167c6444ca78c0218241b1857719ce32ac6534c9987f217e40198c9900ae01ec350879b0d6a32ec2cf8cd3195e31c265dc03318f232bc66e4c9987f200cc64c8cbf18ca0164139807b211e438265bc11d18f231c4659c59f18c932be13980d6995733b42ad8cbe994f33b465f8c650cd609cc55b4ca3a12a041400a80af0112026c0894c9d8e2e1a2a1ddc0030cae19641dd8ce09933000c32b865919ca0eee85c810482430474090907318e506de1dd81b6992b33b433f9088991f42dc67f4c87881a174a63fc657216931f667c848918cd31de87e8201198131be20684091a6d31a62048ce2878b0c6c1e24c6181460222394c7ab0e51315e1108088989f2f2c2eb85d30006182430084330ae60104044471b80f6423c06c400580f61a7435087a90f361a2c38d8047000a0db2626c29305fd312e0518c40988b195c1e74c41807e022261dc3950a2e34e261cc48101b130de2058510985f07f41038cc0985702041164a87950e2a0632b840701462a041e74bcb8836346a543d0bd150d2b4e01180629587024c6444a87812a023461c4a818032022253ec40d0c12180433f85730bad28de6a5848918f11a9e353807a941b195c83449dd891203623d6c03301b10f162cf83c48e13080c38447938ce62f2a366d0c31a6e0fec6a046cb8d3a01ea352c8db03fa338234fc69f0412082c663469f99ba081c68d46978cae0ffc20191468b971eb43c985f48777195c32c8a7d05be0b9456941b78cae19645438b0705d22b0a03bc7890d8e04c2001c115010e195c32c8125024e0eec2e58077000644bc6638cd518fe1ec43668cbf20e2071c0e4801b003e040c1e7810719a601640db83051982451489a8789186a1a6c02f41b78f6244bc097911f0d8e44b43c48c4f0d36314402f8c348007049404386570cb619fc35281b700060ff4202840120d643942eb85d30ad234cc6438d0f1a56178c1e58c41217a0f7418881f319ea109c68f8305039a0e744ee41b780ae015402c8c37217a3392001c67f00ee172c0928115006606dc6708c8101261a7c03d86a10d2e1e6c00190b08d3f19fc043820b03fa33b451b8cde8d2f172c33f8c81012604946708077022a01fc01986570cb21a7435087a90f361a5436086b501ae34640528301060a040c66f8107044a1b2c0e4805e836f1a5c03b85cb024a045401981b7000630ec06b8203215506de34b86a500ee172c0928115010e020c01986570cb206dc081801b003a02941e780d70d6e1e24351871d00f6080c10281831a22346c2a985692176343a34bc0430126433c046869f190506de02181b7193a04940db88db020e0454019807b0d3a1b2c3d486970d8207340988c8291b7080c0fc8cf0836f041c0928115010e00cc0db869f0d9601ec1018205146e346a365c0770b960454019869d0d421ea43cd86c10d6a035c0538131185e3144626469f8bf2021c0498c2f217a236c64441b7820e19fc2fc8125022a00cc32e805b011a044c34b81c9036e073c03d869d0f521b04890913b21ea0c3a34bc08d0d4a01dc2e58125022a021c041803300be449434c869707161e6c3d586b50d3e036c03d84810912080c1028d0f1a3615a41c346a58cfe01dc2e58127024a045403f80330cae196468a8c8b19ce024c02b82030d4a01ec34e86a10f521e6c34a86c10d6a346406b8301060a029400180a719f2040c62b8225020e31440e4805f18891a9633f812719ce015c04386570cb21a9469d9021079e34bc00e83230806040c6928d4b020e009c1c890bd0ba631142f19125039a33e2352c08707f60ffc6978d4b05c715a42eb407780ee049c13483bb19aa1b2c65981a71a9101de1dd8125022a021c01986570cb201dc8978cc718fe1a943d886cd197e41c40e381c90036007c0a08103079e32540838cd300b20b8c3d5869700be30d489a819f19810b8e34f86c300f60b8c09746cd87761a940928cc7225e17e408a80870066015c101807b0d421e6c38d86cd19a6167c66e85d319b206b42f18cc08f63008c0128c3518a2313a37cc033004e0e7402346cd87761a942e580870066195c81083cf199e0c54191848906da0e4466546a58cae437a03bc0870cae196433f86a500ee0ff4202840120d643942eb85d30ad234ac69983cb079e31041ee85e3003a008c68f8cf502060e740e6810722491a9609287b10df21ec433f86a50d991c261058cec8d4b1ec4352871b0f361a842fc8115010e00cc0218057040601ec04990cf19061c2446dc59f196d1ec6352871b0f361a841348125022a00cc36588db194631f402b8203012601ea352c2690b96) (ReplayFast.packedGroup 6 0x186c23e42618c3a0982133c61d04cd097e30e825e8ca7185c32942db8cb20b6a1c2c04107090e1e0208386870301041c041b7877206da341c0030d05303631a9038981318748094c058652403a601c003184930060018c1e97fb000c60e4bfb800630625fbc003182d2fce0018c129797000c6064b0180063022561c00318092a1e0018c029503000c6004a5d80062ff23c9c00317f51c1e0018bf68dbf000c5f946b58006303a351c00318451a8601e90828d2f1bbc33fc78f0dbd193e2d88664877f132431b864e871301041c442e3a1521c1a0dbc0490c1a1804839869680f71e4c580404985c606dc0248cf71a0a06ac69f404985c606dc024830d0006303c6048c0d03fa01ec33f819118050eee02a809103a200ac02f41b780061a8400183bf05c606dc33f83bb0622012403dc05920e6000c60490cf17f62ff401a811d060a29745fb80a700f6049c60f83fd213101ee001907317f600d402c8657212a041c09786c50d8e1e6c3c486b50d46036403d848107f20ff42888c1e94bb000c6028c090cb631440578bf303e6414c0e6812713ca19a460f41b7800606dc350c049181d06de00181b7077f012460c41b7a0e6183430082a105c60c440db8049877e00ec32e8049210e01fc54043bf815e29ac82941b7836e03541df8059185e41cc5068003180630248678bfb04e6047403d86a121b61e6c35a870917ee09741604709814e035a171c2e3007e000c38482e3007e408c171867f007e000c60c8c0514ba30945438c1f0cd6167c4b84a87824e1a724eec659038d0b8e4ee800305c52a06089909493bb41cc3068601054240944ee4a0d806a00dc63149dd81aa41cc00186570cb2300c60c8bfd17f600dc1038059023209cc52e8c2507fe167c6029071225644d40e381c918022fcc00d808f0056018c82983bd024e2ac43358c1e91b7007c1af484f827e059a3d8c37b094d1c268118c0e809b00ec02646cd8832174a028c03b00a11ade351807a8d5f00ec84346a581461024044469f8cea2f3a34ec0a30b8f102c0444063a18a018a025c04100950b8e8128c0e80a313140284121807a0122001c6590006048417d82ff060209a4171869d0b8e1044540469d8d3a41b409042e382421a74001865905fe0a0c17d831302421a74001865905fe0a4c13482fb060219fc54082e30b8e106420d469d8242000c32b86590d3a041400e83cf08220bec17f830104d2171a34ec0030cae1964082801b038e41cc090869d05c6106a2fcc7890d5d0b8e17185f91a8a167c877469d8242000c16e86590b720bec17f830104d2171c20c8c4e8b8f195c32c8003020a029484a810720e60b8c2e3911f023e322a2e3cc5d023631ca171c1210b8e0b8c0018a868b8f04842fc80030cae19642e3867f05f60bfc180826905261a745619095020a236c08380a514ba31a42cf841a8d3b0484171c5c70006196417f829305060bec33f82e30626195c32c8003020a029484a810702420bfc13482fb060231a41028a5d0835171e090860d0c02171c83988db0d2f41f413c830b0539171e09080030cae1834300865905c60bec17f830104d241cc84a8105053a041c00d80a50616071c63b8c6885c70b8c1fc8c8885c7195c32c8003020a029400d9095020e41cc090803305f60bfc0e3830104d231a402b807b0d3a1a843d4879b0d821ad409780d718b9048600186570cb2171c082801d18de171c88986570cb2000c08280a5002a006c09088db0bf2016434b8cc70cfe33841dd859f17960b8c34f80330d9a01ea171c3f907f60b8c687469f822e321234bc1210b8e064c67845c78b8e195c0018659020a007487645c78bf2328c34f867f20e632dc651869f0cfe195c32c8003020a029400d812111b641cc2fc884f0e121a9401986b7141a31c467280570f6201ec2e383110d2e0c1448547b1807e1b3601986a10f361ad484b46b799461a7c33f86570cb2000c08280a50036048446d90730bf2213c384803300b21adc03d83ff077e0c44648830511fd1ade2fc867f007e00cc350879b0d6a1adc2cf90e104d2060235bc1ad1a9d1a7e8398c8102421a9434f8c8318fd1a7e651869f02421adc0da86cd191e0ffc64a46cda0e2072402c86570cb2000c08280a5212a041c46d9073006601ec34e86a10f521e6c34a86b50d9a064c3d8805f186a078c87d46cd8066319c6578cc08d6f1adc63246a5994604842fc86a50cfe41cc46d8cb70cae19640018105015e1c241b186cd0066277461c8ce518aa015c012807b0d3a1ea43458c3b008d30e632b86590006041405290730e1217e4019805918f201ec350879b0d6a102c61c8510946f0c1409749dd8cae19640018105014a41cc1b186cd0bf200cc63e805900f61a843cd86b518f227742cf8a3701b1277601989dd19cd31e66598c7898fb00cc6728c711a76015c244871a909f33dc66f859f19fd1a968398c810242328c34f86570cb2000c08280a50036180483988db06c6182c64c90eb19461a7c090907311b6195c32c8003020a006c0528c9906c61b34019884f00f61a843cd86b50d4a328c090869f20e6195c32c8003020a029446d83630d9a064c63e484f8c1618041b184ab0c1215dc02c8d4118e234ec8658489109d31f667b909b18ce31f402c90dc993319640e38c9899471034644c0030cba195c32c9095020a))) (q (q (ReplayFast.packedGroup 6 0x46062658476a2ff14e48bec76b0ddd45ee118824e8f6318ec3d8517989e212fc6a451158ebe44528bbc6eb221145d60ab91738a4214e28b8c2ff062145be6418228a2db16cc0b4516b8b1a14e28b4c3bd09ad459e26191658c6e40e28b1c45f22c3093c8afc6f30e85457666f81f4a2b71dac29b515982ae432a37bc6ff0ded455e0f48228a2ab1a243d351238c3a19923bac023008e448c3ba51538c6e194a8a8c1470305035e37c907f01ad05360a6814f0c29453e02b81f92229453602c83fd0d9535560d681a91e81024604880971aa9452e04d81df00d9452609282d901f9451e0ee9145828207128a0c01d223e3f7406641a98352375c0cb8f32835306ac0c881a91b7d44fe337867716252f9e337867517cd44f633a866f16ad44ee58e913b0ce219cc58d513b97e219e458f4b1d8cea19bc33b8b1c893b113424e832d0c2944be1ba802099e300f4897483589ea12fc2218cf09053148429e48259052209419e883490530cfc19c8828a26b1d3c1644cd599aa0db23a7c637098e40e2349c4bb0e9e1a4a897c041094530660178c18a25b116c25b512b87e2421a892c0b702091c6e01a871aa24304ec0e781baa23f14ac889c63d0c2943f6201855506dd43ee09180eaa1eb10541c35097881e425a17bc12505b20bda877c6390576194a875c4bf098a0d62872c1eb21c7026c03650e185de08fc16d50df89f6436e0338112a1af31fc18950cb8a3e14e2862c55f21871dc43b250bb89e2199285bc4f108ed42d631c903ca16302bc07e50ab8c2e40e430086648df7111437d509b888a11da84bc329070542563009038a11f1d2c3c050898a52057c2a55087813a01b2841c3e320e30c8c1ac506ba072180c2a550698de60932828c6110a9d412e282851aa07f180c81c50318eae408e39983d8a02f13ac2228478a0271cec3b385370bde1172807c44508f940260b182649fe318fc2554f778c7e0a6a7bac44308f5353e39e845c9a97183c2a4832506b1352622184789a8b1df436d4d4186ae153a69fd03f222134ee2de85a69a730d548184d378a520082699c05919da10ec697c7550e7a117a695c5290a4e0082692c44509cd347e06482649a371af468cc0bd0219345637181d89a23087c1884d0f8e661d5a682c23305a533fe02c805719e933e62058cf78866022267ac5210b5133c6064847899db10ec26e4ceb85b242b2673c05907fe1b2a672c321074e0e02671c25d02d11e3601a84890f1a405c06e4ce1805200d40478ce10e121ac434a4ce18212017a175c1fd060a0baa66fc61d0c3205a266ec4f502253366013839106de335664e804699a7334c7bd839b1ee9334e1c883951eed333e2f1840d0ba1332e287844b09cd331e2da83f689c313847f04cc18102174a638cc71045132fe09180e49977112c274850509cd32de0b681670476098262ac321093e3152659c0fd020202e42734caf876a0132655c52f0c29329e27c866499470cb4195861499331e5c1ac4c9588120e0a3d6c1eb0f59324611b825e991f10541c44c8b807a04a40444c89a2460182642c12b01c9320e2f2866499030bc40444c7f825a1a7263ec12d201131e606680d30162097a63bc4c108861bea639c31706d931c62d6866498df04a401e90fe98d304c40308c67a1921b0a632c79706b9318e39983d4852b10642ea4291852a0a4430a4c5d8d5a1a6262ac4150701314609685108f331a3c35690a90f32011a627c35b1877007c0b44c3988120e02009c0d9202a004a61ac07f05f5044604e811107de01aa617c32106b1309600f835a984740440b34c1f8c2e199260ec48901b9306622d80be982f13dc3324ad38d0a1ba23d7c40907111eb61f8806c8f57105c044407780be01dc34d47a986420d6a3d0c09d07da01b23cdc32106b91e6605f84af01b11e5e19383250c290fd60f683f500d90a7e0f68664852f0a5c303829e8f2b1b3c1b7406380aa018a1e2c05907891e3e01c90e28f1b0ff485d478b80824142384c1170e111a9602086a48f13045c3d6477580aa2b4a32ac6170ca9011e0198046837b015c0de437180720dc21b7c03906dd017e02a805e878701641e1436d80720db21b9c03906e505f601b817c81bb00d406e40d9806a036206dc03501b5035e01a80d6878301641e0406180aa01821dfc617077d1da63d087948ec71e843ba47478f421d1a3a5c7a10ed11a063cd86808e4f1e6c3a546ad8f361ab2365c7a90d951c363d487268e0b1c3438246f38e1a1bca371c70d0dc51b4e38686d28d7f1c3435f47598ec61d623a0c7630e811cd63b187348e4b1d8c39246bd8ec61af23c1c78f0f051dde3c787768e671e3c399476b8f1e1daa342c7af0d091df63d7877c8ee31ebc3b8470b8e161e323b0c70b0ec11d3e385874e8ebf1d7c3c5477b8ebe1dea3aec7890eb91d363c4874c8d8f1e24363467d8f5619f2388c7ab0e2117d63cc85f48f231e5c2fa46858f2217d2009c68500251a0634080128cfb19f40094c138c6e412a607c0411fe1152e30c854a84c7187413142658c3a09920c0c03f0301061601f8184830700fc0c14187807e061a23cc61b08f1139e32b84e6870701041c140e5807a0392075c03d01d503a601e80e881cf00f407345498c3215222a8c6190aa1153630c854c8a9f18642a7447f8c3611fa23dc61b08f511de30d847688fb) (ReplayFast.packedGroup 6 0xe747aa8e9f073a380c18f87b50a32000c0208d310cc911c600a847109ea03323dace9f073a380c03e8041032606347be8f210bca455a3d9c7b30cea1ed274fc0411d2e380c01f8f4903363a7a7cac5ab234d3a7e74b8e0300823eda701ce9707220e5c74f8041007e3d340c98f790bc615d47018fc09d3f3a5c1c8839704ea0c7c74f84890f96131c437c86f0fb53a7e01e8ece9d2f0c7c13a838b007a006474f8e9706b211cc7ca83971cd6122487587ca9f2b00ec1c5801906b211cc01e8d651af6122487584cd0b36214a74bce97063e0e2c00c8015243211cc7ca835d019e09742a5860923e548661c58f1f00761c1c2799218a4370e5c73552138412018a428c4bf10a13e2e020803d0c1e180c2554e9f863e0e2c28c804100762fdc78f92189d2f0e2c78f803b17963a5c90c4e998e861bcc12a47618d721d84281486f8cde19d44374e978716006418f846f240d37766ee8ddf07363e2a6eec395071a377218fc31f0716006400a84f309ea13c41ac8e97019a3a6274bc015019a010401d8e9f1ae60e6c74b4e9f872a0e346b84e99808200ec6bb8e9f07223a627e3c03b1f772fdc3324fb387260e646f6431f863e09d218ec31d1f660e7c7db431d87360c726f7c391072e0e547de431f89fa146a13ac38b04ea0c7c6f78fc707220e5490d92130a2a3eea90dc31f1bde486c7e3521fa2fa14fa90dc38b07220e5490d921d9e3e348a90dc395072e0e44001838b0cca485c7de4fc7863e37bc7e380030716010428a921b1a5a3f241ce92191f65486e6f7839f07360c7c7e3851500060e2c0208fb71a6248663329217810a01f41f591e7086948561f586649f8f01047e3839f1f95484e00c8475240f13cc1ac4e038ab61f4a6f7c31f1c060e2c042807d008200ec90384351bde484c1c983991bda479c902803b008230547fd52139bde484c902838b1e3e01f4042843523ce3fea909c041007648466fd838d1be537be03e838b010a10d490285150076306c0208df70716199470291e7071e37ba907d087241716bc3325207863e481c020803b241648367508df6a417010401d92091bda0e646fd520980760e341c98df2a40f0c7c701920507160fac78f8ffaa40b02140418041007a182c3008657094e1442901c117026948060e681d11b3947fe0e78dc29e3f006430d861906b9380e01d80411bf2380c1c98e06863f09d41c580410076006478f8517180237e4703838f063d47ce23991f2863f0c7c6f851f3a3e63e562398f52906306dc5fd4825904a20c419d88429e3f3c7c1c8839d0082145c7e54f1f84ea145c78f4f5380320d742d88358863f11cc18f4f1f808200fc00a91ff1f6a3e547a98473019e09740c68f1ea3ff0e2c1cb91ff08e63efa8ffcfbf0006006418f51fd8c3216c47f651fb9bc60e3c6ee4ea19bde0e3c702431f86ba0d642d891f2863b0e747e4427584ea00ec0208d731d423a8c1cf85171d3d09d613a8397072a3aac28b8eae84eb00ec6bc803b04ea0e4c6bd42758076145c6bb42718ab6082486090bf06e6004418f831d21ba09d4138864b0d0a1e728fcc71d217e4054860800901b147de292854aa3eb183c30184a6a3bb47746df51f3802a033c06687a58c3a3fb2392c7250f4947c6673868aa3df1f6c8f6c66f0fbd15d62ba86030ae147ae8f5839f072a3e5a8f5cf93072e3e7a8f4d1e9073a0e447cb51e99f160e5c7c74c5d821231728f3c0190b5a16ac1ad4861810a00648f047f18fe2200c0ad8860a3cb056488451e382b614fa62ec06118ba02fa8f0c5ad0791477e2d58548a103087c18944ed89da448a7edc639057a40f27e6c5b30cc93ac62438eb099b30c5c66c4f5f9df2067c7964ad395a609320bec189031a375206ec17d210203727aecfcd1eba3d4c2aa8f5e9f9b3f6c7e585571f993f6e2ac855b1fb547760c48dd6a39b47341ae51db87d219928ecc7d3239a1f428ebc1951b3d364e6c881951b253b760cd81ad1db93a2e0ee822489df13bc3324d6b9d1635ac0cd8e7ca3ab1f4c3e0836b0f95474e10f8166a3a3064c0c68f088f771ef415387baa39f16cc2a851cd808200fc8e5c5250ae50bae08c82eaa393048c24980e6a38f0c5c1c6836c9dcb033c06584f908ed1d7e77281931dc51cb604085d68b93052c0c043c3878617243af872ca38b02c411d80caa22b0c8c010470b821e42c236cc0990099084e02c859f027a084c0de86d9218e1c2c89882190b91084e10a8213222a17228e1c4c519e23f8a8e0ccdd015e04128dfc7830b4546f63c18756a3771df43744e7781ce0a82299c6e90de61a143d385330c9539d645e8889017a24da730ce751cee121c73051b9807a02228dbc5210a462dba8dac6590cc946ce22191b18c7e18523d7c7af076d46be31c9038a35b0cf4232873f0e861dac379853d0be209428d5c33d22c7148429b45eb8bd617b48b150978896139c84b84aaa3530cec2c785368837173c20d51a78a4a15228d2c3d523471cd43b65071a0e215228d0c63f0941467e11e80c704c946763be85a2a33716ec29185a2a33316d403381f2a32f0d2401051959f2237941c88f98a32736cc79b83911e71464615781771e81463e290853920d341a43b7515382ae14fa264c4c922a5463631a903ca317131c8a9518985fe0c3a3c8c791230f1d0422e51858e821e428c1c5ab0cc9)) (q (ReplayFast.packedGroup 6 0x238446382a912ed20ce0a381c087bf3d7c0c983de8f9702d483b47c78f8e25e40ac89808f8f05540ab898e842713d49054171815a0a0407240858a3e432c2df90c4800700f41098003010a05c41ca83971dad05c601e803b1b1602461c98d8c810b000c109838b010a0e441cb80910a3200f401d87930cca485c7674091807a3c7c6354085807a00ec001879304262fe43da838b242e361200cc4f708f9000e04887c704260e5c1c8801902e2029c1c5803f0a2e146477680930f963d2c0c9800301091f2e109817109121f2c26391ee904b17f42fb84aa8f8f00640b88213007647b43ed84c70f96145c2448df1071e381a018c43b08b900660b8803104260e2c00c91ef0c9a131c26691cd23a911c601484708f8b138c07f47b7822e025c38d46d782ca153a33ec1bb0dae453a042c117014e19f485486c5026204247294003822e024c001807d010a19f485486c5026204d40c68107060201ac0348429045a33cc14f8f0a8cfb1a9c7df464f80aa016471d417182e2084c1cb8391072a3ef410981710c9e19f41c583950722487400192171ff519f61098397072a3f5a327c4fd091233c43e5417182e2084c243838b008200f43e584a3240a4824042cf1f010905ce307857282e300ec60d8bfd04260e2c0428ea0806300ec018821323f600ec018838b1796302c042d2170b2a1992018c045008247a41c58213072e021403e8041007e00648f58f4103263dcc0188f9d07ba10d487585e30aea4752018c213072e024401f8f41007a3b0c0538025006201641fd831b02e21acc7748709022e193c0ba90c082e300f4761803f1e8200c433e817302e21b9c08b8ee88f6b146433246a7823e122406c468187ba3fcc80b835884e30e7468e421384e2084c340469589ea1992340c03f00823b840cd8eee8427084c08b803d0082046c7688c6d012200ec5fb80bb07163fec28a86a70d2a044c3db464fa152029c38481730d010f7e0c68f0c842709c404887b50d8a1f141ef8093004a010401d8bf7071600fc01e864f1d723334053879904263d42327c3df008200ec5fb80bb0716021403e8193031a1f1c10987b7104a13d4327482580fa010486f842907da08a466942138a32084a3e3c041002e337c65447c5812202ec66e86a70f6d1ed6138809302621a9e0418107002a0104048827107be03fc274810907161a9c90b8e4f073a395a353c041187e3f1a1efc107008200ec5fb838b010601f400a806b09e60fb407f83df1a3a084a1efc07d00d60f84279804100762fdc1cd83df0bfa34b428b84e687bf01f403584f30716084a138c04100762fdc048838b007a30546c380a707be1a9c6fb8d97022e036485486c50a321ed404782708f6b146401d8041007a361c08b8c1517ee04c408482708d53042435447b380ae04f433e46a9811e0182353c6a7008200f42568083002a1f2c251850501fd1a9e3538457008200ec22d8ded071600641ac84fb1ea6010401d8c151f751a9e01d804101761a9c3548d61182a2fdc03e87b300d601a42da83ef87de19923d9c4ad01761f1c3e584f91a911aa6014803b008200f46c380a70106005407f8107017e1aa435880d9022e365a353c4ad008200f480b88410a0a128a2cac01909e2481a238c10918d10f7e04880bb07be00ec0208dfb1bbe47b43ed864d099a11c421487d90b02162c8ec44718f8e0e2c020803b00321f141ac83391bd90f7e01d8041007a361c6fb8485096612bc6fc87db0f8e145481c860508f10c7e014808f18b909d6307847c840318fc16340918f6a3a5c020803b0122365c01d8d9500760e3c6cc40918f6a3a5c020803b012247ec6ef40919b6e1ed474b831f04ea010401d84710a3202446f68dfb008200ec5fb838b040209c66b082138d2a1992100c03b00822fdc08d838b011e00b43328041007600c400b82010bca16bc2ef88611ba207046fe8df503f6371c202855704250806042807d008200ec0188017086a0f442da83df038237d46e383fd0402018c0e682291ba1024618f8e970f6a146413a8db7008200fc4128091099a12fc1388d850ab2122442688530aea16542ef885084e30e2c18f87b508e2146413a9091104a1a5408d803d007636346b1808f04e11a56042807d07e2193e907843481233a5c3da803b012235c41c78d7a812336dc3da8e9700760054067825d01220e3c0c78da281231ed413a803d007602442448d8c81233a5c3da803b1be60e2c18f8e970f6a09d46db864f09a6005406782590a322094200811b010601f400b83170d2a10a42da83f107be1ecc0e08cbb020a0b6c4198091061608aa048c03b0062212c3538091011e3572425c1fb1c0520ce200808500761c841b985530ab6175470446958716021403e84350b561a52412d0910f6a11c4332469587162092238c03b002a187430d80cf17e909c602a831f1d2e1ed413a84890c9e10046db84ad007600c46108d7b0d4611c43328695097e214c1388e090bbe19d44284695807637cc01684fd0716005426980cf019a3e2c12e81070a9a209403e803b00620f4421485b507be01841148e010d2a375c0fd914c8c9f00ec00a8617098e13346bd8df30d462104066833d067213d4425864f1065380e1008dc29b0b00f401d8d85071e36326dbc7b51d2e010401f803b1b7236dc1c78dbe8f6b010401f8e031d3e) (q (ReplayFast.packedGroup 6 0x3f7423b8479064603140104f8b804220fe065883e9ec7021c17e4f5f8f021d2c8b14f53815e032a7a8c82d101e0a940014b059ea219cc3378b049ea32c1c33b8bd097572eac338866f17512eae5d586751759287e7a88673143d3d4657b867717593d2e04380e49e93433433991049e5f3cbc415c67710553cbe53b867314713a860438ea09e3f00740674f0f8f0633d2785c44d00413c0e2798c1e9df7131c770c63709413b763a0876c9da30cc41918548829f053c0a0854a9d43071c00f83ce9d3f183c30184a09d2f0d4c8d34e5d824602d407f4e598f3e1bac39d824f0be6117a726c0a30459391631a856c9c7f16f42e18b4a973f16f42e18b9e9c7702f44494e2f889e1852701c43b19da40ec22e4dfd8cde26826fcc44f01c23fc26f7c0bd10f937262fb86649b4f08740fb4af39b4e2bdc3388af29b4f19cc33c8baa8abb0dac2ae4b51867a40b258acb150ce644325a4cb4916a12c5688c8b149aab0a948bd4d4f855245ea68ac6f322f5341668286710cde2faa682d10b17dd33963b4878099ab19bc33a8a7490cf219c338867514ed32fe47e836b1205313674c846495eb162c8d54a1f8cde2bd2433ca750cde29ca42fc4391a9e1e0242ec66f118d20e63108627146120ae3378a3a87870ffc1e148138086355203bc08f00ed02162bc808488e3023c23848018cbe45723afcedd0ebd1fbe2c291908fd7024c098478d823e1e323d9c19723a100de01b87b2863b37bc18e47e98c3646ca1e2c3fb07891e3e102878e8fcf13c48c04149829237e23e2c1270f891aa601486a88fc704a462647d7816a47223d6c0b5197d1c2604e87ac8dc300d438446bb8136287a080c6570cb2040c00e8101010e0f3c09280488bbb08e416d44e1824e13822b8c5af0b5a15c4040806c8ae316bc2d683cb01ee01c2086c5dd0fce016402a80570ae21b84400810d1cb238fc35d87d70fde20e4381864f10260b64726866910e11f5e02a805700b238fc3f485b303ca217c7188cff0f0a1cd41ec85351cb51aee400810d00aa01642d785ab0fce1aec0b68e308d7716ac2d787ea821b1f9c2ee87e907a2198c3eb882b0fde20e435d87030c9e204c08687e301ee211620383ca821b015408680bd01762114203885987960f24222883f864611f2415c82b1002015402b87e70bba1f5c2d5816d0fd638ba415c7e70bba1f5c37087e907a2016402a80571066177c20383d707921cbc19485750efa1f5429185a890031f9c2ee809d0fd20f443eb806c8fdb101c1e447eb82b205543f547d78dc21fa402c80550b6616bc42f880119fd1b863f4805900aa015c43387ed0b5621740ad86e103b1193e02b8d048b4f070400f83c88ae31f5c3f385dd09fa1fa441585a70b5620fc2b8816d00b2015c02a8e3f0fd20f44872805700b23c0c02a8e3f0fd213f441583d11ec6216404c864e90b3015402b805900da38fa327c19f1b9115c641f87e70bba1fa427e882b00b2015441985710382050442c809b1cb6193c0c78e3090b3016402a8ce5013221622b8c7e70fd2177427e882b106620fc2d385ab19aa15c40b68d148ae3015402c81271066193c2f08e5b1cba07042ab8017029e1f5404484150ae1345602a805919cb38c432781891c8933563f483d100d9216602c885919aa369c0c98f0e99ab06240c68dd290b33bec797819f1b7520fe3f387e907a220ee20884e30795169e3f484fd10560f443f785a70b6d20e602a80570cfe05540ec45a780b2015402b883910da20ec39787370efa1b8c2d385a903b216e428e852302a61f5431a90390a9a15b420a848f19c920ee02c805507ad20e633788709057198c02c80550b6616bc42f8cff0f0a1cd43ac83d909b60cd419f833b10b22114415844523011fb643385af0fd917763f385dd0ce221aa3fac15b03b117763f485dd00b2015c41c8cff1a761fd42d9886490731fa42ee87810e9619c43fa85b310ca14843fe45dd80b2015402b85dd0b4e200640087848bbb015402b88390bba075a41cc05900aa1b8637088018e6a0f5a3f4c05900ae20042d985ab0b6220e441d87e919aa34ec41f4cd580aa015c41bc7870dc63452400c80100aa015c41b85b50b5a1fac42f885d19aa345610a81d699ab016402b86db0efa34ec432480180aa015c4008cd51bfa16b443387ef19fe056c68a87869bfb335402a80570fd2056c41c81d91a8a33fa66ac5af0b6a20ea400c8011bfa16d466a88389003015402b815b03b21b7436d86ed0efa33fc40085f10a3e09343ea867505464634434480180ae01540ad81d910021b726fec7ed19ab33fc290878110031d2c3fe47ff847e0a623fec15922d51f9e3f38cd510011fee26084768fcf1ffc2d587fd19fe1e1439a805900aa16b43fd83d90b5e1f9c02b87870dc637f429a81d89bfb16bc3f385ab0ffa1ffc67f87810e9645d266ac671100d00162bf915880030014000800d19a937e613f81849beb04fc0c24df1a0fe011a2e8c4130ba137b67ce8fa30b3e3da26efc33f1051314e05e833f18a536de27884789b0b18bc312862b17d135c64af892d067e24f26b0c63f0c7a0e12678cb49169e16ec5a94b498b7e16f45a44cd38c7a14942b64c6d8b2e160c5a64c5d8b32165c5a24c3f876a1b625fcc09900d525e60a0816690a7049c85848518c2a1e5c426c52d0041212e1908c389083) (ReplayFast.packedGroup 6 0x1cde2d685ab16ee056c322833d085a2ca2322c0bd219a20a2127c10b0b5e16b407b85ab130225fc19f824f085a0d845bd897c89cb314c3b6424f930225fc19f8521021603dc4c5873701f6218432f83b9017a191433789e709ca2764127873107a9276605e85af13b1279e33786730b5a16ac2d789e3181a10b4256836101a6119474d873f0cce46fa322c97f0772042c4c0833f131602f42d785ad01ee1cdc07d85ab10c2197c4f389e509ca276c3228a29181a12b415381591899191605e86451a9e06d478786ee93cf16bc33b8a29181a12b42328c630e7d25fe4c0810b0b5e16b407b898b0b5625fc05e842d06c2279c069833d0b263a724c0c10b0b5e16ac45247378b5a103c1dc89810e6e0cfc1dc91a502b2377a127c6ed0e7a119423184ad0be63ff4151824e931f08fc87082ef0c720af441982988e6f16b42d789f313f245643c0874b085a1cdc4f349818b5a16ac2d789f1143a260450b80bd22b21e0439e866f143610b44f48339205a11942318a0b095a10dc770498b821616bc2d680f70b5615c4538898f146a0cfc52485ad0b5616bc216836113162dee0b687c71547164c78e4a498772042c2d785710b5616b407b8a71131e455c51ac5ad116d263e524898f00ba28d40b680d31cea383c71281a70342354470a82232005139631e865921c213940a68fbb004129c608585af1129295e11886310d09157629185c30ab9281669b854a938708c412649b799ca45624cfc63d0539266e41987fe821710a40854987938a095239bc57d23551b5e1ec91a30a79169e19f805d0d7d15de3c086ed04a50cc62689038821703dc32c86d7021626e433789b682171b5c0858ba70cb219bc2d38ba48217042c8ae86d70662103c0858659077215dc52b8737130e266c290899f02b6169c4e149c98dda09344e2c2a32079270e32c899f1386017487080f7154608c42748665138a168c3338071188527163c087870dda1b8c12681db054644024e1c5a716c1267e2d38a049337169c5cd49878cb2169c50f47378dae0ee4085840f066215dc32c85a7175915de32c8643143e19bc87084e914b2281c5ce8aa50cca14840ad82310c4e0aa42ff85f70bf6093416d86ef0dd20b743b587830dea09dc29c85a302de155c2dc857717451b5e07b86d70e6e2714337899f13851cde085915d02160cc407b86d70e6e19641dc899b130e27245388ab582b60cfc8d28dde94e3169c4df49c98b4e26c24e0c6670b4526764d986731339261e32c85a7130d266e07b8dfd0cde43844c489b31382266c0ad8231055241a46ef499384620aa41264737932a196433789928daf042c8ae810b06621cdc4e4865907721b5c5388ab500ba2dec2d38bd896f70cfc35f4ab58cb2169c5104a71933e2dfa36bc0bd0c8619bc7a48b8117b6438419f86d6939329c4337899f14dd1cde085915d09d2042c198910b1a361cdc1dc8ab5017a19645bd805d13921afc19c8c1f21d710b45a24adf885a2b7a5bdc331081e19641dc916b0a42056c87590e1236a307c2fb85fb153608c412986ef0f0645642d1910d16f543ae32c8c1f21d545ae32c8c1f16e9346e27487370772042c198910b156a346c02e89c90d7e0ce4862c42d168d346e5c3861723691cde274810b0662442c1dc8ab51a3602f432c8737218a0cfc8b590e1183e27664ec8231054e093c63186eea2d719cc0858659183e278a862c659183e286a39bc10b0cb2307c51446bf87b21cdc35f8d189a37267c4fb4ab5817a19dc3378645218a017455a89c982b60cfc4e44ab5817a2c348708ab51a9e346c37850c595da2ddc870852102b64314377876b0b2214e2322c66f0cee02f44f28a1d13f24384290833f13b6353c37786f10ed61d04322510b8216442c8aec7ed0613007c18451598a46170c2d1510b89d2442c08586590772307c5338a4b139e455e19f805d07b21cc43a5914f82ae377a51aca350ce629a28a6c05d07b144660518224a21b16e42b6510b82160ee488585210cde2744526805d067e0f64398874b235210b4521510b8cde29a24dbc5a7136d295e4cf8a56a20b19bc5d350238cde29624c9c5a713251b5e51186d700ba408c37746d794461b5c55c50c593f22a7436bc15b0462094a2d3c4e9183d0cc608584070b4d0c2619883230dad042e32c810b09be307a085c42901ee042c1849105143d0c2621480f702160c248828f48861303dc1844b0ba2fa094a184d1051e5e431430c8b0b017a0c246fec6771bf92c2e88690eb223219cc8858b0aa233442c5f0510d8cee19bc5768b0d22170cfc0ac8ddf219b1db43b786f30e8243341295105843e33d40f950cd8be6118a67ac09d00d5314e3a084649393377c8d183d88217042c4cf8a1f05b23442085c10b133f185c862410b82161864862410b885203dc08584070792007419180d113922f645378b7f133e270a4e4c66f17b629c45c089c5133f314c862410b836a10a407b83b905b2344479790cd21d6042c184c9c90ce6267a085c10b161633d419f87850e6a0f52085c0bd0ce62f8467a833f0f021e1c376873d0d7e118c08585f30612093a875caeb0ce62e1a866c66f0cee3cbc57689a1161a0cfc05e852119ea1e043a5873d0c8b14dc3228464a18b13a48da4fd782b2432a7e3c33f20553eee32c823f223d103e194840f079134ce05e8d329f6f))))) (q (q (q (ReplayFast.packedGroup 6 0x2f320edd06903b54766151825ea3ab18d41984b078cb213d48668b07084a47548ec893b0876246419e845d0e721d4426c84ff0ce22f028ecc425174e288c5f68b5308760cf42c5845d0e7e1dac8a951d5960e13d42128659219a476433891d4a3d715f44b351e9883a14428eac93d0876475448d51d989ea109432c90cd128210ec8ec91d1123d458e290815b0462458a8eccb5723ab0cf42c98986a3a30cf42c58986960f196427a90cd01ee2c1a886c0810a212c1e4ab8b038ce2256a54aca950ce619e45e74a95960e2a3e3388b0293a70cf459347698a421d2c3b489d3152a443454751bd867a46f28e6c4d90eaa1cf4018833d1219472611891bf86762b9a8dec59322a52c8619f833d16413d467a8881e971710ec2208b8aa36f000c40b51b38856107404451ab89f211e28d2c5f314692b9e573824c9617056c5858828962f353c58b519da06e0c4a3c0c37d0ad9199e3aa87810b46199c26d49e793ce14e28c8c63b0c2a2136295884c8a67189c29949af935e00828c3c35b230b007c0b350eb85622c7a376c74b0dda095412680bb0be243ac23e4f5f90520ef43b2875109b52d7e2608d488f3b03cc3ce44e5867e13946ef49ad889a447a3ced0e105de0ae441989ad0c7e2d7a3c8cf5f218919f60fc867c8a6708c415486850f2214cc3ce824d0a6a192a569c23105522b4a35fc5ad0d7d45ae11889f922d62da28c1c15b22ad2be676e8dde95cf45f441449df9dba20a21eacd0f07a925fe5738af913be0cfc21c897f1bbd46068c28462935b08fc4d687fea2d71104319815b15a5458e342876522e5458619e87908ed308c43198768936718dc27c84430986285c23c835b018a0c844d98c85094d457631b82bf2079455e0ac89d0a22713ec866510d82b60cec414510b8c72440615d903ca1db13e450b50eb866a14f2592c2b1164943362d68c1ea18b14842d250698dc61dba819c15b231d404e29186310b763fae0bb855e9e97006c0674f0fa37a168a3d5c0410f55115600f84549df7118c76e91629dc30ef41ea4ed182b6270a74dc4c31819380e1de833f1c053a5e3cb835a89930b0426449df82ae277a73bcedd0a7d18be31784390f212a5e32c8a969ca311347f74d4f88220f2a69bc44d0c29346e5538a090e3f08c40aa871e9a2b0a0c16d4ce5827e15ca631c4110791314e19c902c988714942a64bad8b5647da5d2c5ab0aa12e5e21d8fe496ff007c1ac4b7b8c3214948894b77a0421282545c2310c4e09da156ca8b116222cc15688c496df000c3e047f980061fe2584c24705b52b7e48f866f12392a2e56f8b0915152d9e31086270c462ada5afc2ef01de039c14b4a3b856e28ea123c245048e0082592c2a711952c8e0408228962f40841e58f4b09552c2615982a511bd2a2e1538a8a95d325241de892295bf0aa415988ca95bb43b41fb4ab58582194a54bc2db20661852355c0bf0d5604c2548c61923052a361ab8a7186460f2252ac5ab183d2926177823f1ced28d60aa824c942f110c2618476941715cc2b78417070128062d88e9693e718642d886be90a31964010824510a1266e87082ef133527a619183cc9367110c4d949e78bda41a24ecc5af236927062038ed1079126de8be90ca936b0ac458b49b389863b82085c10b0b3926c600e80ca935f18f42968614935b20cc16d49a38c3616b427b91b4931b1bb43a58253131a14f24cecfeb0c9520fe576805d13c9042e08580f7088a13ac07d8429107d265e31d8614907f101c41f83c8931b0cd405d847c8ec71e043b1855e861316ac184498b8ed600124c3c97f22c5260619e91ab12ff461c3b6497d867e1912430c43917651dee303903c8e6f0cfc19e8b248e3f0a9c12646bf8cb23fb22cec4070b39169e19f90128b3b10a41e5457181020892085c42902162112127c5f70bf615b2085c24f021616b42d585710b5e03dc2ce85a714022d7c4da8b9700ba10b41b08b3101a62c2419d8e1a8b4f03dc12788830b3a042c12783b90b4e148435f815b0e3e017436b833b085a243a38fc5ad12411afe2d7889e8b4f16ac49b459d821616bc2d680f7049e16ac2b883b9139a291452a898d14b2294c02e8521085a0d8451e833b07b23944397866723390cde07284aa849f042c1dc80f7049e22342d688c1066e16742d3892a8b3b16b42d58b7100ba1afc19c842d16810cde2d788a8849f0ee44c5824f0e6e2ad408580f70b560cdc4444577a2c2119219bc7371316093c08585af0b5a03dc20785ab0ae217641dc80bd00ba1afc19b833910c219cc3378adf12fa263c2bb855301a638747118e2508020dbc2ce877b0e3d15de0aa85ab085a2cfc2bb8a9092fb16ac87548618e6e0ee4085898b049e017435f83390b56431239bc24f1316042c2d785ad01ee103c2d58737135e26cc290815b133a19bc4d8842d131e268c4cb833d046218b441487650d0a10dc21c8efb13591cde4c5824f021616bc2d680f70b560ee405e873710c214840ad8645067a25fc4be8635130e05b437780d30f06270473c497d8cde25f24bfc6730b5a16bc4bf8981131e10b45468b230aef08c42bb9158930316b42168adc92ff19bc2d6897d885a2c9a430c0bd081e0ee4339866f15d22dd44c78a97046218b4430897d181a18d4256903d08be0a8c68a874292fb46dc4db8b6e90c310dc21c8efb16cd) (ReplayFast.packedGroup 6 0x199e48e84af1299163e81385dc80f713d432c807b0c3620b439c86650cce1a7c2db86ed0b1e438417780f3036a20cc0778311061e292410682a30c0a1fe436e87f18cde22ba376c65909ea186c3328443097e10b423b8423086603bc8f380888b1f03dc42e8ab109960ad433786ed17022ae45118b53067608c40ad858f0ed3487c12646ed8a421bb454e8aab133a2a4a376c5210c4e08c43768a150fe228443b487648ddb08c4313852102b640cc569858f166e110459e469f80f6186c39c86bf0d3e0bbc188842b04511a7e03d861b01ee285c25f86bf0cce20b434f86ec8f3b19bc470469f8c863414290866f0d3e41543ce867515751e760ad862715a619d42208bc48ddb1afc66a46678cb213d403d861b0e7219943fc89f90b6e199c1778a3e8dbb056c37686dd03a5199e39c865909ea01ec30d86650ff227e42db86670a3610b464180ef062603dc1518ab119f226cc3ce46678996133450980f70ccd284e15388de8ccf25bc2908a1314422474456815b147a08c454d83bd067614f43a58666947b056c573833b125d28865148abd16b228845c34a1396d6284c5578b3b1443056c8e449f9942e132c26689f905de03bc18782a30f3a46ca4fcca17099a25bc266861b0d7e27e483482a7157927e626684cb0c361afc4ef906914522fc455e858b14b51fe632c84f500f6186c39c8665105a27e42db84f50cb210b42118433190603bc18982a30ff202224fcc9f9142f196427a861b0cca0fac0778477088a110c50b49f98c361afc266886693ef13d451e49ef894e321425047398e72268e337867712152676312858f133a46a24bfc6210c4e2aea3f8c9f9235227ba39cc82d00f6186c27a897f13461afc39c8613045e181c122823f08f211dc05d8335156a05ac16282ad1e2e1fc44fb8fb71f3603dc5318a2102b629ba531c3bd14c62c2c509473980f6186c4d186bf12fe13d432c8aeb088611dc39c863f0f2e10b41ad4739905a196403d861b13461afc57584f512fe110c23b8aef085a146c39c80ef19f12bbe1df86371d2d2bae4d180f712fe2ac627a851b01de108c28849a3934644ea50bd1e91495268e27a8659183e16dc03d89a307d6285a4d1c4f50cb2307c4bf85b7131f292c07b80ef23d125fe416807b097e133430d8ab10d7e03dc7a48f2f131e03bc26589a321d62c14339897e93471e74530498f9346056c4c74ae180fe0bf2558c07b099a44ea525c4f50a3527de4fb815b14952996190838494c3108c67b4a518a42168a51ccda11dee064c78449a382b228e2416c07b0c3613d432c80c92246044c4168a4f0b6d20b64d1882c92ff2bf45758b1f15c213fc4bf482d89ea421c08945338192186c27a86590cca16dc29982390192098426682c88f3b000c416453387d611fa03dc53300f619bc4b8453395de01ec3378a510a661e74530453395f603dc58385331562380c2148a9c8a672994701843b0a6610a45264a65942a29940ad82a904622b9c19e842d16792c1e52c8aa5140e0aa411890330b1e2e4a57dc61d0d7e250407b920512b52bc63cf864a95df01ec551c675154319bc4ba4a9f887610e45d84a6181e613d417783110446033c089842900d9294603d86431e9201ec33b8a5100f6298407b84290c8619bc5828e0315d929ce1bd84c5076d298603d8643143d14ce290853294b708c48194a51963a01ea4e9c33f13a5293e27a8a4587e2199251fcc8306212826160903c90df181c81c476988821a1203dc07b0e9e25bc504807b10de1d3c3b48a3f1c0627dc593833d02ae00c251fc07b0e9e03dc4ac476980f621bc3a780f7141210b43b48bcd1c0619c45c14a3d8b6e1992504c07b0e9e24fa437c07b0e9e25bc43780f713f610a421289cd0876277c19e91d1006227f6512815b14e527ee2148baa90df187435f886f01de46ca4efcb590ce22d524e6cbcd17a1263e3398a28930f2d643398ae08063277c01848038582462a39ccf51100501ee583807b0e7203dc4b7892f1c060cfc509914f17651da65e88e03170d1ce6583893f00f713d432c8c1f0b6e01ec4c780f715de05b42168361130e1da421d89cd0e6e25c401887390ea2136427f8948939b10b42908e03139a248c21d84ff239927365268a9d054e45aa3b4c93b0ed22d6c4fd8a4f153e2bc459547698882282427f844113fa13643aa874b0ed220a40ab89cc9413281c59a8a59154a164c319916293fb11044fe84ff09b21d543b48a45067628f24fecb3506762d8a4c3c9fd1642261c5308b3902b22a8a4c3c98714122d9452d815b1bbe45f468d4987964210e422e89870e7e1dac41481590b2628fa4fecb5d171e27f45288aa1165a2bc60ad8231054e46fa577c07b09ea196460f85b70c2e0afc641831292ff0cec7af407b92fe03dc27a8659183e16dc216807b12761cdc01887390ea22bbc5e1867315f52bbe220911d09b12b9631c833092ff03dc27a8659183e16dc5b4897f085a2bc45778e030ce62b92577c67315dd2bc627f844115e2380c8e64af18ce623ea4bfcaf10ce625fa578c67315e12da607b8b6d176a2e347018b68976b13d432c8c1f0b6e11045da92059c0624c25daca0716c6055c7f287550e9620a419d8b93885a2cd25b6cb6d176a28545c9833f229f10e422e873f0ed6453a583cb0723f710a48f9c97720d319c44b94bcd8ce2)) (q (ReplayFast.packedGroup 6 0x27ea6a0c5b11a8142262d99088a13713ac84d4b5d8cb22d72879d021009143c600f91408dcf00d437350eb806a47e2867c117043542f610e8088a10740a4066506d8ece14fa834c4cb0a35415622084d89b4f01946d3504f810e174a819c31d24193ede07084a7136a12927cdc0e105392c1655e8b04813302640364f698a4e0d3c2a44b37966e15427b2c4b51221159e2b386149e5f10ec2314b3985c22322569c12d05f52ad631e8572806f00dc5698ab502c62ce47974f5f888a11240824bb3879a012255acbb3147a2ecc16585ab0c3213d40278ab49eb7044c7a8c0af019d3cbe2d5814f83ea053c75f4f178a522ed2079c0f30041361622683329a6f18fc69b499d9b0a2672782cf231c0a06347ad4ebf838e07d274bc04f17f9394615788ca9c8f08dc88f41d38372074a720cf191c96073c7b44ad38b562b4c7ca861909ea00dc53b8b870d292b4e2148ad28b4b06e458391bb0b492b4e56985ab0c32195c34a4e33a1e62c02569c5ab1766211430c8a770d2a01248468ad29c5f1bcc3d3864a9c070d3c223847c9bbf18ec7174dcf9b9e3d9472381cf1e21373e6e781cb03a239026e7ce33039a3c1268dcb0121e6012203ec07d0449331e22591b098db441c332430986120f225e8c12301cd2f3682e8358977f1cb41124bb58b56152a5d9c0370b56186427a869502262ecc87b8d10976718643328609236a2e1c2a7811316ba43dc878830e972719bc5b64b91828605925c7c23904c12e3609281049717006c0b24b87a122044c5ae80af21ee44540244b6d856a231a5b5c3cd0a4e0c8c2a746bb80121b2a10dc0a701b103b610f81f6806f03b401b86bb09ea086c0b18a9a8d7716ac30c84f901921994305860d08fa09941ab86ba843716ac30c8665043618348ec46bb82c6421a01bcb3901da1b642d58619006e13e433286090cae2dac8fb854f1a82211402486bb06162c0487981f10cf63fdc53e46bba1021aec0364b6b81da18642d5803709f2199436c8b6b16da03b430c85ab09f2199430486010c160c2c685810f0b5611f48bc834f14162e0e2f384230bad2db6840831302ca04fc85e883096d718642d584f90cca42f40244b698c3219945b2c6090a9500de01b82a301da420454d403781da16ac01b821b09f62e9459bc3590a4e152a372c21f038e07c210dc5ab0db2186433286091796153c841804906162c048418049210a40a403390f2806f03b436c84f50436043c01b41bd8b3e06f210dcb370f4100de89983010b56176430c86650cae2fcc5e58ac30e0e00bc5ae81650392019c10f8845160201245fd81f91a160c6454390cf210a086c05280370dc92d7600f801b0cae0414842808716b731140244b59853a0a6409480e6969718641598619160a3942076cb3901da2a6a59dc07f22192a6e2149086936b10541c146c99c0a3dfc0c98f5a856708dc8d840ed81da3e5436c85ab0c32072403382b309ea1a5430486570a9e0f340f181e715362fec0248ac31602300c17c906d03f232542cf8269150e2fdc09e878f0d9206f2430cb8b10c22e42159c06701da3e5436c85ab0c32149c2a7816303c613d434a865715860b2c5e582b3108a2a6c5fd8c030b3e19bc4da4b398b56186453bc6590d2903b62d5861914ee47dc27a87a100ca057c14f8b3721221bf41a7802101da022259bd0830c32019c14f9029165b42140244b219fde2bcc5904b2b8c7a2af430a4b218186098258fc2e114f12c660128046958f167c1e14a6f8b0a2d3a51ccac703722c623d9c7b3147126d64da8a6e963b05540d84b0782aa442253bca770f412c1631f8e2e95fb152c308825e95f7152c30885270a52099457ac0c300412bce11d823d00412ae61a78ab8957b09045794a9b957a1992546c0870705125624a848d0c2928f6159866f14791ece54d87b294ef29dc841840715192bce121802095df36342448dfa95d73afc2448f7c94ef18642d58a7703ce2b4e34a85e7157b413c0244ab981922aba55acbcb0cc929de0338a769563099c132823705912abe8cf82650476008254dc19f031236ca53dc0c904cd29de2d586190a9618242938ca706b1298e6f18f7303263d0252dc63f089e090c30a4a3b89f23f7401080c508f10ace48582b321d629da159c2b31475292617082e514f528fe16f88f48f673cac3d98dce800300e40004a3d918a0ac44844a2192120aac46f4a1781c63fc20d4c1a9035e06ac0cc8db0942b13d460f49fd816202cc30a498f931e3cac0cd8dce93f713ec66349f998da2d2c2c28b54939b022403291c09367143407184aa933b188c5df498f832a06b46d9482f9282247c257894e8dbb23ec47b84af11f914ce03d8533095a10a450b86dd096a1d564a0867112791b7607786dc8ddb08a418846dd884a19bc41791b28a6701ec21486dd0a661bb4682453389ea01ec256851b0dba10a427e8425142e14cc37680f713f6273421d89df09b20cf43aa874b15ea27f4414453380f614cc36e842922ba47ca483c67112ed14ce2148532905b20b433c867312e920b64838671121514ce89d807b095a46bc29946678cce24fa299c4290a65200e44f84b511351fe625a89328e732284259889a8a6744ec299807b10061b76256898e8a6701ec29984250dba44ec03d86ed895a459236ecaf30d3e12bc4a7867311f91a7e48d8671123d) (q (ReplayFast.packedGroup 6 0x42a434780ab09e202a4239851b081611b47fa861b08ae48ac0bd8041064240647fb884b0902143428284b71b16045c06c80a503772144082417b82f604f427880a908e6146c20587c1024e19d467b891a82f7023c1808091026e1b14347922b027a04cc39390bf0d8202ac05484731fea015422b84bd1b1637dc6ff803506360fec0e2836f0aa6247482188cd02f6061c6de413d82660c04048808f026e1b1434780ab015211cc7fa838b06aa0e949158301026e1b1439384f1085a42fc28d8127027a1f647f1413d88ae0e2c09e81bb0fa23f8a0e2cd8b1bee37fc08b83fb0d9506ee2c48579097a37dc9168dfe827b363470292351bf504ce1ee8a70825f27f406540f3a022338a055c4f1015211cc28d846d1fea186c079812f025602b464280e7051a1414055412f89e211cc28d812b007a04ba015c02b077647fc02f412f89e211cc28d869d062503ce32c86571fe601243f1913710620c4a060c14d038902ae01e906f01fe438411f814d0f2e03ca054c08f0122016c66e80ab0052115c180813322f2221409b88910d8a1b0c35690c9017e030402f80a9027a132c097887e8267133409e412f896618942cd82b50c96411c51a40ab80b633748bc81bb01562f4414a40ab811e3fd4048805b19ba12e405584f1004606ec28d84cb099a26a48bc884b060204bc01980550c3604cc36186c12192017c33a89a708462f443838e691cce10048f786cb041e398a0ddc517027904be08b812e815745e42808517015606ec6b983a510fd14068bc84f10a3635e4265884b134a35cc2448bd11ac912e60478ff500b633748bc809106022f4409e84cd0a2e12e414a81330a021b046b28d790eb6100424485030cde26f2280c4b9110a0e5c5e8838b10960f161e28e6a89732f441c5884b1cce2214448859b07890d9e3378892837735dc6b28487110902ae8bc84f10a2e04ac23c844901cd02460838091027a06ec593809122f23fd465984f10c3612b4266851702122f4405582958236045c73440ab97a20e2c42581070202042405582951cd21004733429587160fe48f7884b02120a544a6859b1d5e1004751429586ce0f140d68e8881572f441c5884b01560a541e28397035a48dc1858e88878b3abc2448ea281572f441c5884b05ba0c040558295a436399a055c033011e015409a894d0d8a1b0485486cb01b2036c2cd81750156189c157864b22aa09da0ddcb27071602448bc884b011e3fd4659810702120c046b98bd1024a359408b813d0a2e35e42008489026a1b1436090a90eb6036428080a509aa03fa09ec4f1245102466598ff5020e0404593838b060213c430d845708e6146c205812d23de48f416691b505de0c4c1f59217226e02bc8a480ff190233e43e284d51976212c75e813d037602446c341bb811e0c0490186c50d8642fc39390c70e5206ec6e98dc31ba20fec18d83c5090e0dcc6ec8553052906ee25c84871b8e07340fc91210376369409c854719c512e625c866f0cea2f1209ec08f1b1637dc6ff8dd51b9600d408b83fb039a19f409c813d030236f275ed137011e3dec09a811724823af40d68ed6a4830e7c1ca8ed29ef7016c361872907163304920854724863dec1cf8f7d033e3c827bdcfc9035a3dea921c395072e3f447b783c51fb149061ad85b7003e338c0f7523d89e211cc28d810710a548de6b98e91035e3a8a659c10702022c9c1c584f10c3648dc28d8467062219948f783eb010e101c2738cb301fe006c00e80b706b60b6c2d981c0a46f186c2788b270716041c080840b23de0c42918c9b106b547be33283eb24812c9e08384f10c362c9c239851b2462196c91b91ef0622320c0518127216217740f08228a3df2c9c91b923107d6196c27884730a36102c30d91ef2476490491e8312a483320c91fc0a3086948f615f891ca47719bc48f51ef89e22c9c239851b025a48dc2058107085e42c464091ef24730afc7fe5237964e041c7a95235890e12da919c3a5109548c62788b2708e6146c083861b236a214a916c31b07f60dba915c023008d2c9e0848ff509e2186c3838665245636dc26583eb164e48b42d7913ca45f01fc0438434a45b243402e889aa457041c278846709c2146a593c10709e22c9c26692298a36138423c5227890e2442538c40714e12c9e4ef85af0b5a27b402e8b26a44b01744565223a44203f2168c23505a103ae09580eaa44300741ad5219803e007490c521d912219d4447521984921e5a7a2cf451e7209cc7c24f4584de09b47a24caf814232ba907c14703012f4605a8bd0a41b028c0255209834e35a2631c32318c5481e2d781f0a40b02b407451f98a0e101c27351e9817a45ea4f3c5e913cd1dee3bd825ea3cf14ac1be8572a3b3032482251cd8c26181c2524e478c3a391a8e4cfdd08ed471e22784a6a37f0ae4822514185723242806c5210ed61e0c8a0853889db195c2764b77a01a2dda8ddc55b0aae3e5a8d8c14b030946be08f8485043546a620091c6a2d7028401d812d0b8d38ae1fd831b06d938a608d87ea9be302d43e24c1d823e30726a9ce2b1aa6066c71447238e761c8a370c0930dc200946f851638e3a405406c412f812604bc84f8046a2bb08cc342514f846a0b7c13b5141a18a054c0da81f0a26716bc10f85e6a21b186c30a846904c9441e2b48182810b18a404249fb80ce) (ReplayFast.packedGroup 6 0x36fe30b861d043e0b2c6df839d043e185c30e8a3d1a1136fe10f8d931b5f185c30e82cb147a302a6d0c3e1081d31ae30b861d05860ab46844801803e2002533c6190c36366c635405f8716017c4dfcb951a4d017e1c581c900be36840f38b950d67069c652405f873e1acc86486190c2e186c30e808d0046017c08381af0b26166c0d38a67173626fc6264da18c32186c61e8d9b88520d826c9c38b044201326aec71b21d60046008836c834b069478c8f41031a378a0d2c1a50336063c6d041a59dee069c6d941a383463bfc0d78d9a8347068c0d28dbe94c7049416d413d827a298c6ae81951ab1298e0cd81ad1c6d04f6724813d1ac5263e0d4898f14c52ce659c88ca8ebf1d7c6c98d989b2338ec4634d8f995e2692697c18f033636b226bc4d71db2066c6c744d7834e063c6c8443b887634bc26b4d6b9ad636bc6bd81931d0d36c605b80fc9b5f374c0ca8d68934b26946d88dc71b5d3af633988928dbb20bc33986dc963f0b9458f4ad195a22aac16f8afe9b6326940d081a7031e36c2757c91f1d1319cc47b4e7da0e20d82734c01f06b9399e22189969cc70e942a44dff86aa16226fbc4cb1b6d37561de8f0f09ad374e0cd81ad1cf9372e2da8fec9b8f066c0d681a71de92c1e16782dd061d1a5e583869703a5367e2f18cd29ab7356c6cf8d57039635726cfc1cd039e367a6e1c5250c6a15cc82f91f69b5f475c6cd4d9d9b5e167c6e04d8d88e60d726adcd5b1b3a07446e14a058b6228126c5c60704bd361e00f801d049135de2d885489acb16bc60f427589ee0d5c13a8d40961335940df8b089acb03ec0104cf783ea33ae04d806a998319bc5214cb3a04a0c4a5d0c67312ed2e6645888d1017a21e2421c13f220d1de61ed91a30a7d1a262f8824c89b31a243bc44598e2e1d221b3c61706ce253425686170fb6198426c89731732116226cc617120d11663308cf90a350d9e30e885d06ce186c337894086cf0d9c7b28675085a252a1b3c4b5247602f41b384ad1086116c5d0850509fa116405d866f12b6198421281131262016c1ed8d0f09b12e862fb85fd1742128264ecc9d1c55329e1f0809d080e10d2633c8c30ce2231a627d0c90d512f561db8ba9813a0fb40354ba1874a349a4dfc6190c2e187453380bd137d2e66286851a972b186430d879a965f142c8e14847918a056c4b048439086186430b894d0b222512421c4ad0c2e210c2bf85910b2616344238b2f12e617dc2fd837b0ada17f42508419094e04ac21891b8965f185c4b448478c2e2472421c4ad1086186430b8847096a2582423c6190c2e258430c8847122a161430c837b12b9211e30c89150bfa17dc25684a1094e04ac217840b2371210e30c85fb0bee185c30d85fd108e2e6c42185850b36165c5ca8b2f17aa313c5cc48478bf617dc30b861b0bfa15fc2c885930b1a2e844238b3317520dec627c4a70ada12840958419086202225eac6190c362cbc1bd8b94967722ec44280bd12652c9e31e82a0963b08cc0dc82d2961f18c47f54b059e823b0c1398f8891df23bc58e4ac5815e1f12558c61b194d2a260ac82a70462463a538c48f180928d614185c8945b007c0c049e18b66058c8fb49d58b66152a4e5c4f706ae11da4decb05004126a60bb823504ed269e4f08b0f03722b124d2c9a523ba36aa4d2c9a50326063478949a59dfe067c799498995620b2a4c1c0331305261632d81f11a35260e01a80391b0d214e09f8ce290a3186c32b84eb0cc91aae05381170d551fee27484f501fd1f8e27c91c88fa32d6c19180488e8b40ac21c87448eb70ba411a82ce8e5311048b446cb8b62154233ec4f908f9162622187fa8af319bc485450196262b141748a88897b18c40bb914e833b10241c34191833a12f40c88f7303123d0225ec4bd0342063c79544bd9e12065477b419d833a06ac0d281991de906760c8818b033a3cca0c8cf131dfe064478c44b989ee11fa1ddc33b0a6d0c6e2669038841f083c7ab8fc30ab63f52107c20f1e9e15547ac420f8ab2155c7e241bb841e06ea14ac295145a05544ea429582b2055c4e5420f8b0a16442cb8bd4837706ec5ee858317ad06ee2bf858d17c905ee2c98bdc826f023c08486a918ce04da09ec1931c79036612e83128157097480e40a99716032a048c18703060a2c0a5402b80563fd405480d902f613c4239861b0cca2ff45fb83930d4500ae055817b01b204f409983010122023c09b86c3219213c405484730a36102c7fa861b0cb60fac8f78313062204b410782ef052a10d418d81bb015e03fc16c84d51d7a00aa0ddc3eb081604b414a843508e6023c67581ba863709742a38c4e8377432402d81ef198206ec02f8983130a262401185bd1b590a5690b8cf8841f13c423988530a3506ee02d8dcf037608066d583951e4102ae27880a908e6146c062805b0c3604f4205812720a647bc636831107d6032405585b306b6007c10081ef05b2071a100c01f22d907163378962815713c405484730a36031402d861b027a102c093905323de31b41888313242e0324236817b0156080407b8c81038a2cea100d2170c360fac67c82ff0b6e0a1c13e85410c29071618984a70e9e08020ddc393073e48046e8417b89e202a4239851b027a212c282850d1fee0c842059019008211b430d80af0375036609e83010122023c09b86c50e4e)))) (q (q (ReplayFast.packedGroup 6 0x387c27191b3078d00060048e230116082470e80b51c16005406b840b1c1a022408b80a11aa200042438b388003002471182091c3a02d4705800b014a1c6c00080590722387c70d84e31fe5022e00a80d70116171a004c01b0012384461e80091c22037405a8e0b023e082470e84890016029407d90dd00ae384c16c90a681f7006c07d40dd8012384400d820301ba03ee2b385530305037670c80dd0412387405280b51c16080c60e86b90e420024708811f091202dc005801b21ba00341b9855301f606147138f770cd6215a06ec2091c3a029405a8e0b0406307435c872121520024708811f091200d4005820521ba2cc406e4205817230a461380910aa6159a101c009040a3842004c0b51c16002413982e31c3100261048e1d0406389c2ad80b51c16047c244800b014a159c00490dc85c70b8c70a80b51c16035c134826f18f6385a101c20301f7007400d805700b2384c07d8e1e8407080c05a8e0b023e082470e84890016029438d42e3816a382c08f82091c3a122400580a5137e383438d801b00ae384c0e382091c3a02d470580a5059a0b6470c8273183a0b8c17540fb8826071c07d83ce8acf082470e80b51c16029400a80d70116022420584071c461e3470f42098ace08240278d508acf0eb46a882098412158e6188e148413035c3524205803630f2101c01501ae022c87f41f98aca15ac30a400b8412002c71382051c26429c10582d91c31002e2068209002a006c06b80890ac6071c70981f90406385470c8c2d1aa230cc7128e0f0016417a2b1c0150412007400d8c29184e091c05c81830ac6159a104ce11002a082471380d7081a2b5a63dc30b05f931ae0498046837b08140de4a6ba1d60db206bca6b1aa2035c630d0251c29035e71280d7032a3842535ca6b1c49317e0498e0c98af05340e34c4787ba103a535c0d70d77066c70840d794d638946a881a7035e383c70b905f05120a0c70580d71c190456278847c81bb003470983730aa6454206bcd511c32035c71381a71c1e210c70e8c47024e388a06bcd510126049c711840501ba386408a8083006630a461381a7035e383c70b813f20be311c82d8269051609fc70e85650c2a02e453f8e1b0df2035c35d868a988f024c08a807f072e12242008001041607f41018e271c2a384c2f181dd83ba08a206ecd51040a082c0ff8e131c32385406e81a71c1d30f6134818081bb417c17a914680170a0c0d78e168013002400580dc986730cc0508d509867069c7124c31835a3892616c03b013e0222607ccdd1be12ce628b8e209663015c10190c095af07ec6308e14958f328c6074ab78652303a53fc7970041299e09580e68ba3383c26fc1a11c290f2e20985d107920f2c00f84df038e27640e04a3f832a38924dfc0971c19236e69f910e900301940894795819a41123bac1ad033e3c8a280c50115ae0b7c55b42e18a020b941708a7e8dab1acc51f890a8d672ce447043c39b2225021c9cabd1eed0b0e07182ad8c7e12920efc89f10ee02f444a414788823752031c31721f9017e03186b300bd04e630b861d059628f464f405f843e017c049808d18f6446c616405f855a017c2f183930bf617dc2d785d90272154c2b7856d007e102462b82c306ee051c1ff8ca4828f04540198027028e077c0f38c97197208146d08cad23e2011a0a3c3ff007e07d40a380208587102433086190c3a0f0c1c08c05003e06040b48cb9194a32b416181df038e30c41fb812705ea0f4c6588ca10cd62ca21e1c3c307ff04fc66f43c38902045465a8ca50586483c13480e318be036c83f86f8858732e430c861b03ea325c1028da1195a0c642cf8b4116620cfc1e1413980be178c01986190c2e0b0c01f905b0306454465a8cb9003e04e464b83ff192a32a42aa89be87ff178c65c820500ae072421384210fda315c65681150b3e0ffc36a42c3855a017c2f1821f11b6446c0ee880105861dd400b8cde858732541618d2718d6353466b8ce91a6209a418b84030f1e156c3ca42c38c32185c16189bf969a164459f47758bc6017c15688db03ba087c88d8801006607242ec842708420f2462b81150eea349c6a68c471a7a335c01383d307fe484a3bac7750336336a3bac775033633246198cbd19a2081418c83d3158d1dd60198557186632f4668922b040a47c2156c5e30c3217ec2fb861b0c3a0ab41b083a50ada1dd40c1816911b732d40cd8c928eeb186430d88da855b017c0e483d1084e0fb415681dd0eea30c2359c21f0c3a185c51e82cb034e34221c9c0630c3a186480d8617043e0b2c51e8d09034e327a031c221043e018a161c2c30aae156469a42c399b615546664063a00636ba02fcdbf00be018c6938d1d07260e5c6918caf1821018e02f821f0c2e18747fa82cb00c50ab630c861b10020d72031c6170c3a28f46818d09072e302a02fcdbf0716185c30e821f00be0b0c1568b951a01017e4df8d931b7e0e2c02f81e7172a32940d38c1080bf364c10f8daf0d4a10246df838b00be212c6028381187a348435980631001017e08a82691b7e0e2c24080e314ce017c06d46b3824a1a92031c1dd137e0e7c2f18dbf0716186430d821f0392018c6cd8d2880c7008c04680330d4a045430c861b07fe343403183d106c21aca686c5ff0c2e18741058d0d1a26212c24982cb1eed26fe6df838b137d) (ReplayFast.packedGroup 6 0x317681c86030a992d5627c847e899f180c30284cf1a712d0e37181d282f705ec2c88c5d0b362d0a0bdcce102f62d52670c58d18b929ae7298eed19c23b3a006cd5d001a29aa512c63f094e47d430586131379085e10882171449188631286209c4b132c69bc4f108fd26f669b89bc97c32f8424484851f512f867d584871f5d2f765f0867117b9388e22d8458868b116c0178344970b19bc33a8b8488a7195c30a845188a61144010432f865e391a710c4e92095387e23690069c3b0fcc0354e1b8966252a70cc47301a52bbe5778e069b63183c74f840f09cd3496258893c85af049416b8db0982f186c60b410b8216349270bcfc11ed6167c7dc4e0d9c1a401270ac26f1d99384e0ab91569c23223c05e88c297d319bc4a74be382520c3c84549b797c62fa20edc21102ae076a391c483090a3b1a37bc6070c2215ba25ec159097a15fc4db43a1895e40b439183a0877715f428f83ba897b0ac48f242d185a21bdc25e4acb963e2b2a50bc383142d383e2918b0e90e719cc33b88728587143416149ab937212d44d54e0d936a47d2705c443216d37c62218ff9216d236e16e88da9bab24fc44880bd11890b4616f82d08acf08cc2b34dd383de45444d24dbf9b7e24026e3c3af1fee47d26e0d15f04a536fe15888bc9b5f181c2ff860d0c26315a05bc0b70205122e22084ff091518863138621155532e63148cb88d67090c3594a85804e2a126c9c61b1ccd12f615584bc9b2313a48fc4b878cb22e1a299c5310a6501ee298807a9027064c4094ce989e233a23b1c4f30ec5171e31d85c683c7078c4bc4d51a13a38ca69fc08d245534f610f92069a6b18ec8f34d2f890646a24cec643133903b62d780ec9a4b13ac6924cc7824641ba20bc6010c12173c2b984170ba51b962d786e48f33029c3cc4a8b8496460a409c20d10250ace30e82b29367195c663499d8c4226723fcc63f1365199e3fc866685530aa4545437386420cac23e4175891205d40bb837282eb05d4875408b880e022a694c1250111018e1c780629a4303144264d1d86424292689c4c302e2304a686c5af1561068e2d7821f034603b2681c4f90b1134060bf815099d3133423c4bef97de2d4266dd0d7061d33462da91b4999b13c4266851a99930cfc5f78fc697e3186c85d4befa2b61cfa5f5c58702ee3d52232c0bd08c92f9629c917d19412f8e5f18be50b862faa5f1c5bd0b7e2f8a5f4cbe917e216ec5f74cbd8c76129a149c12905261a8265cc5230b86157a658c42d09a51fe665884b30ff132c648784b11221265e2928996995b129c05689ee9953160c8094ca588e640a40674ca18466094a64bc0dd0539324e15f877a8a6f13347fe44a18a3e14da0b8c4431a9211dc1ad801d064e0c8c19084a1094e04ac83b80e502e201243f44b4b846e2d2a638c09b18e131860ad87670dd61a263448538834705b40b485af2271062e0d1818a98bf0aac4594c4b8a2203dc17f4c3d91ee19e448d4c33822e04c22f0c5e10cc930c681a80ca8ed308cc3b44411855a4684070912e879f10441e74c2d81fa040c09384e69853233415588f6984f328c1c04c1d8036033259cc01b003e2dfc502835c9663030c4264727911624e405e88be896f02f46264373880212241b94075896e1d2439387170d8a0db403c807502611166200848306da116425b4ad785be0ba45714a85873638a484f8c6a947f0cfc77d49a981663c2a26cc9a909b22c3a4d7c2371c8e26ba4dfc5af10a1215e05780fe8f57328c1c242eb82c6198c175905104c91e3630e903d04ae18523c0c61d15e62d6c30a41a594922a120d1c1a50332068a0c5c1a50346065c0c58daa8ec717dc3008ffe8a77056429d82548eb7006c0b341db83b614e2394cd2b0a991c6627b90cc8dab16b47f346bb8d763d84792818d1c111aee6978dc1034e3c02359d0e105de02d48a882a08d4b2bcc13245d18a9a18441324537867e14da29dd17d0a75171e29587808acf05648c7456386f6472a2adc2b9061d0f3e19183ce8397101c83d413b8276392471a81cb1c8510ee05e843a89bf18647e643e3a2b2148c3b143d5843e0c321b7c5af0b6a10d21a8c3bd07aa1ca206bc03f01ad0bae1a78475155d0b8e1a884b885b316cc2a7428b83721d6a139c1b91edd089604e80688413196455842058c22180c14c420387c627a20e8c6b30daa0b9417488e2827704ec7b381cf1e2504ee0e881cd1e0d029682f813f044a46fc0b24001814a3544000856281f708e413240d7827e29fa000c0a31c4a000405281ad1aa1000670a80011c49002e21a800b1ffd022e1ee84348003035c00080fb1c2200fc04584091c3a15540048e2681f7000406b85570ab2389c3d58e1c800302946a88001007e1aea000c0a51aa2000406b8c29184e066c0d381af1c22383c70b8c4120be04fc14583f904fe317c53f8e1b0812336470e40dd8296060a052c0a1014a389c01d80d721fd029671280a50aaa43a470e40a5814a384451f8c60814b03748a8905b0149037687485b9007600042ba80dd027e0084295856d0c7a417a06ece251c1e409426f40a59c4a3fd4707804f21d238742018e1b071e0c5c1b78719218e028406b8e130ba204ec62084070842387c11481c90379022e06b8c4a801713cc21a4009814643fa000c0d7002a00741048e1d00020fe420083fb1c46)) (q (ReplayFast.packedGroup 6 0x18243078619192e02b407381290409401605182289f9b0ad44614a6f8a4a3ee23c0c6431479173633b883f1bf905962168fcd0b9a05942148643006e10cc0358a6f084610cc2d5908917c23da455e8b7b011242747ff85e30702334a0b2c4290c863f3401b80710b9a29bc21184330b563da431e8f95175a14947fa80891ffe0e045058cd302fe178c5f081651f7235443c04fff888612fc1614d9f850232622e6c6431f9a00dc2e6842914de3f342d58d4b211218647ca85251ffe3eec0e38d9f175207ca6cfcfcd1f2a0c846cf45cd8c863f3401b8a6f0c3218f47ca8bad200a00741a6832506420c8c82e80711f76472c66989af21b217340248d51214642341798e46a00b14942148ffe840b14a40c182049f6f18fc7db4fff86b2477a233c4670c293fe603581f29fdf18fc2218fc69fdb347c2938b4a9c1b149c7064a6f8cde166c5374feb85960a725a2c659168928ee1a38a3a8b2313a433245858b22166c2c24fe3a44620227efc23705720a6a275c44509d602bc6164fdd909e3e2e7c5829c9f9b19bc7e640df8c7a0a6c06f91b89fab0ad445e4fcd8b22258a7e3c61b0c2a197423c4fc58c36195c22286149f8320c46a84fb98c362f845954faf85ea0222645c29919160a727d5c6af03e93ea61308f010f293e2e11b828501ce02b41304f7b8cde19dc2c88b0c960b08fc5824f7382d207c27b5c05f21153d9e307856509553d9625f8e0b86b6382a783c2991e0e0a727acc409184d3d3e09680889e8b02bc0814f33818e0082794c2ef061d3c4e33a91269e1f079c8e04f0b97a20a82784c17f15693c1e17980e69e0302b414e4eff85e602226e0c439017a370422f4efb8cc611da66dc44d1d752c7e05780cc930f48ec4c34acb89e22b2a56bc4bf1c152b2e25f851a957f42b41874a8389e62bd24efd13d13bd294666d8a4a85bf0b7c54182df15ae2afa16fcacb05be2c7c54947f59cba0a823a5c24d0dde1e0c52891328b53148438087030e9619fc3c1853d0fea0f4c2d44b3f8b5e2fc22c2c585167d3bd633b88f69dc70abc4664edb8eca1df48624ed988863aea76bc25714fd3b3e23e87bd0892111c0ae80209d9b13e423c847f088e0d6a765cb8d06212a3616383128d432a343504cb784ae32da764c1771d0d2d0e5a1887e9d8f307413240ff81fe215c3ad80fa944b134c6a1409b813601ba001c0031449114e001845288a3000c22849bd800626f2761c003208134860018d209a53000c6944cdb8006336a175c00305d51ca600187288d4b000c3524b3980062ce24d4c00313512136001884c9d77000c8c84b3180062cc2208c00308211e060018780935f000c4d74eb9800642ba53fc00314fd002600180088727000c1c94b0980062c22595c003165534ae0018d2a8fc7000c3f14eb5800642f257dc00315f5399e00191149643000c5904b4b80062d2a640c003190128ee0018a3a95e7000c5794ab980062ae2724c003236529860018a60955f000c5574abd80062af24e6c0031399391e001919c848f000c1234a0580062812721c0031f1538de00191969c2b000c8784cf9800633e263ec00318f931fe0018c7e8d3b000c34e4d83800640da68fc0031fdd0226001808897df000c7f14021800600825f0c0031fb92dbe0018fde8eff1dfc3b94b45842601ea5a1c0bd11692cce19f890c960b2f4414d4af58b6a448a578ccd10a6529462dc8a508b4f169c5784a558b6a307a410c82122e521ce2da806703e920865a1876e88ab006c22a481f9666274c5a2481780062bd2407c0ad01cd20360b185b315f9202e2d887db89e6448a3e9c5ad182d1ef63e982648f77032468f86130cf916560648d1f0c2611e2041c5ad224500fe40582648077033413240179c7a06bc6ac4003901a000a00ac4d12085000e40b87bd002a000c15787da80070a8c04182a3000600fc01d80170352474c0c54083a122295481e85950c06477a00ad1ed0f7a205c15180030106207c40787bb231230245c788210b5614dc00a48218006005c8408166903f000c7ed87da903b10e48e84819867a147c5f7481796de203621687bc9017184c6db480989d6403a3fbc18d1d691f7e18d84cd0c0a36da26bc4d71db636640c68ee28fb31d7c084813c8007202400182a316de10b433c87d88fa7184c23e47c18a0a425a3dec7d90ce21f7a136c0c916a909ae5f08eca80fb019c2da81f68083046c098403d819219f430982608007000c4398808800742d40014015a122005450a80cc8007195404182fd008200fc01e87c1000601f4135881904da0e5c7a28ec684db00fc01e803b1b6a09bc6c1426b8006010401f803d0076205c136826b1afe0e5c75c407d9012020c17e87c100061ef401f803b101a0ac40c5898f0fee058c03e47bd8f8240f431a86370fa615f440588170f79202e02088191f5a0dac405481b8b5e448a40bc2dd007e00f4582826d04d63aea404c8171011206601f803d160a38547a348178cde2082404c81d0106010401f803d103e38dc8db88172316206472186350c720bf440d880906d63d14763826b1d71390e40e903d103d38de40f8655103b20744104dbd833e36f2713cbe11d912076338881d054610b48db4bd7888a3f825a6ce2717ae164c5a64e278b0e15fc5a24d5d9e52065c6e64d398c22181c30686130b9215ca670c3531aed) (q (ReplayFast.packedGroup 6 0x190c2698aa10cce3ef45fe913d206630e400f8167150646a46ce8d709b9b00740664d9d926e3e444a243f385b216cc1f98664944f19d43378a2696934014917917087e73afc1f98ceb23ba326240ed22f05fd20363da8e490b6d15766e68e17072238fa139c55d05462d246ce855d0546134c333881d101a47b48a2891d12e622b4479859904e520766ce8667123a25cc40e893e9b3b15741518d5da07a181c58f82608b3f167c6e681991b39167e0d781971aba3d842cf8f569f2740141894dc5804a008c0004b5799e22d5a6cecd9d1b75073e6e281cf1b453e360498134861b35441864dcd9c0237342cf8e089f170c749084f6da3de363e205851a973f15745cf91f299cb061c6c7475f8c1e1814672413d8ebe00ac09e4ee984ba11f41b986050c1e0e14762d05f1415392e75a81ee9c7f3f3c7e1859f1ed93796725802b1dd12ef6239834b221d2e7e266923892db450411b82f31fb920be15f9141046e18e4179905b1f15194e79982608abb1574256866721de0afc8e186530c0e18d441782610b9e033400e8385009e25b471f8ec5244e3e624b6cb9f12da37925cfc5bd173e170c2578bbc8abb15744838f92903b253440e896098f331e47c64f9392e6157615f8fdb0aba3e4c8c6903d0b9e33c43038fa304be013c6fa8de503363d0a7c9c55d057e46347fe903d0b9e18043038261009e033400e83851f260d644058d8c9f2746542dd85bd12d53e4621c91d1176f19c44b149678ce2253a3b9c6711281157648d894b1fb624f421c82bf12ea23744b389810aba257c3b98bb70dfe47b4455828b11e1259e2c389668abb18ac2ae8967a31a259a5abce3f16ad2c56290916092db0e6c1ca8f9114ca3e6239bcb1512da1cda7b3d00104c139de2b2829c92db341415f896d095a3ff24b6c2bf231a13444b685cf1f4225942df89709bc33e647a185591f4531e66f083911f252f4e19e8e7716a11cde58a87371a092ede0b18b4998f2099a39bc2bf0e6e3ff25a0cb4916a51cde4b684cd12760afc8c59213242e133439b8b411fb620348f68b7186260c3c80382fe96832f4c5b88bb716823d9c2c0921b86720e8239bc5310e6e0d842c68f8ea42f13347ed84f3242e16c406a9122a42f0afc81e86070ec643fa909c2bf231913be32b84eea40f34ac55e87e89657447c4268b2aa40b315c43943038606074a701c357219917be2f78462961f148c2e18b0e978f05dc5e344ef8b66186427742eb85d640247018af2848b09140df8a6310ad28168238d1f1409460e8c1891aa407248c259890ca4032214259887ea3ff353c0244f498c863d224e1c159138547e612685ed0c9547d62928d92a3e300f41a78b20a3db2c7c5c74def9bde23ea8f3c65709d2206a8eecdaf03e1475e5e58d0c9c23384449e51d38cde2bb28e4c60722420dd457950978c76110c25f9096a01f013c6f1c3911bc53d9e5e9836b1681387e2d98afa9a83187434a42759a82403c13a4e0d8a4a38325a6c6031ecd2bc627d8af08b0b16145a64df1897e37c2245c62b091528168238a0495732ae4866459589f21652192c3251c3d2e1e32e8b86a08f149c82342d585aa36ba0bac40102e9136631884d89a2718dc68943e38b860f8a4d7c61d135d1e66012879896432c8488d51c3a40a03a411e8260a37316c42a54e079f7e3f2c1c88e069f4f3eb46f583911f4d03d665d840f01e913ae27583c9010e42c28dbc6751a4946ce3cb835ea3530cf419d89209fc7021c7f151a38c760dec22184c113dd467630a879708da0d626fbcdf70fcd465e25a8940a32312cc4a751898c3a110c8bc80c71d752fa62598be8a30712d449e516d8cae112c75d516980920f3e81083cf0955449e00e837d224d37de1a38f3317c237da8afc0af19b902e632d80b90c29456e2659154a2b3043c0f74a3989f228e28abc1611d8d433606487bb219a19f28aac2c714a10fd626584f9019216546db8e2519ba182c83f912310020fd207ac50501e9438e0f390e296df007c1958b6e889303a490284491b6d42f626586fba1361bec2228d91217a0d1c1e44aa18cea166c5504d259a4a252a8a7c23121e13dd62608f748a0316bc7fc42e185c2140269cc5ff1a71452625283a70955451e308823b047a44be71b91de947303245af49e59fea354201dc01f003a059c01d43379472279207ac0f1089603d419b5127889a27ba890c613047a27ba88dcaf304bd445640b910f95e60982883c2af11c143fe12f82610eb60332763c23b1d8d33966728b6e8b3710b42cd45638c76158a87ec505159543ae2d990eaa1e302f42bb50eb80fa2cda874cc810621166e2cd923aa1bb19645f850d7809e2f2a866c16117c1431627c80c91c06165423c84491a3d42f62759016982f16d460b50af8cde2aea76cc61b1db142967c983971bc1428e6a88310a12f45e4705837d195913b62d884eca123413c17f508b81a6000283fc7a119b940be37486f5205d41ee1639080a0df48cc2ba458f85e2163a828c4e91859412e0568a6688cf18642a28466a08f0d346bb49fd93fa0332820c4ad076e199a81bc52523960c845055035818a1ca2816c44f1f6d29be1a78a6ea0572f8423b45979c6e15320b2c1650b2e2a8263fc30f18fe146a809ccbb1b220f2277dc54d0aa2183c77d500f8a4e14a4799500780fe08a2102c6030c22) (ReplayFast.packedGroup 6 0xfc0528333057e4634237836106ba0c4c1879113003e0c8c418882f030911be11182bf019229ec5de8261230e18346b24333807e134c01b833301921f4c1a590df16ba059c5574333806e18749108333230e084c8428d10866700dc0648cdd184a03ec3728a9a814b48e4052422389f213ec1b040a5826e00fc0528037044603246498478844700fc01b81370cce0d845fe8082826f04dc30e80a504460afc8c68313061e20bc0c389de844700fc26980c919ba3b3c54d4137807e294401f80a5247200dc09b825d16aa199c5fe881b230a088a09bc2b9007e029491c861d0f76199c5fe912315be40cc09b82650c26181c308819d0bbe17242b74137807e48e43dd86670c3a02945fe8adf20660964525840b21ea320c613856b02f9029627a803f809e029439b8333026e11bc01f8101152100fe0528333026e11bc01f8737175248cc21491872266087c2d7881b14fa07ca09bc333007e04dc12e8737014a357423c860b088e1f4c548835a807f0ccc39b81370572029430e803f08e60994278860d2466320c69c8ce4807f00fc0528333026e1cdc30e84f1057e0ae45d4813301da2e7c5488f6d15be03b44d2920f0ef2166c1cf8d5b115900fe09b80a5007e1cdc30e84f105720ccc15f8bfd0fa62d5c5f8881b00e23ccc1908bfd15223db42ce8af3241e166c6e789ed0b26286a2cecbfd0bbe320c2ba858515e50cce39b8137057e0ae4052833304ba20242788ee908fa11fc767875f0c16111c5a087d31522448c1e6914515be16142ef85170aba0fcc70343338e6e04dc15f80a512da0ccc25684f1216e1814305860f088e448c56f84ad0bbe30e42b685851f150cce09b82bf15be1cdc214859d066633d4076459d814a35743de87370c3a195c64184690622049485843338c3a1cdc0528137057e3674214896d1aba01c415c859d173e448c19985df1872145c6418469153e070c2c285ca953f15d49078a9f0b97381c09d85cb0aba19bc5114469884610cc64190e8866704dc39b861d1aba02946ce859d0572007c199818513be3392199d19f0c3a1ef45cf846904b2213419981f90c3a277c4d24d9d826e02946ae82bf08ee111c1114d5d89e20292649c60b088e2fa63e9835a97af27a4024909d20ca01aa5a0c58f17ad25b65a0896c973f346c18580488ef30cd43e98be9115a2584448892f02ae01743bc4b578fa6007c6128aaf08ea2a425a0c5ab0a52153a4b6c5ab0a9e1844293896c95e73dfc3ba8e0494530afc56f473795461cda4b6cf3304c91cde09b82a3173e1cda09bc04f026d194e19182d68ab72f4414b4137826e450416ac25f0c1a181c309818b0c3a172209bc1370ca602942ad82d50852461a2adc55b20be194c05284f10c3a25b485b860b1906263a4b6c6530ab618744b64a0f9dc624724b6d05f0fdd156e32980a5026e46fc063855b0852461c1a78d1e8ab702948df80c7046e194c278855b15223e54300905b1e0d156e09b80a5141e42dc302896d0ab5283e32981370c3a213c3f7c9df0625194e09b8f928b97283c5144557929a256427f897685ab05841a782d6826f04dc8a0825f18120b543068a83103a0c3a09bc0a5026e058c30e85370b0a1a8c85d81e906250f565ab8b4085af2bcc32941378626058c052861d043e07a48c6817b0d4642ea088c1110aae15647cc41119e7215547a140a5809e029464984d30cce2ff47639141026e060416b8239181203ec08883d513490446076811110350b5e09b80a51926134c33391411d8e060437287ef0b960c445fe8d5d06c20b5c0414d5d826e029464984d30cce450476381810dca1fbc2e5831115be40cc20482ff00fe34a22e5c0a51926172c09b47ef814a324c269866717fa04dc2d58551176a149c40583588b97199c2698adf17fa18742f18c830b9640cc20483870dee1fba69ecf05153f164c2cd896087ab0c2c0e082da82fb0f540be8da903263c421eacf311b7a3bf216bc3e921060b5c13242d59a7a0f5416a825e814b013c05247ef987210241c38f9500751e763ce88de814b04dc05283110866108c694422395be30e481940a59b3a04dc10f87ef0446029415f84d30cce2ff412b91bf0c3a320c54f819d0c8235748198ade953f178c30e8575153e41bc61c860323be00ea6cec7ef061e35c616b82608fdf04dc30e825d04b6036484080cd21fe00746b8905f13be3ff4214866721063e541c290330fdd35c618782f30846391a3f7c917123a1fbc4664d5d87d2326254fc5e31eb215d24efc4290bca1ed432b88451061188660288308b3f167c6f645cb87d20d822d0c08f213109ce0c08f04826f04dc13992391a090fce4a4911d12a909ce26982bf1ab9099e8c2835c826f013c133915704e6190c3338aa109a62ff430e813722821684405908304ca03ec303861107e62d222d0cc43030a3c1209bc26704e6190c33384d317fa04dc2a3880b2052448c91787fa826f099c0b182730c86199c55084d317fa0c0440580711cbe277c7de9033180a3f4461c83d3003a033475581371de5099e139864309a6199c5fe826706c20fac3ed426784e6190c33384d3154235c48a08621227a40cc6028fd1033a30e45b7801d019a099c13280fb054608bc6d790510c963dbc3cf85a10cea172c54f893c9ae309cc32184d30cce2ff46b8836106ba2a0c8c24d7184e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ae32b90210c02182c28b87ad0955107632c83111602424433d4333822e41cc3c940a58cae1804305855d083a01242e9830b0cf62c02048c17b0d45020e01d82b9007a195c3058601014a01241858b010cb2434483280830c02182c28b867b0bae31bc35184ab032a15a454340838cba146c63e867a807700ec04884fb01062a0c802803d007602443ed831109f6020c092880b1506187440684fb0a360fc4215841d0a0a457c640810481230afc01d8091066600dc802846982c6387a199c61d007a00ec04882730d2a0c2c87289f7043a07842ee84f5086a101c9178ccb238109ce27a8c828447146c0518c8301eb102c21a409180760ae401e861d012203d441a869516fe06042a389a481eb024401d82b9007a088c27a831109be049419980fb04ca181c07a9124844700ec04880c308dd024601d803d012209cc11140918076024401e84f50c3a1ed423485b7092e337440081ed194e002c35282650c2210246c244978122187401e803b0f6a11a418884970b6e48bc15c825d0a66007c3f68cbb23820274868800a892f11a4917861d01221ed4406803b092e33740f680fa892f00ec15c825d0a6606fc8ac44698c3a00ec27a8311057211a48564091807a00ec15c861d09ea0c4428d812d081628a418e8497012210d404e82ff22be08e475d849d192902460968cf880770afc15c803d01220c2c01d860b0c02195c02480a50092195c8108adf07ba16565fb858f97e60e3c351455da04227bc00e8b76814b2c5c00e83cc807700ec54180a4881b19d4483427992be0cf449e41cf885208a2052c091014618748b784f3007700ec0e78279078e02941e7d00902c618444ea43c788e6420a13cc1cf014a058c8e741cf807a00ec0e78273897e0d820e7c091014600ec15f861d014a087c005817b080e102420687b503c22b7c2ae8d04814b024401d861d200a1464641403b839e00ec04882b9007a18747b68663014a095c0b082731fee14543d684a2814b152c8fb80a4839f187401e82b90076073c12b816104e6058c04890051522477c21185150a4e0e0c74f41cf8a9a310c052403b807a00ec12e8279057e2b7c01d809101460ae482f831d081210d410f85e30eb6461480c8c95109a15ba01dc091057200f430e803b04ca03ec30381cf224109e68bc8360839f028c2048435190613a405b403b8122187401d836108ea3db201dc25901220afc15c803d19ea028c1e78409086a2b5c10f85e52246178c763803b09d206041e381c115be34f42cd8279073e0e640e78d5e879f0c7456f4091857202441e786a31602417c0ca8a86879f0f3c048825d057e0ae430e905f0daa1f6c1f88594863b40cc18e8fb31f1509e61b0827912c225bc49f89d31c2d0f3e04883cf02c6187401e82bf04ae097415c905f00e2428c0b082730b2a16ac5c143cf857e0c442c7809102ba0f3c15c825d20be33d42cac4ed2439163e048803d0c3a1d6c8c280712146163c2ca85b70f69165685187b50cc60c443f6846919762e322c7c31101221d6c01e8e21171a163c07f44ed8fb235aa1e7c4330846140464081c684eb0584139c5251bbe336c0104091807a1874139809109e6202c2d8827509da46d430586010c121834763854f04ca033405683cf038e2612048c2b9007a02448bc8728812309cc01e8091097e420c621854d0c1e180c2938311226e325401e85170955024601e827304b2187418891371c1a15342a590830cb6110c8c48091134909ce15f827302f61a8c2ca82b90e521f6c01e83eb15ad165601e85cb097e16522e5c2b9007a172c15c86a10e533b1c29946a184b20afc139817b0d460ae401e919f15ae3b6413645cb84ca03ec11e831120ee473428682fe8b37200c456427384e6165676382b90a6706044d242798cde465a139c429007a2b5c15c909704db309406cc1851349029630786110c06149c70682650d4232b201fc01d06b900f6027803d057e0c3c01f91bf171e42b201fc03f01b2030c502803d01b20afc18780a505e63922052c03f014a00f406c82bf061e049487b8a8305fe14cc09bcbb712bd036601e8fdb007e00f415f830f062613d4052861d01b2438c0928c6d03d23e4a06cc2bf061e3024856403d81b200fc30e813709ea0c4c18784d3019200f48ec811304f21a545de90e4826f036401f84d3026e380c01f80d909a604dc0648cdd014a18740bd86a3149d04de01f80d909a6032466e8137219a0bac3d04137807e036426980c909f2337415c80a50c3a05ec3518695026e30948728181134a0a7c8c34137819213e4767908681b348e401f8a5104da04dc06c803f04ba437c83f426d807e165433380d91672450409b80a504da05ec139426d8b622bea09bc0d9007e187411190c50cce2ff409b85470d2904de01f80d90446387c8a080a51496102c91781368447088c1b08c2501922f8423c42058a4a081206cc03f14a2036401f826d0cce2ff48fe803f01b202942cd459d8a9a17442948527102d166e525840b086a027466e915f08df09743944333a10e097466e41379496144407b8b4881b300fc13680a50cce2ff406c87a514a2292c20583f1085605ec66e825d024e310478240d9807e09b433380a51496102c21a817b013a028c7028cdd01b21dd47bf40a5807e04dc0528333057e11bc2d5903d0ad7180450a446f826e) (ReplayFast.packedGroup 6 0xa0c0e18b690a82153430790350cf9150632d86190a822812184c12f02760c4c55082a3153e04bc060843d133a192c3cf86ff0612190c2e287f10cea19bc6828867163a2b6a2e2c2af025d07c622181f11a910c262d58a9f018213c430c83090866013468d86648613101c18444b18b562fc4428843f96d6012221ed179088612fc0f8c9b11f6e032a09dc5b3027607c2170c2ef038d04ee170813b0c062752170d089038d04ee87081bf0d660bbc11f8619030629243fa40c1825e2a8432180c106260c441438285050643ac09d843d09a6292c8b586c8827704bc189831105060bcc17791c101322692060c12f05c210fc157854d0c06186432d85b30c1e03042d5813b21f20c44189845d8506269209dcaa1027510fe1708550887b13a43e042e1825e18648148313062209f41439085193104ee09d8a26855f0bbc18842a98cea219c5d58e1108b904be54f812f055228ba097c12f055219d4857412f825e0abc2d986190d2a18244ea42af825e268c15482e1153e2a843218a27055e2a32170c2a9153e3352157c4ad22a90aa609785ab0c321a543048bb4825f0aa40978a9f05c10aa6157812f825e0aa421e866f154910f64d18aa3087e03b45fc821f175a3c5c0c28a9f087910fe0978aa3175a3c5c0c282a9087e19bc0388b631372281c5a48ba2887f2a7c09782a9204510f632187b2855310f425a82a9154619bc2168a92887b2a8c5d68f17030a268c54f8643096210f41548aa3175a2a8421f8335174911762f58e590c9510fe21f879f0c9617b431190f1133110fe375873b08ca11748d2897a887b0aa454f866f14610aa61548aa3087e2a7c5d6899102ee189c55088c1087a192c3d187771972265221fca9f13462a8c1548f17175a0614321843f0963087c0768bf90f6510fe32180710cde29344e88a6d00ba05dc1638e38887b2a7c25a842d19810aa6551812f15420aa433786270c961e7c37591e911250aa6154842d0cde26aa154c4b5175a2a848f486ef0dd219bc3bb842d16a61bd425884b50462189c5a781770a46383c52b8561055209ec2e2843d087e0db408e916296af16cc8fb4a2f8cea0ad41578a2e969305dc0aa805d1c59027e04f81f68f670b1c3d94a8d8c4e38bc38f4a2b855e28aa097c12f06aa132c77d412f89e204bc4bfc5b316ca137a097ca63025d1e9e15782e1856a22c2097c675153e2a8430c8643151a12a45a48525175a25fc1638bcb16ae1bcc3d3864b05c245e431d812e96af22ac461871f11b92d263218a9f030e0b1c0c54b419bca2e92546c9a3153e190c54644eb936213aa420c64310810b8670d891a834b069416f836b05c12cce0938088963718fc30a84a7050a012258bc67523052bee01d913a95e7454468a4ad18cde2b068cb891e856f0adc4854ab9885a2a8a54fc9a314fb19d4337883512e929ee7408d6f031a39c2531c66f220d06460c59025032127ee4bb8671085a25ca197c0c3046e18740ae881714fe0cbc4fd4a4f856e24024d7c7971309114622889ae949334ac2294a05940a1852514c42d009d286e30e8c22940b05445f049f792b20ef449749ed856e39420f0c1e1062121661ef8db903123742376c07f0dd9085e10b8b1b042e21624f1cb7517920ef45ec49df9db645ca4e9c33906d6393a4c2d01119550fd61fa803a92db2ae48f890c5219a095c2334859842a278a41ac42d00751dfe8cd877f19510b5e12f815d05ad207e0b0881e905f10bc801481f9a5644ba40ec36b17d520368cf91a29007213488647ef9f2e403c7c745b78b6e488482844fb89f6207a3ecc19d06391f4e01089a9015a12923dec34f1e65126624c851a8f531ea485b47bb8382298a3d2d0270ef30b6c53182fc8eeb34944b9473788e6172a394c961067a24fa350c6a11f4d1a9630e8a7e8d431a846f383971f491a861ce838f1bd1178e4878b331229172e6e6835c8b6f27a47f188588b231644089459b8b1647aa2c8c06d00fe0412174c3610639069656881a505d22924560455d99ee07c227dc4fb17360ce419e8b7489f70cec19e8b60895719c4457449d97c237da237c6570b2110ae5d08908845701fc11542ff8ce224b216ac9b7083509d65f089fc814b0cfc49f403b809e00ea01ecc5703dd00ee30e803b014a00f48a084f506260c3c17982750cb631b472490e284eb0c4c8a0861d0d2a07a413a4273891a0a7201ec0a5007600f4528831304e6183412f905f085620c2139c0a500760c3c189861d0d2a09cc13a8a8303d2302440e42758c3a0c4c139900481cb446c0ae9114814b040401d8313014a00ec01e861d061e0bcc072863f046e46fc8a0861d13fa3d9c14e905b0a4a2d3413a850b1d6903962788ad7242a11ba052c03b062612ac27d8a9105aa00f401d849d061e157405280e523da0bfa072c03b04c200f410f849d019a0074072905f0c3a021c28683830fde128a2aec03b043e00f424e80e5061e08e417f850d0a324732072cf6717c608f407244fb8956087c30e82d520be00f401d849d061e43fc11c82ff17c614343f791cc895700ec189803b05aa12ac30e81e921760c3c58f8d70895700ec7c9449d897e13c463f42d580760b5224bc4bf15ae0c84705446f897e13c41114275846e43fa052c61d04e9020e11b861d13fa3d9c73b403b807a0ae401d80830852029420e830b0092)) (q (ReplayFast.packedGroup 6 0x5060f981f702820b823f1c4c10fc52646266904293030bcc187497b929e247c4ba89410b1625aa425caf908c518be257862e904310e4257898087ef301442583f68abb05342ae46ff841a2082323c647056e1bfc2988b93228225e4870884f0eb600ec11b861d054626444bd90ff0626294418784f5098a0bcc5ac91c10c0231c4871497b8a621bfc15b8b932282059c0a2884f0eb60a8c659803b046e13c42658bfd0fd225ea4c8d14102ce0514427875b054600ec11b861d1366264426590ff01e22fba4c8c4e912f704ec14b886785e62fba428c4ff20a908a60518089084608a2422c99f015a2d623edc36b1e4116a60dc85a916391bfe37f82a302ca21142da82b70fb632cc3514845908a1bfc15182370c3a059429882b7007632cc35188510c7e13148d98a5114e60a4a428d045210246dc64881530176190c5c28bab09ca3412422c6ff054632440ae849d108300ec15b44518cae11423c0c3c30ce2384237fc2a30f02420437f42b5856a22fa329c2fb15a6021c50b44118b5e32440ae861d1ffe2b5c2788bf10ca6276417d8048852718fc11b825f1ece416c14e40039352000c208829323fd20e61778b04906718342ff86948fff0bbc3ff47e394761f8a404c9a30f8329f418447b3884a00ea184caa10f4e0c2430d84b50f66190c57887c08feb0fac1f68b870d29189e61d8ec289d718046e443098c4e12d43d986430a620c2427581271c9113ae5258425195e02446e582c71a110c2631387b30c8613ac2128309227913ae31384eb0c4e3352275c4eb0f3e3184513462788521eca275c66f0c96189c27589da8f830b1c55f47b38f661fd433787c08feb1ecc66a47f1853e3d6a3d9c64320f614c42d3c16d01e912d625a8429154513ae0ad89e6896b14c44d18aa3106a2a8425a87b309d612d435981530b4e08c4337918f1701169e3378a9c89d712d43378a4c896b2a844d1866f108219bc25a86b309d6169c3e0c6750c862aec5448d048b4f05b410f89bf0b5e2fc43058bd7203a04520b5cc2502d513ae359815309d62a945448ba6896b19bc35981530c8605b425a88c122e61dac3d18867043e20e42d789bf0c962fc4256860b17ae42da25ac64310ce20e452c85a7085a290c25a8a58856f19bc15b4463867e118a0ecc15703b11ace35989a28f670ad4515473b8b7244ca37fc2b519a91ace35980f522822e4a36fc927126e0ce448a45e3a352178a2f5c15b0bd51ace53180f488f311e4918847684b7096c0b6462389e241a22f6c2a71385144600e902c899f133c824448f8cae408402484150cba04b4288848f0cb22b4c1858c7e8b8b195c21288450092107c6284175823e05d206fc24301bd16de225901284b7096c65b4501843e14022d4c15b0b51162e2c5881887c718a41f1445d8cde0f0a104c113015e2e3207ac209049603d4321845d154513ae125833f0a7e1dbc37986de88ff13c422290bd09d616dc2e2420994fa03d4321845d10cd078610482ef03c2438222ec21f01da420468886af08ba0b1a21ed063062103d633789310cde1acc37f8a8b087a4504311816508fe22bc630879f0cea03d43b786f3049a09542f680bb0c9612b483f8b548e731ce4154447f887a4504359866f0c4613c437f8a8b02ca22bc630879f0cea1cec3b6876f0e6a1bcc12682550bda02ec32584ad08fe405c19a87b3085a271c5e7914d077a2fb23d9d17905511cee0b280f5a2e614fc29c83350bd22b5c32580f50e7310b44ba46ff8cde10f48a088c68c4724c44638a8b02ca22bc630879f0c461dbc379824d0bda192c55c8ac08dbf0f0c12a4623a2a645d4311443d954210f2364d17d23c51ace337805312c5188e19f8ba68bd7017471a4541867e0cec59a44b386f6131465e446b867e14fa21eca9f00a619bc32182c712c6384c78c4309896a2eaa157c1871349080e0708c968277299c28d412f847e3c2a07ac66f178612cc5a9405380a6268a060c17f0541014e55c8053095a04ec0608643006e03d452540c1827604bc10e85b300d6186410190bb0cb20302101c053027604bc10f8b16829f0d3c903412f829e04ec80284a9153e04bc278809b00a612b430c85ab175a07c490087392406017436f86648277053c09d85eb0a8104ee09782030b6647dc09d420380a62a7c097814f055e080c33782a9a322247a101cad7061210f20e0cf531b6d053e5688052818316cc0a7405380a6070427c897f0181070602980c10b66154481485b30c321a542378b8704062cb2060c0c10c86014c01b900480a7030409786b3055208740358053038216cc0fa852505b218f430c834f0c462af475f90a71f8a2dac418814d08d6199207ac0a301e91ace060812f055216cc10e806b13aa42240fa8603038e1acc69544b185de4384419855a85532a8c06081c105522a7c04d8aa10cde2db45a042a9861612c20e0c1c10b662cda0e0c0c1200a2e9415486c9018207040e18a9f01362a843218867144e0ad472046c9a052070436442a9a0522a7c0e08aa10c860a8c15486c98c3216ac33ec46f0205070609790e103822dfc294854c8613013c1a7863d0a4a2af47e289e91a3629bc0e183088c4719640df8fb88b8b13ac40440c181822eb4551430984823402060c0c1061217142f5c5b309f22da22e2c3090182150609784f906260c4413e82ef050e) (ReplayFast.packedGroup 6 0x8dc8df883902fe00ec0d4881706ee08946438cd28353057c1518015046e46fc41c817f21b200ec31e822513c2081450081a900e2401418642258106071404182a302be46345ee415f854600540af8c91046e411406189b10c72089413182b7103e00da15bc01502be0a8c6488237208a030c4d88639044a44ea0afc32f02be0ada197c9a902be10aa148c61d08dd057e0af82a3002a0a4415a845d00e200ec226832f02ca10443378677033a0e4a208c07114ca19bc33b8410865f0a4400a82a3056a26a4197845d089a01c46e6866709a622b41c28451125d113600a8291089a0cbc4d488410546058411b89990c0200ec15a849d09cb16ac5f8449d844e085c4b986ff0b3227e222ec45d05220cbc00a82a3046e2674300880a88bb0a442d8832f002a11340b082a3046e13dc275899888a324744a6896911220dac02e8e54889b00541518c9088231044589439395ee2c4c57f89a115c620fc4e98aec865f271c00a42b582c63242148c015044a098e04182a304c60a3e527896084c708dc31c8263208a031c4d88c90844b270c00a415f854626e2082c15f17c21f9a00ac393065e041400a82a321022e4c8f94105865e020c1518105044a462c2288a3d0c3216cc23791f7051e13d41898981236a3c3a147c083054608948c58451065e041451e9081009e422430c8525056a1274226837d0b8e0a3c36691a0851f034c151918b147a020c22885b30c320a3c3328513061e0a447f8428f88ba1c1a112c105065e020c15190b508a228f430c85b323ee156c237822506262604787422581060a8c85a8451020a18f419785b30a4a152481b8a3d009e186415a866709a608945fe8c99051e0c3a15ac5b30c32040485d42258b6618642798e970cc9041619782a309ca18642d982250c7e462c51e846f2112060c44a84370ffe0412112c32f09ca16cc30c82a3009e42d451e90810a52134c52882a3216a199c26982b50b9e08940b28fd88a5342ec15a85cf1805149e44089231242370445b44e5810636fc7ed84508933126471b42b5936e3f3415a85bf16d9127655e81011379080e30c860f0c12149c101445d88ba3752101c63f157a080c0104499830610da0afc5b30a52057c2a744519faa258221bc63f1329104633b8ef50b9a2bfc1b58e56865f0cbc1c9c2a3216a28f21a6cb2f01110cbe151830f05e608a41518312844b134c6ea866701a626dc2e78eac83570074070844f0ca60e4a07fc34d1579020e0d582370c3a14c415180ff0106089482280c322da0cbc072844d06fa3eec3fc8104865f411459880c3192218f411b861d230a213c4cf829901c60cbc83a84f50c7a1264761432f97de00ea112c08301fe06ac4d485310546089413a8293963e411213acc9102ba08dc8c4849d21b200ec2088090844b020c07f81ab046e14c415190ff0c7a08dc8c48443097e43f486c8c91230a213c5bb8299044a3f02041c0ff0c7a06ac4d486470a620a8c04191d91922411406189ab02a6057405d845121b221844b78275084a0cbc214809084eb10dc49f408381fe18f40d582371352191c151827521b20a4c7b3829b12de020c32c865715a6155c60040838c8e26a449f82a3035618f48228dcd1922054c86c80bb0a62020c2cf835f125e4104272459f8c3a1b548f9429383560a4c151823701fe411430e82d702023852258cc870ad910de425892e852703fc0d582370a620a8c8228c91109e20e213ac0ff0c7a06ac11b82a3007646fc41c817f093a3d9c4338fde8353187411b861504ea46fa07fc1ab046e26a430e8647054606a431f857101fe4764648904501760a4c0ae899b2276084c0c186a30532192480142938c7e06ac11b89a90c3a191c29882a30b3e213c14c899b12de24fc1498659186a4234214900309610a4e2988c230daa10dc51f892e81ff0a8c0d581a901fe0a4a24cc4950931167e0dd89d081ff0a8c0d581a90ae226a407f8411227503fe0d490fd1ffe12fc22182a3035615c431f82370a62324407f91851436213c5bb829921b230d40348fc08ae3450401d905b112a2fba0d4c9c51352191c4e7899b1352191c0d580bb046e187415181a9192205744cc8601227616bc8f386d517e221844b7892f147e287a0d4c9a90c8e06ac11b861d0a620a8c4e88c910eb64614514884f12f22d6430086d512de06a42b88bbf0792167a4e8c217044e1bfa4e7c1ab138f08dc1518260938b06ac4e1c2a3007626e6433830e933715fc4b44845818e3b6237fc5cf0dfd20e631e88448dff26dc7c046dba102213a258c06d1aa1074e1b08f1c835726a432388390356074c2c9842d1481074e4d48a3d10720a8c84089a9035628f41518f290c8e26a44e78157147a0a8c51986ff118106ae41c89a9147a191c15184b1210205642bf81ab115a25a431e899b12de23cc0dc81d304661b6c8698b06896320e44d48a3d054642044d48a3d0c8e0a8c0ac88ad096225bc47986ff8dfe0c4a41cc647135247ca2adc83921c20bbc31e91510ab526ce33988b2904320844604263846e098c822899902ba32422dec5bd13bd098e11b89ab133a098c3ad89b1a0b62d624d5c23719224114061884f16b126a631c89c4933b30744ccc1831e022d6244ac2f301c60a5a246c15711290a462468290912b056444a437393620dca258c99b0c7e12c24cac2431f35))) (q (q (ReplayFast.packedGroup 6 0x11bc8f3875b20a203f404391e08293013c01d82d8806312b447b8673168e2d4c59a814900622cf205bc113044a02dc05540fb807620b205bc0fb047a184c69c8c0520a202da12cc6350ba240dc59c8180844f146440d422584ca044e01d82c901560964089861d0c6a08941138a151eb239142ef8c86844f187430785c8844b2cc40f1c61d0c2a2dbc5054173a41e1de2089c25d04b200ec16480ab0c6a02e4089919f1005044e0278ec7022605cc29941a59dd60e5c6ca417380763932089cdcd1d8e18743da8c390bbe06042ba40b980760b2460680ab807602ac027865905f201241dc86b5034a1a0a055c0ab044e00ec16480b904ba187410981e281731874113825700760b2405c864d0f5609740278df501561b540898cf50a32320c0b940b9844e00ec16480ab01721874136828f0e3208948c3428f8daa0d82136c04f00761f647574227809e02ac21480b90226089c01d82c9099a067418e8c25030a13c430e826799062692131c8a3113a0ef44544227817202ac113803b0592444c1b0804f022628543ec85e519c9089e027803b059202ac1318ec7030a14641138c1e84c7044c05580b90852067417442278bca2692112c4f1103505265a385411651044e01d8eae815702ac01d82c90292097450a811303c728548958cdc822713d40f68112829300ec0278187053102ae05c861d0292078c12b80ab06c2099c63285b507d213aa055c1e3017202ac11241e381720524027803b03c608941b08b39030a26945418226844b00ec3ef82c883c700ec16485cb0e6e11d45d481e3009e187460b82231ba5078e2e58475044e013c60f83eb04d9052605c803b05921874112864d029202ac12b87ab0d3e187402787b50a3237d401d82d903c60a7c0f4817283c7013c6fa803b044e098c2ee81e302e5098e1138f6315c210d41f8817282930894657822504c60ad407d803b0592193430e869f05d60a3c0a487ab05b10bae07d803b0c3a2a0c132861305b20e1c040822d00d600f216cc2f9056f074435042b58076013c60e8185053339344d2428f8076089c4d2426380760b242668225809e1f6413a41ab87aa1aea0b0d0b701b3181418d40b981b216ac6a0803b0592036405c861d02c2193414784cd0356095c36a8c98835716ac2a580fb0852183c0998519205230b20b0c03b059203640b080b882e713b40d5887882c316ac60f906b02c6058481c86070c3a0fa427290290cfa1eec3fd40d98172013c01d82c901b20894326846923fa25b41138b7f205206140b989a4844b089406c80b900760b2413185471429098e437826481b302e4131828f079e02e4131803b0592193430e84cd01b2095c10b8c9881b300ec06c428f8c3a085c1e3426381720894131900902c616cc1758ec704722ea475f4263844a02e401d82c90c3a1f7c131854704ae0a3c8ed9029245e03f2147c03b0f49098e01d82c9017208943ef80d9844e013c59c80d8844b00ec164825d044a16cc835422584ba00ec113804f055d08162d8906a817300ec164861d044a081414782630c9a16748fe8a1509ea058412b85430172114c3d28590851f089401d82c90c3a098c32685d104ae0a3c149c5ab0f690a3e30e85d102c21ed410b8543245e1e342298fe084eb00ec61e426380760b24131903f23bd098e02787d90b9e00ec112820504ea0584147825707aa1e9417c8262851f2f8423d4275844a1742131c2df0dba3ec2112c25d009e00ec164861d044a19342a8854d174a16cc307822723622692112c25d0076317416442178b623f9a102d00902c6184416c41c390b23c320d5c88b103a22120b9c61d1dad057e6ee8c7881cb247c4b5836b129d037e42388ac81873ce42008f3e810713a427340159c220f0c2df872680070a8c00a861d046e037c31f815f01ca19741308c91010640f40b08003056e030c7ca80370852420a061c01501be039431f82a3046e09840af80831922058430e8003007640f415a90d9044e2c0410b81650d45000e32b8a0106f6158c26280028107020c00a82050546005411b80df01ca182c130815f007646340b9827501863d9c25940c381862604829417380760dec31f8c910c12213c2b940e582be037c00a82a301ca14945a58c9081cb020c07289a9051d03960af80df0c7e00548a0803b06f6039450d884f02e5039600a815f01be08dc8df8845054618744d680e50525057e151801501be057c15a82250cb218240e18c9102c2098c86c8299035612648ef41ab82be0a8c00a82b501be411411286590386098c64890d9053242d40b0865d035600dc3ca82b78f7a12fc8154299844e173c5618b0118060a641838a5c8533196419b89a70b7e2c42131cc9102c208dc31f82b50cb2070c304848104d200ec82d8cb30716126421b8299150e2b0c8ef8d1f08360c541ba8bf708060db4367878e844b0a8c00a815f01be3244101c16104062d2a0d4c1bb0d45057e0af80df0c7e020c151903d051d057e06f8015054615c206fc0150546057c06f81a9044a0ad47ca82630cb21bf43e8908d0f422792131c15f0c7a08942928015046e18740d48bad1f2a058422982a316f60c9413042258106005406f8205a2160a3a0d4c0df0546057c31e903d2275037e00a91bf007645040af8237054620e40d486db103e10c42108eff01bd06a60af82a3002a) (ReplayFast.packedGroup 6 0x1e61d284090842331468e8a91086901de5d48e3880d3008c6618cc500f201a411380771e6e11cc19080cd0f360d6405884f30b620fdc64a85251bbd01de0e68421200636cc0348e39011a146428b8edf1e7e046c0e78f3b07fa0c641e980771f1a08442a5872a84230c0479d8023198633141e084d510ae049479a83051e56320c1154077811a01da0e7c51700f2089c2108023200636cc60284931be2034c01d844d044e0734210802300d238e443f889b11ee0174108890d039e3caa113c3ab00f1073621080791986331420483ab06de1ed2034c4210046330c662806900d616d43da407980f23cdc0118473163d01e676f85171e7e046c21090031b66024c06180791e7200e41c88027008e1a2c348868f0e2e00443638c731d6e3e3424082270f863cd486082e7123d01e679c8421200636cc1d78517085a3b7c79b80c31e82024c66c85530b9e0442011c023021e38e2016cff51b65008e76f80791b6600b479b8cc3198a008c79e8473075e1ed41f583610a8e062a011c08d020e108401180611e720e5469f86910d8e04c471481191e7e0b1479a4061874a48cc204918b1a3a00dc21a4023804602346618cc507a20fac0308ffb0d363cfc3638e2880f300b47fa8f36805b00b40478ede805b00b479e80791d6e32bc0838db31dbe01dc6194079805a3cf40838421015a124479f81211b663b7c08d813100ef152c362402d80ee3adc08384211dbe01e479c838d005a0f441e98f3b024236cc542883b1e7d00b601684210aa204846d940799dbe01dc75b802d020e01e41e880610d361b1c098811b02323cfc79a849f044d01e676f802d020e10841b680610d361b1c098811b02323cfc79a84151a5101de03b84871e7200b408381cd07a201e20e6c02d020e0db403cc06100f21a6a03bc4ad14a200b408381cd0e3a1a6c03b80611e720f441b6c3d3081e3cea0e6c10700f31b1c6198ede80ef0c5c1c6802d19860dc41b68e2b0aa601e42018f3b1e863b7c61980770d860724864911900c23cac1e881cd07963c9a2a8cd3f011a32222a6cdb31a7e263c0c591171c71139624084e48a971a3c2a1c6f91e8115060bd8f408a6708c48178d548a531a4c6354513a0023ada272c483090e3cfc8258eb68967400c6d9449d95d2250a24cca671e7d11ee1ca8469993a34fa22ec3b508420132229c1091892433a228c3971e8111361ce8f408863145c79f442181463cac05088131b65106e62d8c590cc9105e15f84eb207901f603e90672331104e31a863b09a5085e1a98216882339ec6bd818d1d0d0d4e30485b313aa15241a983ed082212a483c441187ba10060248fc120be342c0018bca87f716cc30c80671b9618245c3854887bf1964750905287ab14f41e7c7410bdd0c9615c908085bf000c46982df055600ec47e430d84460c94186439387262d740b443938fe205b21bac2390ef105f65a1890e81f703ec0be40b7816e389a16fc2a711750b162058f4e837319c446141b78c8605943e082c481ab28b406a804f003a007c0dc8831036e399c2c786828373013c5168b0121ce2a1a06ac04f003e035448d86090c02060420b8c030ade33c206ac04f0c0203545e5903d141d03561bd804f0cb2007c0c08a8701aa0e4c1ba40d5809e007c1bd8181150e195c30486010cb20f3c3a989dd106206dc35a8ac320421a0c16f85730ab2087c06a81b913d50f3e1bd804f032a2c021c9c6090c0205bc0ca8d350ae61884580437b809e1a8a1baca7902ee2b22197c32f007622d419bc2a700062332197c00318510c96525922f01ee30da186c31120c610d2183c521017a094c374868508721d3c48843038a4a18d476242eb857600c210ac583042a05dc477871e85c70844171423f8f3e054c8bb412f847e2bcc09742e98c7a4402171c1550d2d0306309860501810b6662f88b085530aa456b8ac0859f0b0431c82ca856b37140234299833206bc6da42759bb63cd40cd8f8884db09b413a8dfb032a36e213ac1ad03263d52136cf7d1ba2066c796426b859200ec1634265807201641fd90c084b3000c4f68a2084af27fc0aa8a52844f04a440741a5834a0e3c1ce8d96842f186410b422582b608cc0dc882915ce1d943b790d30dc60c0c16741e5980212243c941e389960b8a0e1c57f0a3e15820c4c37b0c7632b2089d08703da3fea07ec49f21f5004635887170912100400886a681f703ec07e8113031221642438d7e822736942438d7c81fb0f7c0cf81931d6103ee0e184871d661fdc6c040b9929e19c44a540b78e4609aa055c07f045900c601d82c9015618d401886590c120be40248c051c8a15cc2098a2d188900c601d82c9015618d40898031016e25b429280b904b102de01d82c9015602dc01880b901f6183c31a861d0426308a05bc03100760b240558113009e099411d86130c6a187405b80fd0b92052602789a481fb30ac0c085d30ded02de13284f50476184c31a861d016e17244d240b78302178437b403180760b2408980ab016e02e429287df006102e612b863520be078a018c0b704ae00ec16480ab0c6a187463280b704ae00ec16480ab0c6a18747ac80ab00760b2431a80b9016e095c018861d0ebe03f482f8575209e0bf42ee8a9703ca1ed207ec14904e900c630e875f0c2a14ac01d8031044e1e92018c61d0daa054c01d81490062)) (q (ReplayFast.packedGroup 6 0x3cec1fe838b075a023479c402da02a1a4403980290a863cda014c007004639fc014804b1d6e00d486790a90d8a00b40398c32805b001c0258eb7006a008c73f80a7005a0e2c0138f3b07fa046c02c871b0f6e024c79584a91b6500d624084890069012e0168ff51b663d041cf83971e7a3ce42499232806b48cc79c402d805200b4003811b004639fc0128c6b213e1faa014c0231cfe041c0848076800f3cfc00383f9005100ce0118e7f1e7a116c0138f3b1d6e029c36c80631c71001e79f80071e861064014c4211665001e0288f350232009c79d8059004639fc10580071e6e00d471c8029011e012c016803300f1012e0118e7f006a38e4084808f000e3cdc0288f35041604642188f3d1e7e009c79d80590716012c6d98033072a430479c879918aa3ada025c38b009d00d60038f3708623cf401a8061009636ca030c421072a3ce45d483ed00c100d60288f35041604640138f3b00b2008c73f80351b6600cc012809300f341846354035800e3cdc79f84211986331420587a10762003e1b78ffa800f014479a820b023210c479e80271e7601640118e7f066a116c03a8db3001e00d400380391d6e3ce40318e39009601e41e88bf916aa0eb44134079804e3cec18c80231cfe00bc1a0870f0e2a1c342fc83c1017e13540838e5c80c70f4c18f400f804e3cec02c84311e7a014479a8119041601d46d980231cfe003c0258e39011e0f4c6279130801f009c79d805908623cf40288f350232082c03a8db3001e023c04b8e391e563d0403c870f0e2e018c9068f3880f3009c79d8319004639fc22d802f068a0d0429a83d121c63bda007c0271e76016408c820b00ea36cc18c80231cfe116c01790c12262339c3568713218e1b041a083d107a638e45fc8099020e072403c8c191e56003c8a581bd1e4d01d6019839b0126418405940519e7e1084162404b87161b62020c08f012638e436c8db2804f012c01383ab00a229c479f4027811638e476f80231cfe042403a8f37005e012c02083d1004e36cc8c9855080a33b7c08d808b1c72008c73f808f00960144240849308a63ada045c08b07ce0f946618cc50cc9022e76f804b1b420102028c04b07723014028808a811b1a9c24486b90e4231ca03ac0cd0097023471c83b907c202bc79f8075020e2fe46d9804b01263b7a03ac08d1c7202bc79f83e1080e3cf476f83c9004639fc18a832306523cdc79c845b071a120c03a40af89c6072a046cf3d004639fc02d80291dbe023c084808d1e7e138c7f98f3708b6303c3558eb6811b0ee404680231cfe00a479e808f02360424634813107a202bc3628f37217e047a046cdb3011a012a028c4210756301476f809300a236ca045c3ab075a012e79d8f3d004639fc6d9804b084a0f7425c8f370736116c487404b880e36cc011842102663fcc80b81170116263c0c583a521c63ce40258e3882673cf40118e7f004a3cdc1cd80470d161c5c08fcd2f081e3ce208bc323085a478473e83610a8a062a088cc9d008d03f61f484f106c1034634a806a819b311c1ee80411dbd030e0888f408163045c0118e7f011e114a013c0231cfe02c434c90a9004e1f5c55b8eb70902433a013c5171e72008c73f84211e7e046c013821b1d6e048c75c40419e72101c2108cc3198a01046d983b50a2e10d479f804b1c7201b41098bf88083008c73f84210126030c34886c70082041c084806b1c71010628b80411e7d030e04980231cfe009479c8451008d02c60118e7f07a20f843548e38815f0c8c1d8868080f3025c51b4069814e12243b086a680973b7c0118e7f0842046c047810902621b1475c90a902463adc244821a804f12042448bd11d6d008e0588f3900f201a40118cc3198a1024013804b09e22b5c23b86050c262b1c613838b0a99012e02580d11d6d009e0588f390812012c75b80790046009c057838115ae4002057c02300d201e40588f39065642dc0258512804f1a3438880b11e7201e479b8069004610841c583ad084a10b46d9806b1e823ff40138e39015e0c5419483771e760f4c2bd8342815f02c479c83ad00963adc0568cc3198a02bc30986071d86062a057c0b11e721084204804b1d6e02bc24f80fd191e18f464540af80963adc05681230ff601a428d404b815e01e479b80691e7a1084025838b073601346d9404b81863cfc08f80691e7a12140588f3900f23cdc2108edf009636cc01380b30a521a443638f8d0602268a061c07900d2008c27090b7019902ce0138c6a816301e479b80691e7a008c1c680b108ae13c423b80b301863adc24392350e921c5c0088e2b1e7e1f1479d40c3816213c403c806908ee02cc56b84571e6e0c5c79e838d08b21262058c0b100d23cf403c8f37071a0d8c011842501a23adc24389110946141428688568163008c28980b11e761084011806b1c7201e479b80691e7a0e342438469096502c6011836301a23adc0588ac5018503460119000816301a479e80791e6e0e342438c730e3a1d3425d8aa11e8101e603c84e901623ce40998ff31e7502c603c84f308ea198c0118321015e0d7c06880b115f904ce21084b30046108403c8e1d1c7201a479e847b0906145479f407980d23cf401180791e722ea471c81331e763fd46d984e508f502c668f80d080f302bc034802324660e948c580cd08da01e421489cb0a81) (q (ReplayFast.packedGroup 6 0x2d605a80cd885a030e01d89a2817f16ac30c87b4816b10b401d842a8167063c6ac40b19c6a38f40c68d62815f186485d40a18a2a10a40508d4f186e04b40248a90814310cc285850d0111026e3288c32811b023482e8c9481332bbc9208395090a3f2a046cc951fee0cb42a7408b925e4894448408385e20c4203cc619132d01de7098a1d02aa29a2014c48d005101ce339896280c318ac21c918080bb00ec27884cb20b2448a028c00304b2237c01d8308802f000c1518073002e237c3a786551ffa14dc81e863511c2234c46684ad11a21814301861f11b20dac02887450ce213f427f88dd11aa017446b857d0741017627484e70b56477c1ee907080a30cd419e833911ae35dc467401780a2005c02e88930ce210a4447405d80a2005c15180731122195443f903d0c6a222c3a7888506d6187c30186050a6e220c7fe84ad1126220462983390e7e19c43a2876b111e13f427f83bb110e017444440178546005c030874f0caa3ff429b903d0c6a12b430286030c3e01dc48689291262248c490807901060cd48ef82fe810724341b589210ce21d1449684fd09fe16ac4929071010501e6493857d103101de03082a3207a18042798a5500c20a8c81e86031ffa12b429b874f00ee01e4118808b085222ac49e894b1b82054c0ad91b912bd022e030807700a201e4151853701a640f47fe84ad0c6a19543a78967011619c44b5408b8ee60cbc1b58581046202f42c58dc11d46054c53286710d96258a03cc8c7085206e203bc0610546195401d84291059018600b807304b224bc3d98062802f005c03080730546096484089730ce2022a030c01700c20a8c81e90810c023ff428c881b0069018600b8077054640f43028ffd0c6a14dc32a874f0172146428b806112f6258a030c3d1033a0cbc1b08061086a101c273807909fe02341b5867104f23ed2046c93912ba0ce42cd8fbe80f3250c4a9893512ae162c4a84077854640f43008ffd0b66146460f401787a201cc1518017115a1d3c32a8ffd0a6e40f431a88af1142226c256889f0c0a180c30f88a718a60dac19c873f0e8a19c43b584fd09fe22ac1dd88a3114a017627485ab20e2139a00bc05d011619c4046808b0ce619c41e8807300a20a8c153809904b223144b9803b002e08ec8a3807700f2026c189407980f2096c71a4079854606640d78cb31ab1005e01d805100060a8c12f826100e232cc82f80791aa609bc00b409987a2014400182a30e9e195429b903d0c6a0b7c050803b120630a404c88fa81430f4445f88b9116a02661b583390b0e01c472b8a651ca502361518153054e055c046903d0c06362c45e8bb51185023603982a304b2231401d825f12c2184411d823d0b2d022e03982ab054e25dc1518655118e00ec48540879baa422a03cc003054602b47b38c850c4501de001818080e7000c5314035800600d2028c07304b20a8c81e863500a2018605180a100c1014600184f500a20a8c03982590caa3ff481e84eb0e9e01dc31a8387011203bc6578079065e48bc1f582b680f31794030407785fa03bc17c4075825a312a031c00300c501ce151830f062601440518d2880c71e9c50988c480a30144001808717de00ec3d3842323e613d402882a30006021c1879093062608a45f7803b00c6185c29b918d0fe2061c0c5405180c6108c04080030546096481e8635045a0142031c08717de0204026406180060a8c028c187131d012e36c8f5a808f39e4742818d1af1010e307854508f901067458374806b2c9416c403397d20d72017d1a7185e370a016d1a7074e370a014c8a502aa22f2013c027005238240cf8f24805306b40d08dac804f3e046ec81a71e29008e00391bb1bc1001e76f80070236009c79d80231cfe00a479b802f005a00cc01a838b076a0eac6d98f390126011c3478264806b00a479b80070236009c79d80231cfe010401a8e38808300cc01480431e72010461f9192808710846618cc50085010601680231cfe00a479b802f000e046c0138f3b0082099485f868f008e38ac0258db28087102402183ef08120344021c3f106de421a01ac3d308e100ce01680271e7600a479b800707fa046c02c8f3d00ea36cc01a8033024602d400384fd0ff6146a01ac0271e7601640148f37000e0ff408d802d00ea36cc0118e7f08b60c641c583ad08b23ce2016c007084200d40168db300860132025c0070906117479e4043875a0ed479c84831e7900b603980231cfe00a479b802f004e3cec00383fd005a010c1c580470d1601440258f3880a3008c73f84210756102479e91af1d6e048c044404380523cdc22680290086018c01a848100463cdc00380511e72102461c8387065604542098115207a134a028c0231cfe00bc03980470d16009c79d83fd06c6012e66c80110aa63adc0258f2b199e030a01ac073004639fc0148f37005e009c79d80351d6e01446d9806100c601dc79c9193022101de249844d1221018e6d98f37004639fc79e845b073634dc4874061804639fc0148f37005e009c79d800707fa0e2c023868b0d221c5c3a68c731e720eac8968f3c80a3009c79d80291e6e0c6400380231cfe01441c583ad076a3ce47118f3c80a300d475b804b09523caa025c42103fa07fc79a8c6f1e8500d60148f37004639fc00390cf005a36cc0588e390db2008c73f80a7004e) (ReplayFast.packedGroup 6 0x3f6c46840b5817a010e0ac82550a760f3c378400592321a7c56f8617000a02d42d7891f0b86245c6068043000a16e405a85af15be247c2e18917226630348c686350c2e39142b787b50cae428487940b58266226c0028adf0a62055c48f85c3122e18d48c682a31d5e00ec7ed8039119a08c457389c90e020a2c47286590435001648f8e89000a16bc009891f122a2b7c30b803b0072056405a88e50cb23f6c53b8bf1119a21fc48782310c5a0c1a05acadf0c2e00142d7846f0026245401d803902b20cdc119874b085202d2002c013122a148448f8adf1136045c757803b00720cdc2d288e50cb23f6c4668231000a2b9c48b86350437185c36a831b0bc5036606c8478842b1d3c175418b831646320d2c4f509bd02660d280988407080c2928b4a84230a942994207854e08520ffc65707bd07f615882e283cb1794726410586aa04120f0c52d1e11073e1c587ee839b107418941cb80aa168209dc0ad027506f611b91c883730fd48ad41af85de07840ccc31101de08a20cbc2bf0caa00ea0c5c2bb23aa060e3a7803082fb195c06a8bb282f30c0c823905d0b663da4017414784ea0a646f581971e8d04ce0098914826309cc6114129888645e425f8a4b203e129208fc59317a500162bf800521862c3a08bc91502ae226a088cc2b247d042619d859302b2487c2f641038d2a1c2418840e9984202fe69883911a4d028674c846081333bbc77683911b3101be12a8253000601a611888de8073319c21480391172231c45b8013117a01bc45f80691176026421688b481332d4476e83ba807310a445b842d116a231c1e8801309e222f4037885d117e2314314851f077615f46898765117600e43b8836b132215840bb88b080df21744628c0d00de133445c406f917a21744628c0d0c6a131c19888bb116a164c4104069917a217446283bf116a0eec3b287710afa131c33988b3208622c458788c0807326cc463403789e63342009c6190b5611bc009402584b200ec0314013814200dc6668429085a00dc03789e916fe40a45968111030610b401b806f14521d3c21489e9205218640128039165a0444009809912220e5c24e89470ab236ea012d0290e9e039c0128129009100e604c8a29014207940098099085201bc4f48335006e28a4216811100720e5c1b5896512a624a41a883bd0912362201cc42d006e01bc08884290026026419a80b5122e244c4878919121a148c2aa81470b46120c42f401381320d8c214806f13d20cd401b874f002e28a421680a10c321a8c08880bf0fbe0d6418a8103021200940098069016a00e47e9406986d625944a9892906a20ef401cc4891da9004e0098910804b40a43a780e9216a18e46cf4013807212744a389490f9a3f4c7788e011daa0da408d80250126029c38d806907c605e40094109a0521a8c4f48ea71d2a193464c8109050203a2081c06f085210b401b8a290d46044405f87df205202641b189e90e9e028428d8ffd207213d4175863901d2040c7538109878a1272081c17d0e4e0dac59d4099885201bc4f480370e9e28a421680a102121a8c088819d017e3f0c3ef9029016a127408190391f9218e40748098820710a403789e9021200dc3a785ab085a040c51486a3022206747e18eef017e3a8c6fd849d016a1f7c1ac809301423f2c08d83fd00b2005c7cb82eb176a054c19a8619095a193464c822f022e486453b872719fa149c29183bd0c5e24d208bc269050209f413f8ed31f5a3d5405382070dcd04463a784290b5618648c68c0d0c6a133481b8c9904fe00ba084c5ab020600dc5da842900de27a43a7842d0c3204248c68c0d0c6a133481b8d4b005e40a4685827f00922caa084c0370e9e28a421680a1033a2fdc05f87df0222045c175811f0a3613d4084411f806e1d3c21685ab033a28a45fb80bf022210a43ef811705d6352c08186190c9a18544198108822f28a45fb85ab006e18643da8ffc817f00dc037874f085a0284214811705d602fc7fe4117994a146c27a84f101a5044651480370e9e10b40ce842900de1f7c6b98b7f0306066c741410982fa161c3934103806e18643048603052640e205ac91312320ef448640af91f619cc4a0406f8b56186401b85490c0640e4021c6090f6900de2168037008610a405485ab0852270402180b51452028403780af1596034c6ea8d74815f16ac21489c1008602d421680af1baa199c08440af945216ac21489c117f602ba037c429014210b405a8043020601ba084c0d309a63a92081c91d12de24bc4ac8891118a25dc1ce8397073e3b84398873d0e8e1194245893f01a32b2c4a6406f822203442d58429138204240818433008602d4163806f21123444170850080df01bc0458e5a8223034405a82ca821310a402180a8820728a435185ab0c321a52068c5ab0852270402180171f3a02a64fb896e808710a430c8a2915421a8c02182130b5602d44d190811a22087c1638cf50281010e2148053016a10b401b80a9020603445b3842d0852014c0a980b5002e02840848acb0c82010a084cad11542192c3ce879f0dd6264c42e40438852014c5148aa10d4602842d584f10086146c2a48b9108cd03462148053085a00dc2d580b50c32042427891b501a104267ca842900a610b405a8bcc820710b405a89a30852014c81390e100a600dc068cb8b0205))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc01c810907e6442437787330cd224c4770895a811f3ff40a982bf05460b7401c841f085e320486a81088057475405a800d09023ff415f8137105e00ac12d851b001a120409b8ffd057e00ac0b685c5183e07a4188812d186e47548218df50c2e02d4089882f027a426a015c82f026e04d4047842f001a120428d85c520863ff407591d5016a185c3d781ab030e03ec015830b020601aa015c4d7005602c40598d57033638b2059c1a7016506ae05a835e826f10bc801800d0902146c2e2813523aa185c3d781370a8e199209bc0b5085e0034240851b0b8a137c8ea806d099e023c21690431ffa03ac15f85cf031e3d440068ffd057e337400a81371d463aac2438e6a831f061c35d41378bb642ca09ac08f085e400c09a8349076d04d62178ffd2006410c8ea801f030a023c28d800d0902171421680eb057e185c61d80fb0cca1c2409b83471e3e04d20b0c18f241104de2179003011e0eda09accdd001a3ff415f81350f02398209ac03902b204da047c00d0902146c2e28d8f085a410c7fe91d507160afc30b830102c2061c1d69233003a0cac3f38ee5035630ec4d284d7061619942ea87090d76337400a800114f610440478119026a1b1434782b51ad2063c6b341ab801a120491981610a3617147fe82bf09be417462e4161a3aa0034240841f071102d67fe82bf007202d43b19038816b10942148ffd043206ac10281c32086003424084f301d60afc151816101a600a473080051732384473a82310b3202d20b0c04f043205840069043090213cc07582070c2e485210cc00d090230340ce40b5849a1bbc3b58005016a463c8de893a8357410c006848109e603ac0e184251496013c21486170fea303400684812086061c87a80fb063a333c0d540eb81d6146a102c20503873ff415f81c302d9081e5fe8793090e2fda0e1c5b109e642aa0bbcf5d0e4e3aa205cc0d3019e2e2c80d83531b9502163648ed0801b30347fe80b9057e02140b68207038605dc1c582a32086068c00640858172086410381c302ee02147fe82bf0546410c1c58039110a251c4918945001a15fc07685eb114102e600981c3017108662128176840f05dc04286af040e40e45ea860319c201c42d98e62840f021467a8ffd0386410c0bb838b057e0a8c213800d928e25142bf803911a6251c4a2800d1295070e1df8176836305640aa89f082ef45947fe82a3057e00e482188d302ee45ec3778777128e24442c3894f161e25220bbcffd010a221405d82bf007202f43ef8932810b30340429165128d04760ac833f04a21bbc378876b07a90216129808522ca04748218617207218046e584f51b1e0c3208ed1652086092c129811c810b0214129824b20860efc08ec94b11a6081c450400d82ee08c4318851f02b21ff43b2876f0dea1dc4369827704f6157c0e181b1023a082c2e0821900190216129824b20860efc13085b3010a2f145558bbb1786147c3fe90c31951021611d88d3010a251211dcaa917722f042bf8159047509862b5903884b730ec1af87ae84a710b48b2855304c2094c2a9819c84a73ff40279043003e0614129825b12220afc30b8263152230ec1334263809e13e418e801306c109862a982531222096c1c284f51522013c1ad831c84b7410c32b80d5079a013c24e8bfa84a74254889424b9ffa0afc01c423d809e2a1a11dcb0f218645ca042c15902ee0212117c373070108b606a8b5a845319d4114422ba282297a114c66f0e71060e15d83310305089e0b1825e8437110c656413391822a848b941178f820712084c1170212238c33988f4821323d433888f1085a04cc475821b11da15fc002803b007204240ac88e721962f4c3b788e90de6462c2f682bd1191086e09988eb2426475401c8109000a1d3c0ac88e70b262f4c4744109821223ac099c01311e219c447a41098212045e479866f11e9042601c88f50ce6238c2668991181a2324476851f0bda05642bf917e816b00d425588aa806b00d408488a90a4200142d6889d067602d4298824b02da12342c985390eda1d0408b840f026622846898cbb06c2098c78d4133913a00142408c53113e13343d48c0d06560e1208bc035021222a429080050b26092c24685390eda1d04298816d0b5a22743a788a118a6227c2668c0d0fb6229a084c005006a1d3c4508109114e06742be836b0a62092c0ac816d1e41042601a80170c2e092c0028635181a0c6c256889f067a12342c991ad0ed2077c53b8896816b092c27984f509e213a48d4889d10ee077c44f88a31e5e1cfc3b583bb114e30343a784ad115e098c45084ff087500d612580b50546420401a40b58c2e14c412580b509e2133421481090426182c23b835b009e30ec0ac8a80821313c42988429099a092c06c40b58c2e02d410984290a6200148d48361009e2fca05ac531000a042405a8361235216bc1258593022e12a45f98f8f059e307c28c9038822f00142c98531021202d41b091a90496034c7c78f791d3a33d402782c11be609a40c98a6b05123d3205ac5930c2e13cc6688159016a08cc8c7893b02b20cf43b440b591ce21ec19e80b48213092c06985af0c2e001402781590b26042478184f319a22f2c38382bd19fa2a248c7823311910426002859302b2185c2d7846f2352042405a888d1102221c8b9876d0e6a3b82084c9210212) (ReplayFast.packedGroup 6 0x2cc37d8b09037e03e463d81ee81674714359833513d202cc1d49165030e0b2407680d88167061c35989ef0c0618dc0a882c912d206d407681bb0b9e26dc682820f0f22278a058c4c1037a097a04fceb5062501e64db86ff1c12064c7b0402b8982006c32c8c770cae19742c489e900920be48b290d10c02110c30686091f8e41640c4821b0bae0ea489981a88037110c01584c115ae006c04f863f20ae18fc0018078813f18fc00187b100f3038486c80ca8037006c30d809f016e00ac56b863f0886404426089af0f62038453f40478126025c6eb402b8c36110c31f809f016e006c01580b1008e26bc56b40478b0a0dea015c4f1013e00ac30d863f0036110c80880b702d2011c422847c808f00ac30d863f0036110c80880b702d2027c88f8af506b500ae001801b0056027c05b8047009e2f2c00f8ce322f1011e22186090006186c56b804716b6311425f8b1b018d011e32b86090c7e000c040804d179615cc141828922d100ae1be8ad7016e0d6c22184bf0586392200dc0dd00f2006c6818347088600ac0628a3901d602c431f80030c360084023915102960b2c32d8fab1795011e22180790036340c2608047074a4682023c079003628e407580b1013e18fc7f5807918ee006c6818c6308860d1c01580c5004203ac260863f0006186c0718047029a043c34e81ee808f19640658049186a048200dc079005603ac2608c77013e110c2788477068e02d464880b30036011a059c63f0cb2195c4f4804915a60a148a44047816231dc05b809f0c7e110c30d87e9011e02ca015c4c118ee02dc04f863f0886186c5af80471eea3fbc8d586630cba00ac76c80b281d701e42608c77016e027c31f84430c36037407587e901e62d7c02391ab0cc602ca079c0dd016e027c07587e9228201e42608c770c7e110c30d8c3109f21f8c0a690e101e603c46d8870b0a1e392a079c0eb01ba02dc04f87e900f245046188d031b8e186c075863f00f2027c22180dd016e1fa48a08c310fc605348708cc681d7450403c84c118ee027c31f84430cb6182432b865d1f8e11dc4f480b50092369c179834c81bb01e426084430f62038c5f74079a2f202dc04f863f0886186c03c865b0fd203740a580eb0a5e1e5c56b40dd81ba03ae03c85b5016e110c04f865b0c36447c7b240dd829201e405885b50b5e000c02780d901ea044206cc5cf136e1aea03cc07915ae02dc04f863f088611cc25382ad064210544da835b00362d6c0968e488037110c30d87e91656348400d4079816e027c31f80030886186c0708ad708e601e4065879706b600840a68873175207d2065c65701960c8c5bb40cb979641dc02440b789e2137c25f865d1bfe18241a986570cb2027c00184430c3611dc1a789e9009202dc0638b1b050a0dfc156848f025a42744e68cf4816f012400184430c3602dc063cbcb0c92013205bc0490c122c6c142878a816b006c06540b38a5e26142ae40b1898618fc81c409f95ae09041218021068e0d2c306814f046e18fc221861b097e13c423c817114a2084c8c5913a811f16bc89d40798db2027c0264047868e3dd2015c4c501c218fc023401b81c218fc00d802b008f0e948e3402b898a006e00d8003008e01e439b8473078e00ac069825d21ad01e6023844f01c2090c00e801b0c7e471c3e98511172a023c254848f00f201d2047c0470a2218fc00e801b0fa603848e38415172a02cc058808f20362e2c2a38ba9028102ce22780e10486007431f8b5b1eee01e603c80f2811f011c070863f238e14445ca80b1011e1b6403a8c0d059502c612e804f00e9023e02380d3011e0074070863f238e1444121840f06b647d40278400811f006c1ab8168808f038400e801b0c7e013c023835d2442363406391c70fa6105404786590cb6123c62281c71ee6346a047c0c701c218fc121861b238e113c27b81f103f20a840278075134a0c2c74d82ca80eb113c1218003086e2f2c0fc4047809e113c121863f000618640238437179601e406e40478c32013c0708243003a006c31f804701a638641ab91c70fa63834207919d13aa123c68d40478576004c57d402b8c3203fc2a289bc802b44a4189400d89c20702000c02b1ffa00542788001009e00342409043089202d415f8d8f045e081c02384df01b1011e00a84f10002363c05a86171ffa003424090430892013c01582bf045e081c1118c0d030e03ec5c5900b0fbd00ae30b8001016a00542788a4b024e00ac062905304460c446c7800d0902410c03a402b802a13c400080b51a6e33a483f860b09be3b3200ac01509ea292c6c7802b19ba0274599402b9ffa0004002800d0902013c05a82bf1e3e0d6461c831c802b3034000800d090206747fe82bf000202d400682a3208600543938039000a24a446c893904620ce42578576802b000405a800d20860014015836b0b0e2dfc00a818517d500ae000804f063a001200ac8cf24362342000c82f00561454047802b09e213d48ea8ffd208610b420f842f00020c2c15740019ffa0afc06980b520860c040c385d509ae063c00a806b14f6011c000866b0416046420287dd0395023e7fe82bf001a02d401585152086023c18884e90902028c27884f50cc64754151842d083e07742ea825b23aa37d40a990390c0e180c16d8e630a920cd4058848121f502c6069848102ee)) (q (ReplayFast.packedGroup 6 0x1661188b0a80af13440004019899a0002006c05923f6003c02b808b001a01c4043400d80ba01648fd800f001a13c40348057011602a400c80df00e238c202bc00f00ae01842d791f280d30f3400f801d088e390a030c10117e1015e02b805d12c1015e49f800f00b247ec497889112de00e40ac897c801b016401c890712e6004c4b08159120e25cc009896100b200e4007889123f624bc5d0890912de25f449f847f0216141c2848d83001a132c002831306220cec15182ef00d22b9a007c05d001d014691791c0801f47ec497896101d6014400780bb12c22e8448491fb125e25bc02c803900ae11146c880f101ee04242d488ad1d6a027c18882a311b5015e8fd895900a224bc4b780570eae1ccc7704057a3f602a44ac892f12de3f9426d844109fa0342028c00f017625848fd892f12de24fc19f805112b23cbc81d8b9680a325848fd892f127e0cfc02c800f1e3e02ec4b78521007203dc4bb8109046601842db894c801f25bc4b0852109ea47ec4978cdd00b60144400806f001e24fc19f80a512b202a402b40a582122e8448491fb003225dc052844b197638846c887ed098a10d400f86e4814b47ec497893f00b200e44a684390c56457439783da801f337402d91fb125e003c06e894d014a26fc8f940a592de24bc4ac80a908820f646878fe480df337402d91fb125e25bc32c80f712b202a402b893f1a1a47ca02bc33f20622e5a028ccdd00b625bc4b0852123f624bc02c8039115a037c2d4810901ee01ec05484ad0dae41fc5aa80a4803301640718057017601bc2da90df1baa006430d80cb0211006602c80390466038c0378fe909e6015c05d896f00ba258429081531baa078c00c898d066a25dc3808ae722060142037c15300b200e4076876f0de6036402b80e300b219640378dd5167e47ca037c65901da1d943a8892f00ae02ec071896f19ba03dc0f6895915622e5c49f405782a6016401c805701da1dbc379806e80af03cc084865901c625bc02e896102a6016401c8c17127e015c44886450e52109448e405789e6015c86f40f382a6016401c8ca10dde1dac076842900b200e40a9896f00ba25842908be519421bbc3b580ed084a05ea076c05d12c225bc0a98829125e03ae19d89fb1239038e02e805902d9037619a833b1c4a247206cc10900c64422065c65900b246d434a84f11ba903162bf8fd6816f08dc15c863f0db63ea202ec01323e501664bb867112e619cc41a890880af305c06980671eb5015602a867700aa032c02e80551542015c02c866f10d5015e065805500ae02dc0a9805700aa19bc8a080c502b2201a065c0130195031606580130189032e02a866f0cea21c2062c05d00a902de3e0805d8cde219202cd173211e33fa02bc0550cde208a02ac05700aa1efa02bc6730fc1015602a800109a2133401d80b709ea012c02c805700ba19645618bfb217207fa05bc0550002134401d80b700720004268803b095a185c086846f0f7234cc3e740b780aa000426687c880bb043450a4055816e218c30c805500b211bc42d80cb0eb2031426e84db1092110427e84f100ba21542758128819702dc431801310da21a402c80570f0a032a05bc05510d233fc3c387850e0a02dc062881521ba212202ac6630cb621a402c805500ae21d406c886309be004c3f9886d106e34ea06cc87510d233fc3c386e301ba1fcc2d780d881bb015402b81d8816f02dc02b82cd0c9e0b4c40282350c3a20442378f45237d031605b87e500b2015435e87591a3233b4402829110b502de43480dd100a031405b886319fe1e1c382864f102a0bc443a867114c221b205bc013016e21b206ec05900aa18741fa87b310ea212441e886901ba1cbc1eb40dd80b2015c3a8877d19da34ec67f885b10da218c2d5846e819734ec43a40c58622083406287f310d221d4065886300260366338886c8197015402b815719fe35140ea40c5861e031440282b910220fd4424887500b2015402b8d110f6621b441e88691a761dfc3c287d50e6a27841ec833f10c5031627a805710ea031440a86590196344426f886d10c616340ac85bd10d1032e062819910290316188820d00aa015c32787030cfe03140eb87f2818b193c381878300ae21d402c8d1110da34ec43440b78ce221d205ad10b12d210b401d913e8167007416b875a80f308e40b9402b82ca000c32591f90bd245fa012c03922220422007c4f922f2043c00790ed170e01e2007d1790192043c062802b0036110c30d80b5001e18ec4268025016612a45e58d93016e09246c38143029a48140fa85b31ec902de31d8247097e449a007cad722f2043c00d87ad0056186c2398b8701663fdc25180a30816003a059c0b501660c4c89d40b5803600ac13540b3a2f20324062802b003602cc05a8221009a0b04609825923ad02d68bc80c5016616bc087801b03e60bdc55881ff009102ce27c861b137e087c4ec8eca80f3305c01584df1a2500ae2788b5f00f200ac7a940b1a27207da015c02b0162006c0dc402b816200ac59f913a816301e4260801b0002132203cc07902ba110c6fb407995ae0d1c5578ad7068e3ccc51c8c77003602c40598bf919d601ac03c8245226a006c21e4079803620340c3872d18ee1acc56b8355098245944df81bb00f102ce058801b101a467c51c8ad7068e0d542608c770886) (q (ReplayFast.packedGroup 6 0x2a84684400980d6012403486170c3a018c1c580550bee17fc16582c7061605940108c8d0f3e1e8c37586d100ea0a8403b8c41004a002409740758c2e187416380550c320a240738cd72036409465a818d184101ae30d80490c2e18741c580550cc2197c043806b058e0c2c0b28021191a1e8c368807501a6106c03b812b0cea146c6588e1080ef185c30e82c704d2018c10685f70bfe31d415086e102de06ca03ac6170c3a0b1c01087a30da21e7c3758165191a09a4043830b00c608342fb85ff01de048c63a82a102de009437081b280d70494187400986f2002412740698c2e01fc040806b043a01a4006861d0c32008c30b861d00c632d464f8165058d01ae30b861d00c618641658d091ef6003202ac08b00a901a630c861d1d6a05b202ac0690bee015403586610bf601d42b9405580d2015403b806b0bee17fc14e830b164d01a602a816f04d201dc1808481041a185c034830b0512023c68b8c8d18ea046400680db004242a43d186c50da23e340d9408f80aa185c052406980aa185c0528d0880ab01dc02a861900d2012202ac6170c3a0b1c30c861d00be05b430b8054810f3dac055407780ee3932035c06b0c32185c0dd808700d6185c2e789b71a99022e30b861d00c5021e0358aa10b9e35345f386190c3a021c2e185bb17be29d440480210f3e1d9c06240878c2e341203bc05f0c3218740b68029027101ae30b800d00be01ac30e861902da059465a805f0c321874011406b8c2e1874031861902da0b1c02acc9f0046037a024c6170019011e10b84ef034a0c44871806e807f00fc1b080cf21b500ce5e5875302f900ae33988fe804f3fe40e3806b0161007e0fd801e804719bc03b402193462a8c010843308463bfc68840218026008c0018027098a00740104027800619bc011802b002618fc0198a511a0e10a43598027016e110c50d40338026000c15c8020805710a400986b3085a00740b582a8804f000c2d340238452009c0018165004619bc3258625064a297c0ac802a804f000c0b28023002619bc114864b0c3e189450880270456297c11b82b9109e1d6c5ac402782b600aa011c0130389008621485a6803f0154343401d803a00ec8858986803b00ec30e801d003e008c15d8049010e013c019825d0a2e1ed40f2808b0042031c2ef80991c0e011c13489a5004e0a2414189830d42015408d8405041619ac35b91430eba0bb4281830515d5022e011803b057644ec31e80870c3a012401180330f6a145c15d801d0bbe07842ba856d051214ac5a68f3309a500ce04380490c3a1ed400e801f0066008c15d8087015200ec28b80b30bbe44ea019c087016a012400e80c10066145c6fc8fec8067007c06080230576021c05480b5009e012411b803b0c3a1ed428c81e5011e04fc0a28033092a337404582a0811f02d40478166818f008c15d8afa811f18740248023010e0aec3da803b011d030601d804f003e007401182bb0c3a012404387b503ca026401080c1018e1a8401d8579060a19cc0728f7c818f008c01d804f003a187402480870f6a0794141826d01ca19cc65f40c180460aec00640a98c0a18fc05440b580460aec01d8988816715d42b682890c1e2d34054c11509a5021e027801f003a0c72024c04f003e00742ca40338f6a0a7c89540238046004c0244023803e013c001801d02be411401180c9006642d426940339922007c001801d009e057c5e5861d2316021c1098032810f18fc11b861d109e04c2011cc91208a007c001801d009e057c5e5861d0a321ed401180870093321c0244087803a007c6488003009e2f2c822815f0a3218743da8023216a00ca024c003003e00740e790b519a60082011c2370006004c2ef881b21fe213c0118ad7107202d2019c17b1f1e378c7cb401f803e007402780490c7a00cc04382892395021e292863d046e000c5e58b7b208a08dc30e879708da2c844fe4033809218f4027801d046e187400181e100662f2c12f86a501663192019c049003a007c1448ab5064e1824019804905d22bea024c04922162bea024c087009e187488580130b0a1a8c02480c9051d012602786a3003e004c11b87370b9611d4214813b184a18fc02440878026007c822828d221608dc02785850d4618743cb8032809318743cb8f3318c9007e00f82370092267c12f90b502fe18f4001804f1796007411b861d01ae021c01f82030cce134c8528f9e810f08dc53780b2809308dc024829b052e416c6c54049a16a08dc12f804905ea298457d4049846e416c0278003007630d48268049211a263a024c04f1796089c1b780fd224500860b2858712d1007e15d8a9f00190076010801f003a08dc195861d0652021c0248b2b065a26f40ce408780420cb4195801d003e08dc30e8003010e031c4de8b2b0339021e00e82370c3a0a1c8428ca280eb127c249851a804300ec03a8409192a30e4043861d01520acc52d849b01820082054cc95187208dc2968565164e0384010407580ea10247d7812500760bea052c1650019022e14182bb001a13b46fe4087a0fa2d6a03ac075057610cc57d4075810e325461c804f0c3a01d40bf8020810f358464a8c390006013c5e5861d00ea08dc4cf849b1d86097a038c33f02b2005c08e85f10be614f476e846280df16cc1a9843e80d31f04789406182b2047a02ec67312b5) (ReplayFast.packedGroup 6 0x2a007c00b09de0fec27a84df002616cc02b800f23ee014c16a806e801f002c08284f509be058c7ad86af03ce0052005d0d90016003c188812517dd0056189831100ae354458080650cf631f45258623098a32c4643400f8016015c10f800f0c0218240d48015075612c200aca4b17de14342e2400f801613d402e81e900ae009400b80988017009427a804f002e003c0158015057a002c0f58033183d002e27a803b002a0064047804f00162c0435181a11501002e1888015000213d402780190076023c2638017001e00ac15e864d00ca022c00590d101ee26940c0845500e9005627a804f0076005c007802b00ca072418082c7007a0c4400a87cb1dfe0fe400f80671349007e0488a5d06662c045438a0d0bb2025c00f403d801e013c10f81eb01220202015c4f506262f2c0f5805c801f00ec01281a3245e029401e802b0032003a01ed15f20a606bc8e08f5f1b22027c75a8311050e021c01e40a5807633748af80ce813303d400740258f66009204ac5b509e60172030c0050b26056419d80611e3a3fd46d54061812a05640028593067614fc3b786f30ed61e8c00b8061072a47e41e885311e3a0d84266800c812b0014030839502b2164c7914061800a05642c9833b00c23c849198f1c80c305640028593067614c404a80050b26056419d8f1d02b200142c9833b0a7e1dac3d1876f0de60f442988ff500c102561e88f1d092e0d82030c005002e018410091f9001901868b381d28087010c030801312e901862688005098e258c030894e808713440028043067224c2021c01709a2001426384cd095a24c44a7859918a6486c39f80e50e660f6c02d8043017633741e14043808631344b1815302aa2d5c4574009801202e2047c0090725022e004920a810f0024313403d801200f2040c0090d2901fe0048b4480fb0024109407780121b52005c009001501d60048a3480d7002453b40698012320a033c009053d0176004866480ab19e44ba404b801246d201fc15904ad00ae08b89a2804b00242da80371b96019c5ae81691d7d0046015803f07a2015400084ad004a00ec0088069000a13d426384cd0096005c46a8039126a250c118863318a610e43a186f30e3e228c4aa8b1512a2004c26f8033039900fe4928009002200fc35f805c807f002402a8011004a01a401f8af113e6254201fc06b0002133401d84f5009600fc5b8807700e900fe00084cd09ea00ec52a85b500ce00fc06a8adc80ef002427a830b041207345224075801213d418890071646470411687090cc901ae00084cd007613d402591fd07f607345b8830b164608b202ec025002e015400880692226013c5e586a300d61bf4116875300ba38ca035c01300d2009400281870b2608f45e38aac80d301547ed802a804b0154268800112b610b401240638c6a062c504405f80122bc2018c01d0061017610f807c802300440154049867a0012008c01100a900de004803680233f6c008800d009200e45818001098e133402b8005095a017455389bb17122ec41188017002643c419e8bae80bb2c0c0008057095a017444388d512ae08c40098dc112a2056c01a405d8002133449a404980aa01242688001152a10b4024405580220032024c03b005700ac4ad402580ba2a3a008c66f12b5002686c806300120124008400980120094008c009095a00140088c1100aa3082008c0110c32186c6cd40098012017c60d40098c32186c024800900be1e6c6914009800a0e7400485171a85012602480050c32186c1b0807e80bf145c004404988520042004c0630c3618640048d9b00210026031805f002201a4002839d0722002432f80490bce34c40c9819f19ae210c65a4069801233cc0d68d2680c710b4008405f802217dc2fe806300d2306c252805e80d3004430b861b196212b403180110c32185c30d861d104a0d8c1d5800508520d840458c11181613ec163816500421c941d140638022185c30d8063183632c424980110c32186c2168429000a0d840348c2080c7004430d861d00be12041b38bf5015a033a02fc6170c3610b43334049801233ea008c05f009206b400880490012069c64d405f80920024603801103422ffa02ac399073a306a024c0110012308467d819f19690096002806300ed004602f801100aa186430b861d004a0032008c0550012198430c865f184233ec00880750835004603580110756350c1b384810c2e186c024401180d60e2c02a86610cbe30841db80810836004463a80870012186432f861d027e0a249078f7302d9021e004808719f502060048cfb0c3201d642980868023002467d80951a622c6434580110a2e351a035c00500d6002430c861d081201d46108cfb18760e0c0408569010f064c66b40818bf617dc1ff856e80eb186430b817a80c7186430d83a50f35017e00486190c36197c30e816d1876337c1af83ed016101560458c0b1a1200240d68cee8013015400486190c2e18742548c2102f62a8402f816d01be2ffa02ac06300aa48cc03a40638012001402a86170c36018c69883951449018e30d8009000a015430b839f072e018a03fc069017d01de1cf839b1a4d01d6004800500aa185c30d866709a6348c1ce8d4280d703a4034c06904e23052034c38f072e3042031c4d31a5901262068774804b06dc0e240098092185c30e80630012)))) (q (q (ReplayFast.packedGroup 6 0x3e6068002801b0004008890b007222bc084822512e1002e05780018006015c00f8001001a010a000c01f001a007c0128217000601a40128001003e16cc027802100820064005802f1c22034c15e82a3011212b4016818700ca054c25b800f15322de40238ec8804b000c010802f00d20a8c0448001095a0094014823121e2003c0248b728053000c0208019001600bc0348e11057a01bc0444025803e013404a4021801600bc447401f801600bc00f80130042010c4478003005e01a415e82a30112000425690f1096e08c40aa89d6804300bc00f8013003224f419a80410032002c017801f00263844069800f00420144019892d1d4616c48d3808c8043000c00080410032002c0178069003e004c708802101a60af43a78caf005235ec82e8179006e0e146b94021866a007c009802f011200640a981550d96280c00789f4803f00bc044801f0042056401f8155001e286404581b08043000c00f804102da006400580d3000200840158033195e359a010c04102da006400580d3004a39ea00fc003008201a40b680190016034c15e800105460224010804b076639a400f8e7b173239d404281de803f000c03480410032002c06982bd0056060400f404b8082006400580d31ce600ac78e40298082006400580d31ace00ac6d540218006002c03482bd0546022400084ad00820a5401f914f0f8d002e001802500b2002c02b800100d21d3c01782bd05460224256802111ba22ac4ba894b046245ec0aa862d08721bcc05085f5066a003c024851d125a35dc4af4021800601a402b804f001600943a7804d057a010400c801322260d840b68029004239cc78e8da31e3e021c025819b1872060477c40598006002c034804d00ae009415e80890032010c00991130042234449b893b00b2227a021c02f003224f2017c02f00321dca01fc0890082006401f402f800600040268089008219c40218095004a19c4457800300d219c400082a3011212b40aa82550de21d0422f84390e9e253a016c00300d20af400c802f000601a415e802d000101a6001805700064634001903d0c6e01a40208019004a005c069806680df2a640388ab280d3002c1899005002e01bc18984a9179613d4034408b800616b40268f028113010401c4087808200647a5406da316000a032c411003f058400f402b805600f470880131ce90136001800109a2000c32e865b082e19647ed804d0d460194005808717ee00dc5f987a1170d019600c80d300da1c1c0098064809b12a421e804c80db00640368706810f000c7ed8601207a0d8c06a800b009e1a0c20483b916b61d4c68d40839f0600cc7c44079a31a000a003c0030caa001c031c041003600740e84007800e01060cb8002800f000c00d800705f2195400e400780360104003905f204a051a00dd10b0005001e0208003002e3dc40318df50036001a020c77b000500ee3a78002803b013c001801d010e18dc1758083007601e44c780a30081021e0018083010e060c5c740878006097481e40838006085460440819ffa000a03bc31b000501d600b82548043008436f40679d2a019c7478a651d22012c0278d6c80cf00dc0ce8e90804b01bc03a800d00ea004c012801900ce01dc1b0803b02da00a473a803d00423c7203ac019007600943c0406f80ae000a036c03b1cea00f43514067804a0402032c03b1c2200ac3514025817633740058065013a0094724806c80cb02ec0058a9b19b9006600c800280bb19cc4b5405389a6104c81e400586ca0012028c39100090116022800480970e5c00240478b0e001201ec593000900de1c7800480670e74002402b8b320012013c0170acd009609286ec8047005c26c40218a62178a00fcd67033639ba006c5af0016087c21484230866022404180268007000c006401b832a3e2200ac0170212442401c40038006004c551400380060712008cbdb143a2b5458681fd14d1000e008800310110046008880902ca00843cf876700461acc0a991731e91004640480250022111c309801f002a0ae416b401590120594010879f0ece008c35981530029004640480230d6600843cf876702ca00440a9853f066a009419d87e7000900563758014802319d4012801f00221964011801b096a0594359815300421e7c3b39173167e2df200dc01f0cee008c00d40118cee008c00f80110037002c8e94011804612d435981650042054c3cf876722e62df425a8023004a007c33b91d3137e0c94008866f1599004600884b500421e7c3368025003e006c011802b149a2144523402b804612d4359823f0041009640480250c86287c0b280210f3e1d9c0158153004a11ac33b802323a500ae01186b2804b008c07a80210f3e1d9c0b2815322e644140a9802302ca00843cf906d067e1d9c8b9892a8047009440480210f3e1bac01191e500460564404816500421e7c3b391730cde2b62012c037003d008e01184250185008e40480210f46059400f85b5118220ac66a821f0e76403200fc66f0046288c00f80cd13461f040118165000600843cf8c611181008e4d187c100421e7c3b381650a6245cc0a991410045007e51389a30f820594010879f0ece19bc33a917517d900563448132801f0ce4002400b89ea002c2d9801309be0fec277804b001e014402386d9002a079c1898b01190e19ea00ac4f512fe) (ReplayFast.packedGroup 4 0x1043b584a0806f00c432c807d00a100c601c8029017a19cc01b40298072031401c81590ede1bcc03a40238afe147c011401980021d5200bc00b000301dc000842d00a1001633985c30065000600080048023005c626400980520012003c01300a10016008806d21f60204026806d0032014c00b80810032001c0048005078600e43398058800b020465780070102006400480d300623a34736806d009a01941c38e911cca35b4049803901ca145c7498489008e251c4698211000a05d2018c0070102006400480d300da0134018801700cd00c61e18b9905ca016401c4009810201340278081003201b4026800900d6014c0c38069131d002600b81070012015c8568081009a020c6ed40098102145c856801700da0134919800900ae376c7608f871d1a3e147738045014e122404d87888013020400c80071e960134652800900f206140c84001809600c4000405580aa00ba001c18b000500d601a800280030004167406980020792032c0011ec501660008dee80af00040e84051800220b2026c4d10005012e31b8002808f000447e4043800223ea020c00111f100fe0008900806f000443e403380022412017c001121500b6000890280570004465402980020b02012c001113100865728002803f47540014019899a000a008d0b50005)) (q (ReplayFast.packedGroup 3 0x2e9a010c001173900460008ace8017000400b8039002a008400580bd00920144004800f095a00440ad80348013002402e40219d7a005200fc0350071005e0398015802a10a40284015802a002400f802c802b002400a84ad001e00b200ac03f008200542908032802b0004021803b008e00f4664400980120054028801312c500563398007007e002600b8009007200a405d8e3b002a22bc01784bd00aa04242d7806a802b00bc2bf851f03b6016c66e4009801200e42988031006e05b400a805f0ce601040108060802b00dc01c8159002a19cc377898b004900de01880290176437c01c81590afe00dc00a86730dde) (q (ReplayFast.packedGroup 2 0x4240178005005500260318000800f001c001c0030001001e02e86730002007400d810905a22382002c0050045000600380170002072400f8050800300543398009001e12b4005807b000201240064001803200240058039001e12b40128021000200f4013807f002100260048014804b19cc00a40018002) (ReplayFast.packedGroup 0 0x144216800700a2000400e801b0026000c004803f005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32493 : (runProg 6 (evenMask 217) (s32493,get4 s32493 0) p32493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h66 h76 h77 h80 h84 h87 h94 h104 h112 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have good : Claims4 f s32493 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4303,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1141 7),(R Z5273 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z5976,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),(R Z6872 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4740 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,(R Z5430 u127 127),Z1370,Z1370⟩,⟨Z2189,(R Z6304 u80 80),Z2189,Z2189⟩,⟨Z3321,Z7098,Z3321,Z3321⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R (R Z4832 u12 12) u76 76),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1606,(R Z5628 u117 117),Z1606,Z1606⟩,⟨(R Z2423 u48 48),Z6538,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3593,Z7500,Z3593,Z3593⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z4931,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1813,(R (R Z5749 u117 117) u127 127),Z1813,Z1813⟩,⟨Z2672,Z6753,Z2672,Z2672⟩,⟨Z3805,(R Z7732 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4466 u127 127),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1224,(R Z5308 u117 117),Z1224,Z1224⟩,⟨(R u104 Z2062 104),(R Z6022 u116 116),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u57 Z3019 57),Z6897,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4775 u12 12) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1393,Z5465,Z1393,Z1393⟩,⟨Z2236,Z6366,Z2236,Z2236⟩,⟨Z3385,Z7155,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4849 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z5655,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),Z6606,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,(R Z7550 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z983 20),(R Z4990 u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1839 u40 40),Z5781,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2738,Z6796,Z2738,Z2738⟩,⟨Z3861,Z7765,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4554,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1276 121),Z5361,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z6076,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3069 u127 127),Z6978,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z466 u12 12),(R (R (R Z4795 u12 12) u76 76) u117 117),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5512,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2270,Z6408,Z2270,Z2270⟩,⟨Z3469,Z7248,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R Z5694 u117 117),Z1734,Z1734⟩,⟨Z2592,Z6672,Z2592,Z2592⟩,⟨Z3713,(R Z7595 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5046 u127 127),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z1893,(R Z5811 u117 117),Z1893,Z1893⟩,⟨Z2831,Z6817,Z2831,Z2831⟩,⟨(R (R Z4002 u12 12) u76 76),(R Z7817 u116 116),(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z269,Z4686,Z269,Z269⟩,⟨(R Z1337 u94 94),(R Z5393 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2160 u58 58),Z6180,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3205 126),Z7039,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z535,(R (R (R Z4812 u12 12) u76 76) u127 127),Z535,Z535⟩,⟨Z1557,Z5596,Z1557,Z1557⟩,⟨(R u77 Z2334 77),Z6460,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3533,(R Z7416 u80 80),Z3533,Z3533⟩⟩,⟨⟨Z899,(R (R Z4892 u12 12) u76 76),Z899,Z899⟩,⟨(R Z1764 u66 66),Z5715,(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨Z2637,Z6724,Z2637,Z2637⟩,⟨Z3757,(R Z7632 u116 116),Z3757,Z3757⟩⟩,⟨⟨Z1106,Z5242,Z1106,Z1106⟩,⟨(R u104 Z1954 104),(R Z5862 u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2908,Z6844,Z2908,Z2908⟩,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4318,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1148 7),Z5277,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5988,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2958 121),(R Z6883 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R Z4745 u12 12) u76 76),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1375,Z5438,Z1375,Z1375⟩,⟨Z2207,(R Z6328 u80 80),Z2207,Z2207⟩,⟨Z3339,Z7121,Z3339,Z3339⟩⟩,⟨⟨Z663,(R (R Z4836 u12 12) u76 76),Z663,Z663⟩,⟨(R u64 Z1625 64),(R Z5639 u117 117),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u112 Z2431 112),(R Z6562 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3610,Z7512,Z3610,Z3610⟩⟩,⟨⟨(R u20 Z971 20),(R Z4936 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1817,Z5753,Z1817,Z1817⟩,⟨Z2677,Z6758,Z2677,Z2677⟩,⟨Z3823,(R Z7739 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4490,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5312 u127 127),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6032,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u57 Z3029 57),Z6904,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1398,Z5478,Z1398,Z1398⟩,⟨Z2240,Z6374,Z2240,Z2240⟩,⟨Z3412,Z7167,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4854 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z5662 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),Z6626,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,(R Z7576 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u20 Z987 20),Z5000,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1848,Z5786,Z1848,Z1848⟩,⟨(R (R Z2744 u54 54) u61 61),Z6802,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3866,Z7778,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z4583,(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨Z1282,Z5367,Z1282,Z1282⟩,⟨(R u121 Z2119 121),Z6100,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3091,(R Z6990 u116 116),Z3091,Z3091⟩⟩,⟨⟨Z485,(R (R Z4799 u12 12) u76 76),Z485,Z485⟩,⟨(R (R Z1445 u76 76) u84 84),Z5527,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2276,Z6418,Z2276,Z2276⟩,⟨Z3500,Z7261,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,(R Z5698 u117 117),Z1741,Z1741⟩,⟨(R Z2607 u116 116),(R Z6704 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3725,Z7605,Z3725,Z3725⟩⟩,⟨⟨Z1076,(R Z5056 u127 127),Z1076,Z1076⟩,⟨(R (R Z1920 u69 69) u117 117),Z5826,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2848,Z6823,Z2848,Z2848⟩,⟨(R (R Z4011 u12 12) u76 76),(R Z7828 u116 116),(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4715 u117 117),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1341,(R Z5407 u127 127),Z1341,Z1341⟩,⟨Z2166,Z6200,Z2166,Z2166⟩,⟨(R u64 Z3221 64),Z7050,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4817 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1566,Z5602,Z1566,Z1566⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6486 u116 116),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3563,(R (R Z7451 u80 80) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R Z4896 u12 12) u76 76),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z1771,(R Z5724 u127 127),Z1771,Z1771⟩,⟨Z2658,Z6735,Z2658,Z2658⟩,⟨Z3778,(R Z7650 u116 116),Z3778,Z3778⟩⟩,⟨⟨Z1115,Z5252,Z1115,Z1115⟩,⟨(R u104 Z1961 104),(R Z5868 u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2939 57),Z6849,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4363,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z1193 20),(R Z5284 u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2018 71),Z5998,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z6888,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4749 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1379,Z5448,Z1379,Z1379⟩,⟨Z2222,(R Z6348 u80 80),Z2222,Z2222⟩,⟨Z3355,Z7130,Z3355,Z3355⟩⟩,⟨⟨Z696,(R (R Z4840 u12 12) u76 76),Z696,Z696⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5644,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2453 u127 127),Z6580,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3633,Z7518,Z3633,Z3633⟩⟩,⟨⟨(R u20 Z975 20),Z4947,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1822,Z5766,Z1822,Z1822⟩,⟨(R u20 Z2681 20),(R Z6780 u80 80),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3833,Z7747,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z88,Z4514,Z88,Z88⟩,⟨(R u57 Z1239 57),(R Z5326 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2075 104),Z6046,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u57 Z3033 57),Z6953,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4784 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u20 Z1405 20),(R Z5487 u127 127),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2245,Z6390,Z2245,Z2245⟩,⟨Z3422,Z7202,Z3422,Z3422⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R (R Z4858 u12 12) u76 76) u127 127),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u65 Z1704 65),(R Z5668 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R Z6646 u116 116),Z2560,Z2560⟩,⟨Z3674,Z7584,Z3674,Z3674⟩⟩,⟨⟨(R u20 Z992 20),Z5010,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u104 Z1857 104),Z5793,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 Z2815 126),Z6807,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3886,Z7793,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4610,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1312 u58 58),Z5374,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2126 121),Z6136,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7013,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z491 u66 66),(R (R Z4803 u12 12) u76 76),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u61 61),(R Z5558 u127 127),(R (R (R Z1470 u13 13) u30 30) u61 61),(R (R (R Z1470 u13 13) u30 30) u61 61)⟩,⟨(R u112 Z2285 112),Z6426,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3512,Z7275,Z3512,Z3512⟩⟩,⟨⟨Z859,(R (R Z4877 u12 12) u76 76),Z859,Z859⟩,⟨Z1749,(R Z5702 u117 117),Z1749,Z1749⟩,⟨(R Z2612 u116 116),Z6713,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3733,Z7614,Z3733,Z3733⟩⟩,⟨⟨Z1088,(R Z5207 u127 127),Z1088,Z1088⟩,⟨Z1924,(R Z5837 u127 127),Z1924,Z1924⟩,⟨(R (R Z2874 u87 87) u117 117),Z6832,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨(R (R Z4026 u12 12) u76 76),(R Z7838 u116 116),(R (R Z4026 u12 12) u76 76),(R (R Z4026 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4727 u127 127),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1355,(R (R Z5414 u117 117) u127 127),Z1355,Z1355⟩,⟨Z2175,Z6212,Z2175,Z2175⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7086,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u77 Z629 77),(R (R Z4823 u12 12) u76 76),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1582,Z5609,Z1582,Z1582⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6500,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3569,(R (R Z7477 u80 80) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u20 Z918 20),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1789,(R Z5739 u117 117),Z1789,Z1789⟩,⟨(R Z2662 u116 116),Z6740,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3784,Z7688,Z3784,Z3784⟩⟩,⟨⟨(R Z1124 u94 94),Z5262,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z1966 104),(R Z5872 u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2946 57),Z6860,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1201 20),Z5300,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u71 Z2023 71),Z6008,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6892,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4771 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1389,Z5461,Z1389,Z1389⟩,⟨Z2228,Z6356,Z2228,Z2228⟩,⟨Z3375,Z7148,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R (R Z5649 u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z6596 u116 116),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3644,(R Z7529 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u20 Z979 20),Z4961,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1832,Z5776,Z1832,Z1832⟩,⟨(R u20 Z2685 20),(R (R Z6791 u80 80) u116 116),(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3841,Z7753,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1268 121),Z5350,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),Z6060,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),Z6961,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4789 u12 12) u76 76),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1421,(R (R Z5505 u117 117) u127 127),Z1421,Z1421⟩,⟨(R (R Z2265 u12 12) u48 48),Z6398,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨Z3430,Z7220,Z3430,Z3430⟩⟩,⟨⟨Z811,(R (R Z4863 u12 12) u76 76),Z811,Z811⟩,⟨Z1723,(R Z5683 u117 117),Z1723,Z1723⟩,⟨(R (R Z2582 u54 54) u58 58),Z6660,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3707,Z7590,Z3707,Z3707⟩⟩,⟨⟨Z1032,(R Z5020 u127 127),Z1032,Z1032⟩,⟨Z1871,Z5804,Z1871,Z1871⟩,⟨Z2825,Z6811,Z2825,Z2825⟩,⟨(R (R Z3975 u12 12) u76 76),(R Z7806 u116 116),(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4639,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1317,(R Z5381 u127 127),Z1317,Z1317⟩,⟨Z2140,(R Z6162 u116 116),Z2140,Z2140⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7024,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4808 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u77 Z1487 77),(R (R Z5583 u117 117) u127 127),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R (R (R Z2318 u13 13) u46 46) u61 61),(R Z6444 u116 116),(R (R (R Z2318 u13 13) u46 46) u61 61),(R (R (R Z2318 u13 13) u46 46) u61 61)⟩,⟨Z3525,(R Z7398 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z4881 u12 12) u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1760 u66 66),(R Z5707 u127 127),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2623,Z6718,Z2623,Z2623⟩,⟨Z3739,Z7622,Z3739,Z3739⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5220,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5858 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2878,Z6838,Z2878,Z2878⟩,⟨(R (R Z4038 u12 12) u76 76),(R Z7851 u116 116),(R (R Z4038 u12 12) u76 76),(R (R Z4038 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4736 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1364,Z5419,Z1364,Z1364⟩,⟨Z2185,Z6232,Z2185,Z2185⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7092,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u77 Z641 77),(R (R Z4827 u12 12) u76 76),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5617,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u126 Z2393 126),Z6524,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3575,Z7494,Z3575,Z3575⟩⟩,⟨⟨Z930,Z4921,Z930,Z930⟩,⟨Z1797,Z5744,Z1797,Z1797⟩,⟨Z2667,Z6745,Z2667,Z2667⟩,⟨Z3792,(R Z7710 u116 116),Z3792,Z3792⟩⟩,⟨⟨(R u7 Z1132 7),(R Z5267 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,Z5962,Z1977,Z1977⟩,⟨(R u121 Z2950 121),Z6866,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4306,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1143 7),Z5274,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z5980,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z6878,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4741 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1372,Z5431,Z1372,Z1372⟩,⟨Z2194,(R Z6308 u80 80),Z2194,Z2194⟩,⟨Z3322,Z7100,Z3322,Z3322⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R (R Z4833 u12 12) u76 76),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1611,Z5629,Z1611,Z1611⟩,⟨(R Z2426 u48 48),Z6542,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3594,Z7506,Z3594,Z3594⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z4933 u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1814,Z5750,Z1814,Z1814⟩,⟨(R u20 Z2673 20),Z6755,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3806,Z7733,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4467 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1228,(R (R Z5309 u117 117) u127 127),Z1228,Z1228⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z6024 u116 116),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u57 Z3020 57),Z6898,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4776 u12 12) u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1394,Z5471,Z1394,Z1394⟩,⟨Z2237,Z6368,Z2237,Z2237⟩,⟨Z3386,(R Z7156 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R Z4850 u12 12) u76 76),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R u65 Z1692 65),Z5658,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z6614,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3653,(R Z7562 u116 116),Z3653,Z3653⟩⟩,⟨⟨(R u20 Z984 20),Z4991,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1843 u40 40),(R Z5782 u127 127),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6798,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3862,(R Z7768 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z141,Z4566,Z141,Z141⟩,⟨(R u121 Z1277 121),(R Z5362 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),Z6090,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,(R Z6980 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z472,(R (R Z4796 u12 12) u76 76),Z472,Z472⟩,⟨(R Z1442 u84 84),Z5513,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2271,Z6410,Z2271,Z2271⟩,⟨Z3470,(R Z7255 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4868 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,Z5695,Z1735,Z1735⟩,⟨Z2593,(R Z6694 u116 116),Z2593,Z2593⟩,⟨Z3715,Z7596,Z3715,Z3715⟩⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5052 u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z1894,(R (R Z5813 u117 117) u127 127),Z1894,Z1894⟩,⟨Z2836,Z6818,Z2836,Z2836⟩,⟨(R (R Z4003 u12 12) u76 76),(R Z7821 u116 116),(R (R Z4003 u12 12) u76 76),(R (R Z4003 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z270,Z4687,Z270,Z270⟩,⟨Z1338,Z5395,Z1338,Z1338⟩,⟨(R (R Z2161 u46 46) u58 58),Z6184,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z7042,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z538,(R (R Z4813 u12 12) u76 76),Z538,Z538⟩,⟨Z1558,(R Z5597 u127 127),Z1558,Z1558⟩,⟨(R u77 Z2336 77),Z6468,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3534,(R (R Z7421 u80 80) u116 116),Z3534,Z3534⟩⟩,⟨⟨Z908,(R (R (R Z4893 u12 12) u76 76) u127 127),Z908,Z908⟩,⟨Z1765,(R Z5716 u127 127),Z1765,Z1765⟩,⟨Z2652,(R Z6729 u116 116),Z2652,Z2652⟩,⟨Z3763,Z7637,Z3763,Z3763⟩⟩,⟨⟨Z1108,Z5245,Z1108,Z1108⟩,⟨Z1957,(R Z5864 u117 117),Z1957,Z1957⟩,⟨(R u104 Z2914 104),(R Z6846 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4334,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1149 7),Z5279,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5990,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2959 121),Z6884,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z334,(R (R Z4746 u12 12) u76 76),Z334,Z334⟩,⟨Z1376,Z5441,Z1376,Z1376⟩,⟨Z2210,(R Z6340 u80 80),Z2210,Z2210⟩,⟨Z3351,(R Z7126 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z4837 u12 12) u76 76) u127 127),(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨Z1637,Z5641,Z1637,Z1637⟩,⟨(R u112 Z2432 112),Z6568,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3613,Z7514,Z3613,Z3613⟩⟩,⟨⟨(R u20 Z972 20),Z4940,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1818,Z5759,Z1818,Z1818⟩,⟨Z2678,Z6760,Z2678,Z2678⟩,⟨Z3824,Z7741,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4503,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1232 u87 87),Z5316,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6036,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u57 Z3030 57),(R Z6915 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4781 u12 12) u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u20 Z1399 20),(R Z5480 u127 127),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2241,Z6376,Z2241,Z2241⟩,⟨Z3413,(R Z7168 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z5663,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z6632,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,Z7578,Z3665,Z3665⟩⟩,⟨⟨(R u20 Z988 20),(R Z5001 u127 127),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u104 Z1849 104),(R Z5787 u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u126 Z2809 126),(R Z6804 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3868,Z7779,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4598,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨Z1288,Z5371,Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z6104,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3095 u58 58),(R Z6999 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R Z487 u66 66) u76 76),(R (R Z4800 u12 12) u76 76),(R (R Z487 u66 66) u76 76),(R (R Z487 u66 66) u76 76)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5531 u127 127),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u112 Z2279 112),Z6420,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3501,Z7262,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4873 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,Z5699,Z1743,Z1743⟩,⟨(R Z2608 u116 116),Z6708,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3727,Z7609,Z3727,Z3727⟩⟩,⟨⟨Z1077,Z5193,Z1077,Z1077⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R Z5834 u117 117) u127 127),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2850,Z6825,Z2850,Z2850⟩,⟨(R (R Z4014 u12 12) u76 76),(R Z7830 u116 116),(R (R Z4014 u12 12) u76 76),(R (R Z4014 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4719 u117 117) u127 127),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1346,(R Z5408 u117 117),Z1346,Z1346⟩,⟨Z2167,Z6202,Z2167,Z2167⟩,⟨Z3231,(R Z7051 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4820 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1574,Z5606,Z1574,Z1574⟩,⟨(R u126 Z2380 126),(R Z6488 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3564,(R Z7461 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R Z915 u66 66),(R (R (R Z4897 u12 12) u76 76) u127 127),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1773,Z5730,Z1773,Z1773⟩,⟨Z2659,Z6737,Z2659,Z2659⟩,⟨Z3780,(R Z7665 u116 116),Z3780,Z3780⟩⟩,⟨⟨Z1118,Z5253,Z1118,Z1118⟩,⟨(R u104 Z1962 104),(R Z5869 u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2940 57),(R Z6854 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4411,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1194 20),Z5290,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u71 Z2019 71),Z6000,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),Z6889,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1384,(R Z5453 u127 127),Z1384,Z1384⟩,⟨Z2224,Z6350,Z2224,Z2224⟩,⟨Z3359,Z7134,Z3359,Z3359⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4841 u12 12) u76 76),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5646 u127 127),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u112 Z2481 112),Z6586,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3635,(R Z7520 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u20 Z976 20),Z4950,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1826,(R Z5767 u127 127),Z1826,Z1826⟩,⟨(R u20 Z2682 20),(R Z6782 u80 80),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3835,Z7750,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4518,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1242 57),Z5338,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6050,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u57 Z3034 57),Z6955,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4786 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1407,Z5496,Z1407,Z1407⟩,⟨Z2250,Z6392,Z2250,Z2250⟩,⟨Z3424,Z7204,Z3424,Z3424⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z4859 u12 12) u76 76),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1706,Z5670,Z1706,Z1706⟩,⟨Z2563,(R Z6648 u116 116),Z2563,Z2563⟩,⟨Z3675,(R Z7586 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u20 Z995 20),(R Z5011 u127 127),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1859,Z5794,Z1859,Z1859⟩,⟨(R u126 Z2816 126),Z6808,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3963,Z7799,Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),Z4614,(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5376,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z6138,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3120 u128 128),(R Z7014 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z492 u66 66) u76 76),(R (R Z4804 u12 12) u76 76),(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨(R (R (R Z1472 u13 13) u30 30) u61 61),(R Z5565 u127 127),(R (R (R Z1472 u13 13) u30 30) u61 61),(R (R (R Z1472 u13 13) u30 30) u61 61)⟩,⟨(R Z2292 u76 76),Z6428,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3515,(R Z7276 u116 116),Z3515,Z3515⟩⟩,⟨⟨Z864,(R (R Z4878 u12 12) u76 76),Z864,Z864⟩,⟨Z1750,(R (R Z5704 u117 117) u127 127),Z1750,Z1750⟩,⟨Z2613,Z6714,Z2613,Z2613⟩,⟨Z3735,Z7615,Z3735,Z3735⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5212,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1931,(R Z5853 u117 117),Z1931,Z1931⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6833,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨(R (R Z4030 u12 12) u76 76),(R Z7840 u116 116),(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4730 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1358,Z5415,Z1358,Z1358⟩,⟨Z2177,Z6224,Z2177,Z2177⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7087,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u77 Z631 77),(R (R Z4824 u12 12) u76 76),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨Z1585,Z5614,Z1585,Z1585⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6502,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3570,(R (R Z7484 u80 80) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u20 Z919 20),(R (R Z4901 u12 12) u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1791,Z5740,Z1791,Z1791⟩,⟨(R Z2663 u116 116),Z6741,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3786,(R Z7695 u116 116),Z3786,Z3786⟩⟩,⟨⟨(R Z1126 u94 94),Z5263,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1968,Z5956,Z1968,Z1968⟩,⟨(R u57 Z2947 57),(R Z6861 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4450,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1206,Z5301,Z1206,Z1206⟩,⟨(R u104 Z2057 104),Z6014,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6893,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4772 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,Z5462,Z1390,Z1390⟩,⟨Z2230,Z6358,Z2230,Z2230⟩,⟨Z3376,Z7149,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4846 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z5650,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6600,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3645,Z7540,Z3645,Z3645⟩⟩,⟨⟨(R u20 Z980 20),(R Z4965 u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1833,Z5777,Z1833,Z1833⟩,⟨(R u20 Z2686 20),Z6793,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3854,Z7755,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4543,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1270 121),(R Z5351 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),Z6068,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3058 121),Z6965,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z440,(R (R Z4790 u12 12) u76 76),Z440,Z440⟩,⟨Z1424,(R Z5507 u127 127),Z1424,Z1424⟩,⟨(R (R Z2267 u12 12) u48 48),Z6400,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3455,(R Z7225 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,Z5685,Z1724,Z1724⟩,⟨(R Z2584 u58 58),Z6664,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3708,Z7591,Z3708,Z3708⟩⟩,⟨⟨Z1044,Z5021,Z1044,Z1044⟩,⟨Z1877,(R Z5806 u127 127),Z1877,Z1877⟩,⟨Z2826,Z6812,Z2826,Z2826⟩,⟨(R (R Z3986 u12 12) u76 76),Z7812,(R (R Z3986 u12 12) u76 76),(R (R Z3986 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z247,Z4643,Z247,Z247⟩,⟨Z1322,Z5382,Z1322,Z1322⟩,⟨Z2151,(R Z6164 u116 116),Z2151,Z2151⟩,⟨(R u126 Z3197 126),(R Z7025 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4809 u12 12) u76 76) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1495 u94 94),(R Z5585 u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2319 u13 13) u46 46) u61 61),Z6446,(R (R (R Z2319 u13 13) u46 46) u61 61),(R (R (R Z2319 u13 13) u46 46) u61 61)⟩,⟨Z3527,(R (R Z7409 u80 80) u116 116),Z3527,Z3527⟩⟩,⟨⟨Z882,(R (R (R Z4882 u12 12) u76 76) u127 127),Z882,Z882⟩,⟨(R Z1761 u66 66),Z5708,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2632,Z6719,Z2632,Z2632⟩,⟨Z3750,(R Z7628 u116 116),Z3750,Z3750⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5221 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5859 u117 117) u127 127),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u64 Z2883 64),Z6839,(R u64 Z2883 64),(R u64 Z2883 64)⟩,⟨(R (R Z4042 u12 12) u76 76),(R Z7852 u116 116),(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4737 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1365,Z5422,Z1365,Z1365⟩,⟨Z2186,(R Z6294 u80 80),Z2186,Z2186⟩,⟨Z3318,(R Z7093 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z4828 u12 12) u76 76),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5621 u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u126 Z2394 126),(R Z6526 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3579,Z7495,Z3579,Z3579⟩⟩,⟨⟨Z935,Z4922,Z935,Z935⟩,⟨Z1799,Z5745,Z1799,Z1799⟩,⟨Z2668,(R Z6746 u116 116),Z2668,Z2668⟩,⟨Z3799,Z7714,Z3799,Z3799⟩⟩,⟨⟨(R u7 Z1135 7),Z5268,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z5964,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),(R Z6867 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4271⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4307,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1145 7),Z5275,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z5984,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z6879 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4742 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1373,Z5434,Z1373,Z1373⟩,⟨Z2196,(R Z6316 u80 80),Z2196,Z2196⟩,⟨Z3323,Z7104,Z3323,Z3323⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1614,Z5630,Z1614,Z1614⟩,⟨(R u112 Z2428 112),Z6548,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3596,Z7508,Z3596,Z3596⟩⟩,⟨⟨(R Z967 u84 84),Z4934,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1815,(R Z5751 u127 127),Z1815,Z1815⟩,⟨(R u20 Z2675 20),Z6756,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3808,Z7734,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4470,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5310,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6028,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u57 Z3021 57),(R Z6899 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,(R (R Z4778 u12 12) u76 76),Z387,Z387⟩,⟨Z1395,(R Z5472 u127 127),Z1395,Z1395⟩,⟨Z2238,Z6370,Z2238,Z2238⟩,⟨Z3388,Z7159,Z3388,Z3388⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R Z4851 u12 12) u76 76),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R u65 Z1694 65),(R Z5659 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z6620,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3658,(R Z7566 u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u20 Z985 20),Z4993,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u104 Z1845 104),(R Z5784 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6799,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3863,Z7769,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4579,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u121 Z1279 121),Z5363,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),Z6092,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3088 64),Z6986,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z473,(R (R Z4797 u12 12) u76 76),Z473,Z473⟩,⟨(R Z1443 u76 76),Z5516,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u112 Z2273 112),Z6412,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3471,Z7256,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4870 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1736,Z5696,Z1736,Z1736⟩,⟨Z2596,Z6700,Z2596,Z2596⟩,⟨Z3716,Z7598,Z3716,Z3716⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z5053 u117 117) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1897,(R Z5815 u127 127),Z1897,Z1897⟩,⟨Z2837,Z6821,Z2837,Z2837⟩,⟨(R (R Z4006 u12 12) u76 76),Z7822,(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z287,(R Z4691 u127 127),Z287,Z287⟩,⟨(R Z1339 u94 94),(R Z5396 u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6188,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7043,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4814 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1560,Z5599,Z1560,Z1560⟩,⟨(R u77 Z2339 77),Z6472,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3546,(R (R Z7442 u80 80) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R (R (R Z4894 u12 12) u76 76) u117 117),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨Z1768,Z5717,Z1768,Z1768⟩,⟨Z2655,Z6731,Z2655,Z2655⟩,⟨Z3775,Z7639,Z3775,Z3775⟩⟩,⟨⟨Z1109,(R Z5246 u127 127),Z1109,Z1109⟩,⟨Z1959,Z5866,Z1959,Z1959⟩,⟨(R u104 Z2920 104),Z6847,(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4346,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1182,Z5280,Z1182,Z1182⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5992,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2960 121),(R Z6886 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1377,Z5443,Z1377,Z1377⟩,⟨Z2219,(R (R Z6342 u80 80) u116 116),Z2219,Z2219⟩,⟨Z3352,Z7128,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),(R (R Z4838 u12 12) u76 76),(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5642 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u112 Z2434 112),Z6570,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3620,Z7515,Z3620,Z3620⟩⟩,⟨⟨(R u20 Z973 20),Z4942,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1820,(R Z5760 u127 127),Z1820,Z1820⟩,⟨(R u20 Z2679 20),(R Z6762 u116 116),(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3825,Z7744,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4506,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5321,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z6042 u80 80),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u57 Z3031 57),Z6946,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4782 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1401,Z5482,Z1401,Z1401⟩,⟨Z2242,Z6378,Z2242,Z2242⟩,⟨Z3415,Z7169,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4856 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z5664,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z6638,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3668,Z7581,Z3668,Z3668⟩⟩,⟨⟨(R u20 Z989 20),Z5003,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u104 Z1851 104),(R Z5788 u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z2812 126),Z6805,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3875,(R Z7780 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4602,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5372 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),(R Z6112 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3107,Z7003,Z3107,Z3107⟩⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R (R Z4801 u12 12) u76 76),(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨Z1447,(R Z5541 u127 127),Z1447,Z1447⟩,⟨(R u112 Z2280 112),Z6422,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3503,(R Z7263 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4874 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,Z5700,Z1744,Z1744⟩,⟨(R Z2610 u116 116),(R Z6710 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3729,(R Z7610 u116 116),Z3729,Z3729⟩⟩,⟨⟨Z1079,Z5198,Z1079,Z1079⟩,⟨(R (R Z1922 u69 69) u117 117),Z5835,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2857,(R Z6827 u116 116),Z2857,Z2857⟩,⟨(R (R Z4015 u12 12) u76 76),Z7831,(R (R Z4015 u12 12) u76 76),(R (R Z4015 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4723,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1347,(R Z5411 u127 127),Z1347,Z1347⟩,⟨Z2171,Z6206,Z2171,Z2171⟩,⟨(R Z3237 u61 61),(R Z7072 u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u77 Z626 77),(R (R Z4821 u12 12) u76 76),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨Z1578,(R Z5607 u127 127),Z1578,Z1578⟩,⟨(R u126 Z2382 126),Z6492,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3566,(R (R Z7466 u80 80) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R (R Z916 u66 66) u84 84),(R (R (R Z4898 u12 12) u76 76) u117 117),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨Z1787,(R Z5731 u127 127),Z1787,Z1787⟩,⟨(R Z2660 u116 116),Z6738,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3782,(R Z7671 u116 116),Z3782,Z3782⟩⟩,⟨⟨Z1121,Z5256,Z1121,Z1121⟩,⟨(R u104 Z1963 104),(R (R Z5870 u117 117) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2941 57),Z6856,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4415,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1195 20),(R Z5291 u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u71 Z2021 71),Z6002,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2964 121),Z6890,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4768 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1386,Z5454,Z1386,Z1386⟩,⟨Z2225,Z6352,Z2225,Z2225⟩,⟨Z3372,(R Z7135 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z705,(R (R Z4843 u12 12) u76 76),Z705,Z705⟩,⟨Z1659,(R Z5647 u117 117),Z1659,Z1659⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6592,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3637,Z7521,Z3637,Z3637⟩⟩,⟨⟨(R u20 Z977 20),(R Z4951 u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1827,Z5774,Z1827,Z1827⟩,⟨Z2683,(R Z6785 u80 80),Z2683,Z2683⟩,⟨Z3837,Z7751,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4530,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1248 57),Z5346,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2079 104),Z6052,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u121 Z3046 121),(R Z6957 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4787 u12 12) u76 76),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u20 Z1409 20),(R Z5498 u127 127),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2256,(R Z6394 u116 116),Z2256,Z2256⟩,⟨Z3425,Z7216,Z3425,Z3425⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z4860 u12 12) u76 76),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1712,(R Z5671 u127 127),Z1712,Z1712⟩,⟨Z2576,Z6650,Z2576,Z2576⟩,⟨Z3677,Z7588,Z3677,Z3677⟩⟩,⟨⟨Z1023,(R Z5017 u117 117),Z1023,Z1023⟩,⟨(R u104 Z1862 104),(R Z5795 u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u126 Z2818 126),Z6809,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3967,Z7800,Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4615,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5378 u117 117),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2131,Z6148,Z2131,Z2131⟩,⟨(R (R Z3123 u116 116) u128 128),Z7018,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z493,(R (R Z4805 u12 12) u76 76),Z493,Z493⟩,⟨Z1484,(R Z5576 u127 127),Z1484,Z1484⟩,⟨Z2295,Z6440,Z2295,Z2295⟩,⟨Z3519,(R Z7281 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1752,Z5705,Z1752,Z1752⟩,⟨Z2619,(R Z6716 u80 80),Z2619,Z2619⟩,⟨Z3737,(R Z7616 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R Z1099 u54 54),Z5216,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5854,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6835,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R (R Z4031 u12 12) u76 76),(R Z7842 u116 116),(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4731 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1361,(R Z5416 u127 127),Z1361,Z1361⟩,⟨Z2180,(R Z6226 u116 116),Z2180,Z2180⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7088,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u77 Z632 77),(R (R (R Z4825 u12 12) u76 76) u127 127),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1591,Z5615,Z1591,Z1591⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6508,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3572,Z7490,Z3572,Z3572⟩⟩,⟨⟨(R u20 Z922 20),(R (R (R Z4902 u12 12) u76 76) u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1793,Z5741,Z1793,Z1793⟩,⟨(R Z2664 u116 116),Z6742,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3787,Z7705,Z3787,Z3787⟩⟩,⟨⟨(R Z1127 u94 94),Z5265,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1969,Z5958,Z1969,Z1969⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6863,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4458,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1222,(R Z5302 u127 127),Z1222,Z1222⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6016,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6894,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4773 u12 12) u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1391,(R Z5463 u127 127),Z1391,Z1391⟩,⟨Z2232,Z6360,Z2232,Z2232⟩,⟨Z3382,(R Z7150 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4847 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),(R Z5651 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,Z6602,Z2507,Z2507⟩,⟨Z3647,(R Z7544 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u20 Z981 20),Z4980,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1834,(R Z5778 u127 127),Z1834,Z1834⟩,⟨Z2687,Z6794,Z2687,Z2687⟩,⟨Z3858,(R Z7757 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4547,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1271 121),Z5353,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2091 57),Z6070,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3059 121),(R Z6969 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z459,(R (R Z4793 u12 12) u76 76),Z459,Z459⟩,⟨Z1427,(R Z5508 u127 127),Z1427,Z1427⟩,⟨(R (R Z2268 u12 12) u48 48),Z6402,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3456,Z7244,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4865 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,(R Z5686 u127 127),Z1726,Z1726⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6666 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3710,Z7593,Z3710,Z3710⟩⟩,⟨⟨Z1046,Z5027,Z1046,Z1046⟩,⟨Z1879,Z5808,Z1879,Z1879⟩,⟨Z2827,Z6814,Z2827,Z2827⟩,⟨(R (R Z3990 u12 12) u76 76),(R Z7813 u116 116),(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z267,(R Z4679 u117 117),Z267,Z267⟩,⟨Z1328,(R Z5386 u117 117),Z1328,Z1328⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6176 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),Z7026,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z519,(R (R Z4810 u12 12) u76 76),Z519,Z519⟩,⟨Z1553,Z5587,Z1553,Z1553⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),Z6448,(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,⟨Z3530,(R Z7412 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z895,(R (R Z4889 u12 12) u76 76),Z895,Z895⟩,⟨(R Z1762 u66 66),Z5709,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2634,Z6720,Z2634,Z2634⟩,⟨Z3754,(R Z7630 u116 116),Z3754,Z3754⟩⟩,⟨⟨Z1103,Z5235,Z1103,Z1103⟩,⟨(R u104 Z1951 104),Z5860,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u64 Z2887 64),Z6840,(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R (R (R Z4045 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z4738 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1368,Z5423,Z1368,Z1368⟩,⟨Z2187,(R Z6296 u80 80),Z2187,Z2187⟩,⟨Z3319,Z7096,Z3319,Z3319⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R (R Z4829 u12 12) u76 76),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5623,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2401,(R Z6528 u116 116),Z2401,Z2401⟩,⟨Z3589,Z7497,Z3589,Z3589⟩⟩,⟨⟨Z943,Z4925,Z943,Z943⟩,⟨Z1805,(R Z5747 u117 117),Z1805,Z1805⟩,⟨Z2669,Z6750,Z2669,Z2669⟩,⟨Z3801,(R Z7716 u116 116),Z3801,Z3801⟩⟩,⟨⟨(R u7 Z1137 7),Z5269,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z5972 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),Z6868,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4311 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z1146 7),(R Z5276 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5986,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2957 121),(R Z6881 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4743 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1374,Z5435,Z1374,Z1374⟩,⟨Z2198,(R Z6324 u80 80),Z2198,Z2198⟩,⟨Z3326,(R Z7105 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z652,(R (R Z4835 u12 12) u76 76),Z652,Z652⟩,⟨Z1623,(R Z5631 u127 127),Z1623,Z1623⟩,⟨(R u112 Z2429 112),Z6556,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3609,(R Z7510 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z4935,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1816,(R Z5752 u127 127),Z1816,Z1816⟩,⟨(R u20 Z2676 20),Z6757,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3809,Z7738,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4473,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5311 u127 127),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u104 Z2068 104),Z6030,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z3022 57),Z6900,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4779 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u20 Z1396 20),Z5473,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2239,Z6372,Z2239,Z2239⟩,⟨Z3390,(R Z7161 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R (R Z4853 u12 12) u76 76),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u65 Z1695 65),Z5661,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),(R Z6622 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,Z7568,Z3661,Z3661⟩⟩,⟨⟨(R u20 Z986 20),Z4999,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1846,(R (R Z5785 u117 117) u127 127),Z1846,Z1846⟩,⟨(R (R Z2743 u54 54) u61 61),Z6800,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3864,(R Z7774 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4582,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1280 121),Z5364,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),(R Z6094 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3090 64),Z6988,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z476,(R (R (R Z4798 u12 12) u76 76) u127 127),Z476,Z476⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5520 u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u112 Z2274 112),Z6416,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3472,Z7258,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4871 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,(R Z5697 u127 127),Z1740,Z1740⟩,⟨Z2605,(R Z6702 u116 116),Z2605,Z2605⟩,⟨Z3719,(R Z7603 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5055 u127 127),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R Z1919 u69 69),Z5823,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2839,Z6822,Z2839,Z2839⟩,⟨(R (R Z4010 u12 12) u76 76),Z7827,(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z293,(R Z4711 u117 117),Z293,Z293⟩,⟨(R Z1340 u94 94),Z5406,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2164,Z6192,Z2164,Z2164⟩,⟨(R u64 Z3219 64),Z7046,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4816 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1562,Z5600,Z1562,Z1562⟩,⟨Z2342,Z6484,Z2342,Z2342⟩,⟨Z3550,(R Z7444 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R Z4895 u12 12) u76 76),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1770,Z5719,Z1770,Z1770⟩,⟨Z2657,Z6734,Z2657,Z2657⟩,⟨Z3776,(R Z7641 u116 116),Z3776,Z3776⟩⟩,⟨⟨Z1114,Z5247,Z1114,Z1114⟩,⟨Z1960,(R Z5867 u127 127),Z1960,Z1960⟩,⟨(R (R Z2926 u116 116) u128 128),Z6848,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4362,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z1183 20),Z5283,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u71 Z2016 71),Z5996,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),Z6887,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4748 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1378,Z5444,Z1378,Z1378⟩,⟨Z2220,(R (R Z6344 u80 80) u116 116),Z2220,Z2220⟩,⟨Z3353,Z7129,Z3353,Z3353⟩⟩,⟨⟨(R u77 Z683 77),(R (R Z4839 u12 12) u76 76),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5643 u117 117),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2438,Z6576,Z2438,Z2438⟩,⟨Z3632,Z7516,Z3632,Z3632⟩⟩,⟨⟨(R u20 Z974 20),Z4946,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1821,(R Z5764 u117 117),Z1821,Z1821⟩,⟨Z2680,(R Z6779 u80 80),Z2680,Z2680⟩,⟨Z3830,(R Z7746 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4510 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,Z5324,Z1235,Z1235⟩,⟨(R u112 (R u104 Z2074 104) 112),(R Z6044 u80 80),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u57 Z3032 57),Z6947,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u20 Z1403 20),Z5486,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2244,Z6380,Z2244,Z2244⟩,⟨Z3417,(R Z7170 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4857 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),Z5666,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u117 117),Z6644,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3671,Z7582,Z3671,Z3671⟩⟩,⟨⟨(R u20 Z990 20),Z5006,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 Z1855 104),Z5790,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u126 Z2813 126),Z6806,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3881,Z7791,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z4603,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5373,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6120,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7009,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R (R Z4802 u12 12) u76 76),(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5550 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2282,Z6424,Z2282,Z2282⟩,⟨Z3505,(R Z7270 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,(R Z5701 u127 127),Z1746,Z1746⟩,⟨Z2611,(R Z6712 u116 116),Z2611,Z2611⟩,⟨Z3732,Z7612,Z3732,Z3732⟩⟩,⟨⟨Z1082,Z5206,Z1082,Z1082⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5836 u127 127),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6829,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R (R Z4019 u12 12) u76 76),(R Z7832 u116 116),(R (R Z4019 u12 12) u76 76),(R (R Z4019 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4726 u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1349,(R Z5413 u117 117),Z1349,Z1349⟩,⟨Z2173,Z6208,Z2173,Z2173⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7082,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u77 Z628 77),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1580,Z5608,Z1580,Z1580⟩,⟨(R u126 Z2384 126),Z6494,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3568,(R (R Z7472 u80 80) u116 116),Z3568,Z3568⟩⟩,⟨⟨Z917,(R (R (R Z4899 u12 12) u76 76) u117 117),Z917,Z917⟩,⟨Z1788,Z5738,Z1788,Z1788⟩,⟨(R Z2661 u116 116),Z6739,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3783,(R Z7683 u116 116),Z3783,Z3783⟩⟩,⟨⟨(R Z1123 u94 94),(R Z5257 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z1965 104),(R (R Z5871 u117 117) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2945 57),Z6859,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4422,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1200 20),Z5298,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u71 Z2022 71),Z6004,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6891,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4770 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1388,Z5458,Z1388,Z1388⟩,⟨Z2226,Z6354,Z2226,Z2226⟩,⟨Z3373,Z7145,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4844 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R Z5648 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 (R u104 Z2485 104) 112),(R Z6594 u116 116),(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3642,Z7527,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z978 20),Z4955,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1828,(R Z5775 u117 117),Z1828,Z1828⟩,⟨(R u20 Z2684 20),(R Z6786 u80 80),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3840,(R Z7752 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4531,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1265 121),(R Z5348 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,Z6056,Z2083,Z2083⟩,⟨(R u121 Z3047 121),Z6960,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4788 u12 12) u76 76),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u20 Z1412 20),(R Z5502 u127 127),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6396 u116 116),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3427,Z7217,Z3427,Z3427⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R Z4862 u12 12) u76 76),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1717,(R Z5679 u127 127),Z1717,Z1717⟩,⟨(R (R Z2581 u54 54) u58 58),Z6652,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3679,Z7589,Z3679,Z3679⟩⟩,⟨⟨Z1027,Z5019,Z1027,Z1027⟩,⟨(R Z1868 u116 116),(R Z5803 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2821 u117 117),Z6810,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R (R Z3974 u12 12) u76 76),(R Z7801 u116 116),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4619 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1316,Z5380,Z1316,Z1316⟩,⟨Z2136,Z6160,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7020 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4807 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u77 Z1485 77),(R Z5580 u127 127),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6442 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3524,(R Z7288 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4880 u12 12) u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1755,(R Z5706 u127 127),Z1755,Z1755⟩,⟨Z2620,Z6717,Z2620,Z2620⟩,⟨Z3738,(R Z7621 u116 116),Z3738,Z3738⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5219,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5855,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6837 u116 116),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z7849 u116 116),(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z4734 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1363,(R Z5417 u127 127),Z1363,Z1363⟩,⟨Z2183,(R Z6228 u116 116),Z2183,Z2183⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7091,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u77 Z635 77),(R (R Z4826 u12 12) u76 76),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R Z1600 u87 87),(R Z5616 u127 127),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u126 Z2391 126),Z6512,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3574,Z7491,Z3574,Z3574⟩⟩,⟨⟨(R u20 Z926 20),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1794,(R Z5742 u127 127),Z1794,Z1794⟩,⟨Z2665,Z6744,Z2665,Z2665⟩,⟨Z3789,Z7708,Z3789,Z3789⟩⟩,⟨⟨(R Z1128 u94 94),Z5266,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1975,Z5960,Z1975,Z1975⟩,⟨(R u121 Z2949 121),Z6865,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4462,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1223,Z5305,Z1223,Z1223⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6020,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨Z3018,Z6895,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4774 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1392,Z5464,Z1392,Z1392⟩,⟨Z2233,Z6362,Z2233,Z2233⟩,⟨Z3384,Z7154,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),(R Z5652 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2509 57),Z6604,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,Z7549,Z3649,Z3649⟩⟩,⟨⟨(R u20 Z982 20),Z4989,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1838,Z5780,Z1838,Z1838⟩,⟨Z2735,Z6795,Z2735,Z2735⟩,⟨Z3859,(R Z7764 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4551 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1274 121),Z5355,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2093 57),Z6074,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3060 121),Z6976,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4794 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1433,Z5509,Z1433,Z1433⟩,⟨(R u112 Z2269 112),Z6404,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3458,(R Z7246 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4866 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z5693,Z1729,Z1729⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6668 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3712,Z7594,Z3712,Z3712⟩⟩,⟨⟨Z1054,Z5045,Z1054,Z1054⟩,⟨Z1885,(R Z5810 u127 127),Z1885,Z1885⟩,⟨Z2830,(R Z6816 u116 116),Z2830,Z2830⟩,⟨(R (R Z3999 u12 12) u76 76),(R Z7815 u116 116),(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z268,Z4683,Z268,Z268⟩,⟨(R Z1336 u94 94),(R Z5389 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6178,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R Z7032 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z531,(R (R Z4811 u12 12) u76 76),Z531,Z531⟩,⟨Z1554,Z5592,Z1554,Z1554⟩,⟨(R u77 Z2330 77),Z6452,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3531,(R Z7413 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z897,(R (R Z4891 u12 12) u76 76),Z897,Z897⟩,⟨(R Z1763 u66 66),(R Z5713 u117 117),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2635,Z6723,Z2635,Z2635⟩,⟨Z3756,Z7631,Z3756,Z3756⟩⟩,⟨⟨Z1105,Z5239,Z1105,Z1105⟩,⟨(R u104 Z1953 104),(R Z5861 u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u104 Z2907 104),Z6841,(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R (R (R Z4046 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4739 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1369,Z5426,Z1369,Z1369⟩,⟨Z2188,(R Z6300 u80 80),Z2188,Z2188⟩,⟨Z3320,Z7097,Z3320,Z3320⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R (R Z4830 u12 12) u76 76),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5624 u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2413,Z6532,Z2413,Z2413⟩,⟨Z3591,(R Z7499 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z958,Z4926,Z958,Z958⟩,⟨Z1808,(R Z5748 u117 117),Z1808,Z1808⟩,⟨(R u20 Z2670 20),Z6751,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3803,(R Z7728 u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u7 Z1139 7),Z5271,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z5974,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),Z6870,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4299 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32493 ok32493)
