import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s39196 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244399) (lf 7231916400593078714404) (lf 90117)) (node (lf 125906229436579) (lf 7822338320538517733428) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 134703328296982) (lf 1630279) (lf 1630279)) (node (lf 62129856929871) (lf 6493920523659648335884) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 42334217805837) (lf 954865384644313146) (lf 7305739408983605051434) (lf 42334217805837)) (node (lf 97318390292645) (lf 981886981804605498) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 1130525563401519142) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 8781532961585907662860) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283283) (lf 119856096591962) (lf 8781650096957661364312) (lf 117110136283283)) (node (lf 12550856883) (lf 1117004865827602504) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568553951430) (lf 1130534361910591562) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326223) (lf 909811792090447894) (lf 3326223) (lf 3326223))) (node (node (lf 103914386137229) (lf 100067101294636) (lf 103914386137229) (lf 103914386137229)) (node (lf 102816351084699) (lf 16441851912) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060556402848) (lf 747687700647411720) (lf 122060556402848) (lf 122060556402848)) (node (lf 3309887) (lf 7305658335394219212826) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597573) (lf 3539321) (lf 7969876235535350530084) (lf 1597573)) (node (lf 56628540137507) (lf 837769593363054646) (lf 56628540137507) (lf 56628540137507)) (node (lf 126458200121478) (lf 1130512368456482842) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040902830) (lf 6051225687487578062860) (lf 16040902830) (lf 16040902830))) (node (node (lf 253969) (lf 14630469643) (lf 8781478938181588418608) (lf 253969)) (node (lf 6936768500368374268044) (lf 16107044936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107586579) (lf 1130507971886301232) (lf 6107586579) (lf 6107586579)) (node (lf 2056429) (lf 7305604288900155785236) (lf 2056429) (lf 2056429))) (node (node (lf 84023517546408279781031942) (lf 136348771008632) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103916265447573) (lf 131949851967560) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777877) (lf 972854491231649800) (lf 1777877) (lf 1777877)) (node (lf 3440925) (lf 909817289648668694) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 11543756844) (lf 4228112407) (lf 4228112407)) (node (lf 11732412989545260630046) (lf 138001863180296) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789605) (lf 891803990382395400) (lf 15369789605) (lf 15369789605)) (node (lf 3375437) (lf 7969885237237047148570) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409392645) (lf 1080949679992307723) (lf 7305703377987562766374) (lf 1409392645)) (node (lf 3825524745) (lf 8486457137089800208438) (lf 3825524745) (lf 3825524745)) (node (lf 58829979639883) (lf 1130512368859136032) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 6493992581253686394892) (lf 679987) (lf 679987))) (node (node (lf 783713206245867654) (lf 112159246352456) (lf 7453340390867895566392) (lf 783713206245867654)) (node (lf 7449600047) (lf 14227947604) (lf 7449600047) (lf 7449600047)) (node (lf 1531270608053633044) (lf 1130522266074546232) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1040497) (lf 7305649324896429572116) (lf 1040497) (lf 1040497))) (node (node (lf 85232590831888008332066826) (lf 837755299711893532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091763) (lf 963886876946251860) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224371956933029609626) (lf 84664140349448) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195179) (lf 972874282441244694) (lf 3195179) (lf 3195179))) (node (node (lf 10805829789) (lf 8486484153190006341676) (lf 10805829789) (lf 10805829789)) (node (lf 5033746499) (lf 1130493675819008012) (lf 5033746499) (lf 5033746499)) (node (lf 16577781959) (lf 999895880608120840) (lf 16577781959) (lf 16577781959)) (node (lf 3211609) (lf 7305676353091263610912) (lf 3211609) (lf 3211609)))) (node (node (node (lf 581639) (lf 94566456066059) (lf 7969876236634862157862) (lf 581639)) (node (lf 96218878664867) (lf 119859250413626) (lf 96218878664867) (lf 96218878664867)) (node (lf 182524098150412) (lf 1130534359360454692) (lf 182524098150412) (lf 182524098150412)) (node (lf 1728691) (lf 7231889365801174908940) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 116555346771979) (lf 8191237178713918963774) (lf 1812111379)) (node (lf 132503030849709) (lf 14630764634) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 1130522266879852612) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 7305739396888977145876) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 9150503880653881835548) (lf 15944730714125) (lf 15944730714125)) (node (lf 136901614297269) (lf 1080981566769725526) (lf 136901614297269) (lf 136901614297269)) (node (lf 12913148743045081579550) (lf 828746997589819400) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3473717) (lf 999917870841004054) (lf 3473717) (lf 3473717))) (node (node (lf 15235063971) (lf 102266661453876) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 1103483073708097556) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 972885277557686280) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 8191246169420499304480) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548871) (lf 3482023) (lf 8191147092427720228900) (lf 548871)) (node (lf 125906229436549) (lf 954862084163272756) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687899719) (lf 134704670638102) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076833871) (lf 7305577262904345001996) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000834017453136398098442) (lf 981886982677020730) (lf 7453367404769078444074) (lf 81000834017453136398098442)) (node (lf 103915460059301) (lf 1035930177333149754) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 1130500274902138922) (lf 7449862223) (lf 7449862223)) (node (lf 16577781975) (lf 8191264172823892541452) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147925125) (lf 1117019160485757030) (lf 12147925125) (lf 12147925125)) (node (lf 12550824083) (lf 116556688949320) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 666609712007053320) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162391) (lf 792721498568917014) (lf 3162391) (lf 3162391))) (node (node (lf 8117414157133615939732) (lf 837764095804915756) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224218816401005428890) (lf 134700912082952) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7181492323) (lf 855774093314916360) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 7969759136447480545306) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 3359103) (lf 7969885242734605287460) (lf 1204363)) (node (lf 127005875298467) (lf 116560447045686) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 1130525562596212762) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974511) (lf 7231817308207136849932) (lf 1974511) (lf 1974511))) (node (node (lf 647199) (lf 1106026) (lf 7453367408067613327408) (lf 647199)) (node (lf 8707709974640019669132) (lf 117661435084876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 1130512369932877872) (lf 14295916691) (lf 14295916691)) (node (lf 2007261) (lf 6051252713483388846100) (lf 2007261) (lf 2007261))) (node (node (lf 14564139169) (lf 8043555121041219354652) (lf 14564139169) (lf 14564139169)) (node (lf 9002857885867424759956) (lf 8486466156383682871372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232909840411) (lf 720657306387382280) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 828753594659684374) (lf 3178785) (lf 3178785))) (node (node (lf 12819112095) (lf 1116987273641525292) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309487) (lf 138002265882632) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369543845) (lf 792726996127137800) (lf 15369543845) (lf 15369543845)) (node (lf 3490125) (lf 6493992592248802672672) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630683653) (lf 810742494416699403) (lf 7010591501604692099110) (lf 4630683653)) (node (lf 3825606665) (lf 9150548930943806783542) (lf 3825606665) (lf 3825606665)) (node (lf 99740291233317385855918090) (lf 1130534359092019232) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007267) (lf 7305649320498383061004) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 136348770959432) (lf 8191237175415384080440) (lf 3288473613)) (node (lf 16040468655) (lf 119861129461846) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237829) (lf 1130534360702631992) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195139) (lf 6789149498030877360148) (lf 3195139) (lf 3195139))) (node (node (lf 102814874558611) (lf 112160655638556) (lf 102814874558611) (lf 102814874558611)) (node (lf 855785096552530086) (lf 9150621005030519259220) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14832853197) (lf 96760244649992) (lf 14832853197) (lf 14832853197)) (node (lf 3326251) (lf 909828284765110294) (lf 3326251) (lf 3326251))) (node (node (lf 10805813393) (lf 8486529189186280128556) (lf 10805813393) (lf 10805813393)) (node (lf 15235326147) (lf 1130507969470382092) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 891813885987192840) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359067) (lf 7305703374689027883040) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4899086345) (lf 981883684142137396) (lf 8191246172719034187814) (lf 4899086345)) (node (lf 783720904639398026) (lf 131953878499386) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13758980237) (lf 1103483074916057126) (lf 13758980237) (lf 13758980237)) (node (lf 2007253) (lf 7010555458514021908492) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 116556688949259) (lf 8191327250706466537534) (lf 14161191059)) (node (lf 1080961229026328720) (lf 136354743648356) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215151174) (lf 1130534361507938372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326217) (lf 7453340371076686266388) (lf 3326217) (lf 3326217))) (node (node (lf 1279038238836817932) (lf 1026906485403975708) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1531963) (lf 1035947769519194202) (lf 1531963) (lf 1531963)) (node (lf 14967070935) (lf 972862187813158920) (lf 14967070935) (lf 14967070935)) (node (lf 3408183) (lf 7231844337501482516506) (lf 3408183) (lf 3408183))) (node (node (lf 12013887651) (lf 116560312827956) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 1103490770289606676) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630361895557480490) (lf 972886377069330440) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539301) (lf 6789149506826970382372) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286739) (lf 3506547) (lf 7305739405685070168100) (lf 286739)) (node (lf 1026919682161262724) (lf 8855401024664405458996) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 1130493676758532122) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110620845065368920025317422) (lf 8781316788803793485836) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95118293049477) (lf 102263642112058) (lf 8781541985277836836906) (lf 95118293049477)) (node (lf 130303739125901) (lf 1116994970625966138) (lf 130303739125901) (lf 130303739125901)) (node (lf 1974417) (lf 1103492970789290026) (lf 1974417) (lf 1974417)) (node (lf 8120901689) (lf 792714901499068436) (lf 8120901689) (lf 8120901689))) (node (node (lf 117108525670533) (lf 131948912394251) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387139475112869908) (lf 1117012562409111624) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1549304248486510664) (lf 738667307118723080) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3293463) (lf 909815090625380374) (lf 3293463) (lf 3293463))) (node (node (lf 1302559) (lf 116559775957036) (lf 1302559) (lf 1302559)) (node (lf 12685107357) (lf 137999849668616) (lf 12685107357) (lf 12685107357)) (node (lf 15504007363) (lf 972867685371379720) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 7453313352777456877594) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 85770966892555) (lf 8191327236412815376420) (lf 1597587)) (node (lf 1035927981061849222) (lf 126456051843126) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12101460469257547055112) (lf 1130494776672829472) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175177905) (lf 8781343810401557757964) (lf 16175177905) (lf 16175177905))) (node (node (lf 1187975) (lf 16107044875) (lf 7969885249331675054128) (lf 1187975)) (node (lf 3288719399) (lf 13691076684) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 1130522265537675312) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 7305631310497920057364) (lf 1810621) (lf 1810621))) (node (node (lf 14497022112) (lf 98966515908636) (lf 14497022112) (lf 14497022112)) (node (lf 1499191) (lf 9150611993433217990732) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 828743699054886920) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211559) (lf 972868784883023894) (lf 3211559) (lf 3211559))) (node (node (lf 14966841503) (lf 918828890439909420) (lf 14966841503) (lf 14966841503)) (node (lf 105015844192414) (lf 138003608223752) (lf 105015844192414) (lf 105015844192414)) (node (lf 13208400242012121219142) (lf 972870983906312200) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424597) (lf 7453223284083444187168) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 954857688062918700) (lf 7969822193439333613606) (lf 13221601413)) (node (lf 1400875) (lf 1026920779055136822) (lf 1400875) (lf 1400875)) (node (lf 119860459298954) (lf 1103483074781839396) (lf 119860459298954) (lf 119860459298954)) (node (lf 2023651) (lf 6789149493632830849036) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 112157300195339) (lf 8191246182614638837816) (lf 10805715085)) (node (lf 12819226791) (lf 131955757547606) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406036) (lf 1130522266477199422) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260675) (lf 7969741118750436147220) (lf 3260675) (lf 3260675))) (node (node (lf 6862900449933387776138) (lf 125354795368476) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1107989974287311014) (lf 981902373625217110) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1810589) (lf 108856348950536) (lf 1810589) (lf 1810589)) (node (lf 3457325) (lf 909831583300042774) (lf 3457325) (lf 3457325))) (node (node (lf 2885984291) (lf 9150620983040286703660) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 1130525561656688652) (lf 14161633475) (lf 14161633475)) (node (lf 16711999717) (lf 1071957873766367240) (lf 16711999717) (lf 16711999717)) (node (lf 3490139) (lf 8191183119025716002848) (lf 3490139) (lf 3490139)))) (node (node (node (lf 221195) (lf 98964502642699) (lf 8781559997477323096102) (lf 221195)) (node (lf 1417261) (lf 102261695512634) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 1130511269750145062) (lf 14832738501) (lf 14832738501)) (node (lf 8121147495) (lf 7969786150348663422988) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 117656200593419) (lf 8781541999571487998020) (lf 46732801187861)) (node (lf 1466419) (lf 136354877866086) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1103503967784779846) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260685) (lf 7453376399873705295892) (lf 3260685) (lf 3260685))) (node (node (lf 103914654638235) (lf 85770363551772) (lf 103914654638235) (lf 103914654638235)) (node (lf 1414164371814629402) (lf 1117018059967381604) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610177982622) (lf 792721498568917000) (lf 122610177982622) (lf 122610177982622)) (node (lf 3440955) (lf 6125057707475405668378) (lf 3440955) (lf 3440955))) (node (node (lf 3557072931) (lf 126455917625396) (lf 3557072931) (lf 3557072931)) (node (lf 125907840311429) (lf 137999446966294) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177901) (lf 999917870841004040) (lf 16175177901) (lf 16175177901)) (node (lf 3457383) (lf 7969741127546529169444) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 7453340379872779288612) (lf 1106053)) (node (lf 3691307043) (lf 1116991671688314932) (lf 3691307043) (lf 3691307043)) (node (lf 127008023044291) (lf 1130504671874973722) (lf 127008023044291) (lf 127008023044291)) (node (lf 16108085478) (lf 792710503452557324) (lf 16108085478) (lf 16108085478))) (node (node (lf 7527046280383705464964) (lf 14227767303) (lf 7231952435987167510576) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 14630469704) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 1103512761998884906) (lf 6107603027) (lf 6107603027)) (node (lf 16711884985) (lf 999880487445118996) (lf 16711884985) (lf 16711884985))) (node (node (lf 10256632915856606773254) (lf 1117024658043895920) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101716973740197) (lf 125352782102600) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711885015) (lf 828739301008310280) (lf 16711885015) (lf 16711885015)) (node (lf 3244315) (lf 792723697592205334) (lf 3244315) (lf 3244315))) (node (node (lf 6375612447) (lf 126455380754476) (lf 6375612447) (lf 6375612447)) (node (lf 851282596235411612) (lf 134702522892296) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 195719848542244) (lf 792724797103849480) (lf 195719848542244) (lf 195719848542244)) (node (lf 3162443) (lf 7969849208440028119066) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 918820094950866972) (lf 7453250308979743342630) (lf 872488965)) (node (lf 3825524773) (lf 12214845494) (lf 3825524773) (lf 3825524773)) (node (lf 58829174317131) (lf 1130507970812559392) (lf 58829174317131) (lf 58829174317131)) (node (lf 974931) (lf 7231844329804901122060) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 16644137080) (lf 8191327243009885143088) (lf 1433739)) (node (lf 4228243499) (lf 117661971955796) (lf 4228243499) (lf 4228243499)) (node (lf 48933972369429) (lf 1130534360165761072) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523604031) (lf 6272631656766815633428) (lf 8523604031) (lf 8523604031))) (node (node (lf 50031738724379) (lf 819740901202378780) (lf 50031738724379) (lf 50031738724379)) (node (lf 30239992635415) (lf 112158642618444) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 909808493555515400) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408169) (lf 972870983906312214) (lf 3408169) (lf 3408169))) (node (node (lf 1297054836638056464) (lf 8043744281021662281772) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1597507) (lf 1130484879725854732) (lf 1597507) (lf 1597507)) (node (lf 15504007367) (lf 882802288551657480) (lf 15504007367) (lf 15504007367)) (node (lf 3359063) (lf 7231871362397781671968) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1105927) (lf 1026915279751708683) (lf 7453340380972290916390) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 12482838586) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 1103490771363348516) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 7453232280287582666764) (lf 2056403) (lf 2056403))) (node (node (lf 1319057) (lf 963886877550231636) (lf 8191327247407931654200) (lf 1319057)) (node (lf 1450033) (lf 126458467762266) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1130512371275055172) (lf 1761367) (lf 1761367)) (node (lf 3449251) (lf 7231916391796985692180) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539877081226) (lf 136349911810076) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 66524279136309) (lf 9150621006130030886998) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 720660604922314760) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 999906875724562454) (lf 3309873) (lf 3309873))) (node (node (lf 6644129827) (lf 100067638165556) (lf 6644129827) (lf 6644129827)) (node (lf 42336097181763) (lf 1130491477332590612) (lf 42336097181763) (lf 42336097181763)) (node (lf 16108011748) (lf 972881979022753800) (lf 16108011748) (lf 16108011748)) (node (lf 3318163) (lf 7305793446681575456800) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1269899) (lf 12482723847) (lf 7010555475006696325162) (lf 1269899)) (node (lf 26941055082509) (lf 954865384040333370) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480269) (lf 1130514568285077542) (lf 15906480269) (lf 15906480269)) (node (lf 8523800663) (lf 7453340366678639755276) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537312403) (lf 119856096428122) (lf 8191327255104513048646) (lf 10537312403)) (node (lf 12282405043) (lf 1032298) (lf 12282405043) (lf 12282405043)) (node (lf 999917878962176198) (lf 1103500669518282826) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3211535) (lf 8191327227616722354196) (lf 3211535) (lf 3211535))) (node (node (lf 121506572230797) (lf 7822230229749414133804) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399648923) (lf 134699569741832) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826977) (lf 891800691847462920) (lf 1826977) (lf 1826977)) (node (lf 3162431) (lf 7453223280784909303834) (lf 3162431) (lf 3162431))) (node (node (lf 6778429477) (lf 12080627764) (lf 6778429477) (lf 6778429477)) (node (lf 1026932878448541828) (lf 138000520839190) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1080994217999302828) (lf 5903624713299868942348) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3441003) (lf 7453250307880231714852) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 7305703376888051138596) (lf 155653)) (node (lf 99517413499013) (lf 9150503893848021368884) (lf 99517413499013) (lf 99517413499013)) (node (lf 43435608825923) (lf 138001863180310) (lf 43435608825923) (lf 43435608825923)) (node (lf 69826572574823) (lf 6789068428839538032652) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 80999653353768227677749252) (lf 954865381221548043) (lf 7453313361573549899818) (lf 80999653353768227677749252)) (node (lf 103915728511147) (lf 1035930175990972474) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731147) (lf 1103512761730449446) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 7453376395475658784780) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 125351439925259) (lf 10537312389) (lf 10537312389)) (node (lf 12282388643) (lf 112158642372680) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 1103512765085892696) (lf 1777753) (lf 1777753)) (node (lf 3178773) (lf 972862187813158934) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 9150404810258172526636) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150620029098) (lf 16844505096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859683) (lf 765702099425329160) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7453232287984164061210) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3187075) (lf 8191237164420267802660) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 837769594705231926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 1130514567479771162) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974385) (lf 6125012663782550487052) (lf 1974385) (lf 1974385))) (node (node (lf 385041) (lf 15301640203) (lf 7453340386469849055280) (lf 385041)) (node (lf 8707709976289488486564) (lf 16643981384) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430150867) (lf 1103489672657010736) (lf 14430150867) (lf 14430150867)) (node (lf 2056413) (lf 7453178241490100633620) (lf 2056413) (lf 2056413))) (node (node (lf 12416458901) (lf 6862963500321660567580) (lf 12416458901) (lf 12416458901)) (node (lf 101716973625493) (lf 136347898544200) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885013) (lf 999876089398525960) (lf 16711885013) (lf 16711885013)) (node (lf 3473693) (lf 972867685371379734) (lf 3473693) (lf 3473693))) (node (node (lf 6375596055) (lf 918828887084433452) (lf 6375596055) (lf 6375596055)) (node (lf 11732696719070832476190) (lf 134703462531080) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 125909316706469) (lf 909818389160312840) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391821) (lf 7969903251635556663322) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 1116978478555529244) (lf 7453277330577507614758) (lf 2483134469)) (node (lf 3825606693) (lf 9150539923744552026166) (lf 3825606693) (lf 3825606693)) (node (lf 58829979607107) (lf 1130514567882424352) (lf 58829979607107) (lf 58829979607107)) (node (lf 1666396739890462770) (lf 6789140486433576091660) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187857) (lf 125353386082376) (lf 7969849224932702535736) (lf 1187857)) (node (lf 11879702699) (lf 131955623329876) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522401300) (lf 1103503966845255736) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 991345) (lf 7453223277486374420500) (lf 991345) (lf 991345))) (node (node (lf 85232590957989897477251082) (lf 8855274910680699322396) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 101717107957927) (lf 9150566961834990714964) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224362949183415074970) (lf 87963077885960) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244331) (lf 999895880608120854) (lf 3244331) (lf 3244331))) (node (node (lf 10805829789) (lf 981879283881033772) (lf 10805829789) (lf 10805829789)) (node (lf 13356277955) (lf 1130494775330652172) (lf 13356277955) (lf 13356277955)) (node (lf 16577781927) (lf 1071953475719790600) (lf 16577781927) (lf 16577781927)) (node (lf 3227993) (lf 7453250305681208459296) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1368199) (lf 94567329153068) (lf 8191237165519779430438) (lf 1368199)) (node (lf 102815948431523) (lf 125356808634426) (lf 102815948431523) (lf 102815948431523)) (node (lf 13758980293) (lf 1130496976098770982) (lf 13758980293) (lf 13758980293)) (node (lf 9224480056518695862450) (lf 7305676342096147333132) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 1080980466318344203) (lf 7969885257028256448574) (lf 1812127763)) (node (lf 132503030833297) (lf 126459138850916) (lf 132503030833297) (lf 132503030833297)) (node (lf 47834326425623) (lf 1103503967650562116) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211529) (lf 7969822183543728963604) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 9150539909450900865052) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622839) (lf 1117010363788755030) (lf 16711622839) (lf 16711622839)) (node (lf 12913288357382577569822) (lf 882790193923571720) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3506485) (lf 6051252716781923729434) (lf 3506485) (lf 3506485))) (node (node (lf 11476983971) (lf 837768495193604148) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 1130504671472320532) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098570) (lf 999906875724562440) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424613) (lf 8781541979780278698016) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 155659) (lf 3359091) (lf 8781442902787499622436) (lf 155659)) (node (lf 810742502000967812) (lf 954862085505450036) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 47834057990211) (lf 138003608223766) (lf 47834057990211) (lf 47834057990211)) (node (lf 69826438324303) (lf 7453151215494289850380) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81000834017453136196747268) (lf 1026922976333217803) (lf 7969876238833885413418) (lf 81000834017453136196747268)) (node (lf 95119232770189) (lf 1116994970223198266) (lf 95119232770189) (lf 95119232770189)) (node (lf 1974477) (lf 1130507971483648042) (lf 1974477) (lf 1974477)) (node (lf 16577781943) (lf 8191327223218675843084) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 1117019160754192486) (lf 14295408773) (lf 14295408773)) (node (lf 6863008549520194945170) (lf 117654858416200) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426865737) (lf 76967290437640) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 855771894291628054) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615939724) (lf 837764097147093036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227823600260169882) (lf 137999446966280) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15504023779) (lf 882795691481792520) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 7453277323980437848090) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 3383707) (lf 8191246171619522560036) (lf 1335435)) (node (lf 127005875364007) (lf 117659958689846) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 1130534358689366042) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194289) (lf 7305604284502109274124) (lf 16175194289) (lf 16175194289))) (node (node (lf 647215) (lf 868363) (lf 7969876242132420296752) (lf 647215)) (node (lf 8707709976289488437388) (lf 119860458373196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698602707) (lf 1103492971191943216) (lf 14698602707) (lf 14698602707)) (node (lf 2007229) (lf 6125039689778361270292) (lf 2007229) (lf 2007229))) (node (node (lf 12349341844) (lf 8412490002516081475612) (lf 12349341844) (lf 12349341844)) (node (lf 9002839869819446395028) (lf 9150548943038434689100) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558297154224275530) (lf 738671705165299720) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211553) (lf 882796790993436694) (lf 3211553) (lf 3211553))) (node (node (lf 14966595743) (lf 94566456295468) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309471) (lf 134704670638088) (lf 105015911309471) (lf 105015911309471)) (node (lf 9003074083391570215076) (lf 828755793682972680) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539277) (lf 6789140497428692369440) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4630814725) (lf 11543830572) (lf 7231952430489609371686) (lf 4630814725)) (node (lf 1333096279248781348) (lf 963870384271835190) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 99740291233317385788735498) (lf 1130494776941264932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 7453223273088327909388) (lf 2007251) (lf 2007251))) (node (node (lf 2214731785) (lf 954875280248963148) (lf 8781532985775163473976) (lf 2214731785)) (node (lf 11745452199) (lf 125358687682646) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 1130511271360757822) (lf 119311307415701) (lf 119311307415701)) (node (lf 3219847) (lf 7231871355800711905300) (lf 3219847) (lf 3219847))) (node (node (lf 120409073885339) (lf 116558702215196) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651925158) (lf 1035944470984310868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 101158828032008) (lf 14832853149) (lf 14832853149)) (node (lf 3375405) (lf 972878680487821334) (lf 3375405) (lf 3375405))) (node (node (lf 1319057) (lf 9150611975841031946284) (lf 1319057) (lf 1319057)) (node (lf 13624729795) (lf 1103490769752735756) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 909828284765110280) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391835) (lf 7453277327278972731424) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205138888510980100) (lf 1026919677798285323) (lf 8781541983078813581350) (lf 9740205138888510980100)) (node (lf 837765199746654346) (lf 136351925076026) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886871749) (lf 1130504672680280102) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007221) (lf 7231916387398939181068) (lf 2007221) (lf 2007221))) (node (node (lf 14161240211) (lf 981902375571374166) (lf 7453376426261984362564) (lf 14161240211)) (node (lf 1080961229026328720) (lf 15301853284) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511405016791359471638) (lf 1130514570432561222) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178765) (lf 7305793440084505690132) (lf 3178765) (lf 3178765))) (node (node (lf 1279039888305586188) (lf 1035913683316555804) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 34638576050203) (lf 1117012562409242714) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 738678302235164680) (lf 14967070879) (lf 14967070879)) (node (lf 3522871) (lf 7305631313796454940698) (lf 3522871) (lf 3522871))) (node (node (lf 15235113123) (lf 117659824472116) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 1130514567077117972) (lf 125908377182403) (lf 125908377182403)) (node (lf 13355938164155175485482) (lf 999907975236206600) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3359079) (lf 7231871364596804927524) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548883) (lf 3539315) (lf 7969822192339821985828) (lf 548883)) (node (lf 8412526040113556504708) (lf 963869284760207412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 1130494776270176282) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110621361578709332567638062) (lf 738667307118805004) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 112711552966797) (lf 102263910547514) (lf 7969903260431649685546) (lf 112711552966797)) (node (lf 103915728511141) (lf 13690830920) (lf 103915728511141) (lf 103915728511141)) (node (lf 16107798672) (lf 1130514568553513002) (lf 16107798672) (lf 16107798672)) (node (lf 1693419988264353848) (lf 882786895388655636) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 117110136348821) (lf 136347495776267) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363446580124630417428) (lf 119855223881800) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14564384981) (lf 747674506507681800) (lf 14564384981) (lf 14564384981)) (node (lf 3326231) (lf 972865486348091414) (lf 3326231) (lf 3326231))) (node (node (lf 2214846491) (lf 117659287601196) (lf 2214846491) (lf 2214846491)) (node (lf 12685058221) (lf 138000118136840) (lf 12685058221) (lf 12685058221)) (node (lf 15504007331) (lf 999889283538255880) (lf 15504007331) (lf 15504007331)) (node (lf 3408201) (lf 7969822186842263846938) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597603) (lf 112159246352395) (lf 8781623046772594769956) (lf 1597603)) (node (lf 1035927981531652230) (lf 12214681654) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1477229061188665352) (lf 1130496975696117792) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16175177905) (lf 6051252709085342334988) (lf 16175177905) (lf 16175177905))) (node (node (lf 1302673) (lf 16643981319) (lf 8191246178216592326704) (lf 1302673)) (node (lf 4228259887) (lf 131955086458956) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 1103503966308384816) (lf 14698569875) (lf 14698569875)) (node (lf 1126034063100707004) (lf 7969714097152671875092) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 118759605141652) (lf 7822230220953321111580) (lf 118759605141652) (lf 118759605141652)) (node (lf 34638441930791) (lf 1026932873683042380) (lf 34638441930791) (lf 34638441930791)) (node (lf 12765570287405265141786) (lf 855765297221763080) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227943) (lf 999890383049900054) (lf 3227943) (lf 3227943))) (node (node (lf 999903581619609754) (lf 954857686116761644) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 105015844126878) (lf 134706147213320) (lf 105015844126878) (lf 105015844126878)) (node (lf 13208400242012121219110) (lf 1071950177184858120) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473749) (lf 7969732118148251156512) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074183301) (lf 963864887317676076) (lf 8191183122324250886182) (lf 11074183301)) (node (lf 32438747504683) (lf 1035927978309894198) (lf 32438747504683) (lf 32438747504683)) (node (lf 981896882577490058) (lf 1130504672546062372) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023635) (lf 7010510422517748121612) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 1080976068271767563) (lf 8781541992974418231352) (lf 11879456909)) (node (lf 16040452263) (lf 136353804124246) (lf 16040452263) (lf 16040452263)) (node (lf 9002984002601856041108) (lf 1130525565012131902) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3285391) (lf 8191102047635353419796) (lf 3285391) (lf 3285391))) (node (node (lf 8043492070650799079562) (lf 126454307012636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1107989974220161190) (lf 9150566962934502342742) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832804045) (lf 111055640641544) (lf 14832804045) (lf 14832804045)) (node (lf 3506477) (lf 972881979022753814) (lf 3506477) (lf 3506477))) (node (node (lf 2886000675) (lf 1116987273641803820) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 1130534357749841932) (lf 15235375299) (lf 15235375299)) (node (lf 16712081639) (lf 882809985133166600) (lf 16712081639) (lf 16712081639)) (node (lf 3539291) (lf 7305766425083811184672) (lf 3539291) (lf 3539291)))) (node (node (node (lf 352267) (lf 837769595577647158) (lf 8191327237512327004198) (lf 352267)) (node (lf 26941055131685) (lf 102263037689914) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480325) (lf 1103490771497566246) (lf 15906480325) (lf 15906480325)) (node (lf 8121147479) (lf 7305739392490930634764) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931262867980292) (lf 1035947770123173978) (lf 8191327254005001420868) (lf 10182836931262867980292)) (node (lf 3691421747) (lf 15436071014) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631495) (lf 1130525565549002822) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293453) (lf 7969885233938512265236) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 1116978477951549468) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414162721943142426) (lf 125352782151780) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1827037) (lf 828750296124751880) (lf 1827037) (lf 1827037)) (node (lf 3473723) (lf 6493992588950267789338) (lf 3473723) (lf 3473723))) (node (node (lf 3557138469) (lf 12080463924) (lf 3557138469) (lf 3557138469)) (node (lf 125908377182341) (lf 137999715434518) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676941) (lf 1071975465952673800) (lf 15906676941) (lf 15906676941)) (node (lf 3539303) (lf 8781397866791225835556) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 7969849213937586257956) (lf 1138821)) (node (lf 3691372583) (lf 98964503085108) (lf 3691372583) (lf 3691372583)) (node (lf 117661100425350) (lf 1130507970409906202) (lf 117661100425350) (lf 117661100425350)) (node (lf 131957436235950) (lf 882782497342144524) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7527046286980976582794) (lf 14227767307) (lf 7305739412282139934768) (lf 7527046286980976582794)) (node (lf 130304007577741) (lf 15301640264) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933443) (lf 1130534359763107882) (lf 5704933443) (lf 5704933443)) (node (lf 1121531563521802424) (lf 6051225691885624573972) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10256777031044682629126) (lf 1117024657037197323) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 103915996995749) (lf 1117019159478976584) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777879) (lf 882782497342062600) (lf 1777879) (lf 1777879)) (node (lf 3277083) (lf 828752495148040214) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 11543593004) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 138001057775624) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 828753594659684360) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195211) (lf 8191210137324945391642) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 954848891969896476) (lf 6789194543922755797030) (lf 1409359877)) (node (lf 2617548809) (lf 7896125297933001785398) (lf 2617548809) (lf 2617548809)) (node (lf 50032947060803) (lf 1103489671583268896) (lf 50032947060803) (lf 50032947060803)) (node (lf 974899) (lf 7305631306099873546252) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 1106046) (lf 8781623053369664536624) (lf 1302663)) (node (lf 7449468971) (lf 119860995244116) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 1130507972423172152) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438225983) (lf 6493992585651732906004) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738740763) (lf 9150404801462079504412) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 1117004866230616140) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 972858889278226440) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457321) (lf 882802288551657494) (lf 3457321) (lf 3457321))) (node (node (lf 1297054836638056464) (lf 8412679162496524402732) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 4765294659) (lf 137998104707084) (lf 4765294659) (lf 4765294659)) (node (lf 15504007335) (lf 891809487940616200) (lf 15504007335) (lf 15504007335)) (node (lf 3424599) (lf 7305658338692754096160) (lf 3424599) (lf 3424599)))) (node (node (node (lf 73735) (lf 94565113888779) (lf 7969849215037097885734) (lf 73735)) (node (lf 90068884478223274941366282) (lf 112162668904506) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 182524098199620) (lf 1103492970386636836) (lf 182524098199620) (lf 182524098199620)) (node (lf 2056371) (lf 7969741114352389636108) (lf 2056371) (lf 2056371))) (node (node (lf 1450129) (lf 981901276059746388) (lf 8781623057767711047736) (lf 1450129)) (node (lf 3288719405) (lf 14630600794) (lf 3288719405) (lf 3288719405)) (node (lf 48934106587159) (lf 1103492972534120516) (lf 48934106587159) (lf 48934106587159)) (node (lf 3514795) (lf 7305703368091958116372) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 10470015004) (lf 1286173) (lf 1286173)) (node (lf 8120639543) (lf 1035945570495938646) (lf 8120639543) (lf 8120639543)) (node (lf 52232909938767) (lf 738675003700232200) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375413) (lf 972886377069330454) (lf 3375413) (lf 3375413))) (node (node (lf 11208532131) (lf 8043600170231632674868) (lf 11208532131) (lf 11208532131)) (node (lf 46734143692867) (lf 1130493676355878932) (lf 46734143692867) (lf 46734143692867)) (node (lf 16644882660) (lf 999903577189629960) (lf 16644882660) (lf 16644882660)) (node (lf 3342687) (lf 7969876233336327274528) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1400971) (lf 12483354682) (lf 7305703380186586021930) (lf 1400971)) (node (lf 1351106279510458380) (lf 963872583295090746) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886822541) (lf 1103500667102363686) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800631) (lf 7969849200743446724620) (lf 8523800631) (lf 8523800631))) (node (node (lf 12147925139) (lf 1080983764853276683) (lf 8781650087062056714310) (lf 12147925139)) (node (lf 12550840499) (lf 136355548954736) (lf 12550840499) (lf 12550840499)) (node (lf 1108007568621101266) (lf 1130522267282505802) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3244303) (lf 720660604922314774) (lf 3244303) (lf 3244303))) (node (node (lf 88521223348365) (lf 7896017206044386557996) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399583387) (lf 137998104625160) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810649) (lf 909815090625380360) (lf 1810649) (lf 1810649)) (node (lf 3211583) (lf 7969732114849716273178) (lf 3211583) (lf 3211583))) (node (node (lf 55528894341157) (lf 954862082686779444) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276495052932) (lf 134702522892310) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 6051198665889813790732) (lf 1957999) (lf 1957999)) (node (lf 3457387) (lf 7969759141945038684196) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 7453277329477995986980) (lf 286725)) (node (lf 125906229502117) (lf 918833288486420532) (lf 125906229502117) (lf 125906229502117)) (node (lf 47833655337027) (lf 138001997414422) (lf 47833655337027) (lf 47833655337027)) (node (lf 69826572574799) (lf 7010429357724455305228) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81000833945388945089052676) (lf 963872583899070522) (lf 7453340383171314171946) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 8855473085556978401338) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1130534359494672422) (lf 6375989319) (lf 6375989319)) (node (lf 16712130775) (lf 7969885229540465754124) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147990677) (lf 1080989262411497483) (lf 12147990677) (lf 12147990677)) (node (lf 12282388627) (lf 116555346772040) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 1130534362850115672) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195157) (lf 999883785980035094) (lf 3195157) (lf 3195157))) (node (node (lf 6936696433977169445004) (lf 819749698637578284) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224227824150620029082) (lf 134700509380616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913040483) (lf 792723697592205320) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 7969741122048971030554) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3219847) (lf 8781532974780047196196) (lf 1335431)) (node (lf 100617059360931) (lf 12214403126) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933166964805) (lf 1103500666297057306) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584210993) (lf 6272586616372495335436) (lf 7584210993) (lf 7584210993))) (node (node (lf 647185) (lf 15436144742) (lf 7969849220534656024624) (lf 647185)) (node (lf 8707655931444491223180) (lf 1032264) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698586323) (lf 1130511270421233712) (lf 14698586323) (lf 14698586323)) (node (lf 2056381) (lf 7969687075554907602964) (lf 2056381) (lf 2056381))) (node (node (lf 14563942549) (lf 94568469331996) (lf 14563942549) (lf 14563942549)) (node (lf 103915996881045) (lf 9150539935839179931724) (lf 103915996881045) (lf 103915996881045)) (node (lf 2040025) (lf 81365337014280) (lf 2040025) (lf 2040025)) (node (lf 3490077) (lf 999889283538255894) (lf 3490077) (lf 3490077))) (node (node (lf 6375858207) (lf 981879282807144492) (lf 6375858207) (lf 6375858207)) (node (lf 11732696719070564040734) (lf 138001997414408) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15906676933) (lf 972868784883023880) (lf 15906676933) (lf 15906676933)) (node (lf 3440973) (lf 8191327230915257237530) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630618117) (lf 1116978478823964700) (lf 7969786164642314584102) (lf 4630618117)) (node (lf 3288637449) (lf 954863185017077814) (lf 3288637449) (lf 3288637449)) (node (lf 99739700883462732043010058) (lf 1103500666699710496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 7010501415318493364236) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 7114129419) (lf 7305793459875714990136) (lf 1140957193)) (node (lf 11879702695) (lf 136353669906516) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 1130525564609478712) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162371) (lf 8191093040436098662420) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 837755301054070812) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015777091751) (lf 9150611997831264501844) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810651) (lf 90162369576968) (lf 1810651) (lf 1810651)) (node (lf 3260715) (lf 882806686598234134) (lf 3260715) (lf 3260715))) (node (node (lf 1319071) (lf 9150566939844758159404) (lf 1319071) (lf 1319071)) (node (lf 13624713411) (lf 1130496974353940492) (lf 13624713411) (lf 13624713411)) (node (lf 15503777959) (lf 855785088431357960) (lf 15503777959) (lf 15503777959)) (node (lf 3277145) (lf 7969759139746015428640) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1630343) (lf 12080021515) (lf 7453376409769309945894) (lf 1630343)) (node (lf 102816082649251) (lf 126456320278586) (lf 102816082649251) (lf 102816082649251)) (node (lf 14832738507) (lf 1103478676869480486) (lf 14832738507) (lf 14832738507)) (node (lf 2040053) (lf 7453250294686092181516) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 1117009264881107028) (lf 8191246185913173721150) (lf 10403094675)) (node (lf 97318457409680) (lf 15301689444) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232641372183) (lf 1130525565414785092) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 7231979442191768993812) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305635348) (lf 9150548916650155622428) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16711622837) (lf 1035947768177016922) (lf 16711622837) (lf 16711622837)) (node (lf 12913288357382309134366) (lf 891797393312530440) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3522869) (lf 6125039693076896153626) (lf 3522869) (lf 3522869))) (node (node (lf 12013854883) (lf 12080185396) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 1130507970007253012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098538) (lf 1071964470836232200) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457381) (lf 7969903254934091546656) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286731) (lf 3391859) (lf 7010591500505180471332) (lf 286731)) (node (lf 1026919682631049378) (lf 8043744285419708792884) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56630151012419) (lf 138004682096662) (lf 56630151012419) (lf 56630151012419)) (node (lf 69826438324271) (lf 7969660049559096819724) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95118293082253) (lf 1080966172666970123) (lf 7453376411968333201450) (lf 95118293082253)) (node (lf 130303739125925) (lf 102263037968442) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679505) (lf 1130511270018580522) (lf 1679505) (lf 1679505)) (node (lf 16577650871) (lf 8781623033578455236620) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295670933) (lf 126452897923174) (lf 14295670933) (lf 14295670933)) (node (lf 1482805) (lf 117656200593480) (lf 1482805) (lf 1482805)) (node (lf 1549287205854937160) (lf 693631310173929480) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3227927) (lf 882793492458504214) (lf 3227927) (lf 3227927))) (node (node (lf 8117414155484147122316) (lf 11543314476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107381) (lf 137999715434504) (lf 12685107381) (lf 12685107381)) (node (lf 15369789635) (lf 891802890870751240) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 7969786158045244817434) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 3441023) (lf 8781541981979301953572) (lf 1597579)) (node (lf 819750800901554310) (lf 119858981978166) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1477229061188665412) (lf 1130493677161185312) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 16175194289) (lf 7453178237092054122508) (lf 16175194289) (lf 16175194289))) (node (node (lf 81605370723245044590002182) (lf 1138794) (lf 8191237171017337569328) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 125358016593996) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 1130514568956166192) (lf 14430134467) (lf 14430134467)) (node (lf 1941725) (lf 6789122476433113088020) (lf 1941725) (lf 1941725))) (node (node (lf 14496825492) (lf 9150359765465805717532) (lf 14496825492) (lf 14496825492)) (node (lf 9002857884217955877012) (lf 9150566957436944203852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154224275482) (lf 747678904554258440) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244321) (lf 891803990382395414) (lf 3244321) (lf 3244321))) (node (node (lf 12819095707) (lf 8412634126500250615852) (lf 12819095707) (lf 12819095707)) (node (lf 860289795624386718) (lf 138003205521416) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1892455) (lf 891806189405683720) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 7231862355198526914592) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 11543085067) (lf 7305739406784581795878) (lf 10000375941)) (node (lf 1333096278577676296) (lf 981884781439172662) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 981896882577490058) (lf 1130496975964553252) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007219) (lf 7969732107153134878732) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 1026932874287022156) (lf 7453376419664914595896) (lf 3288473609)) (node (lf 12819226795) (lf 126458199326806) (lf 12819226795) (lf 12819226795)) (node (lf 121510330671253) (lf 1130512370872401982) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227907) (lf 7305658332095684329492) (lf 3227907) (lf 3227907))) (node (node (lf 120409073901723) (lf 117658213859356) (lf 120409073901723) (lf 120409073901723)) (node (lf 1107989974287311026) (lf 1117009263874359380) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1810645) (lf 104457765568520) (lf 1810645) (lf 1810645)) (node (lf 3391789) (lf 999900278654697494) (lf 3391789) (lf 3391789))) (node (node (lf 1335331) (lf 1026915281496997932) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 1130512367516958732) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 972878680487821320) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 7969786161343779700768) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138699) (lf 98963160465419) (lf 7969903258232626429990) (lf 1138699)) (node (lf 837764100167843978) (lf 12483280954) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 112713566560397) (lf 1130507971215212582) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 7305703363693911605260) (lf 2023543) (lf 2023543))) (node (node (lf 945853788618653843) (lf 1035945568885194763) (lf 7969885260326791331908) (lf 945853788618653843)) (node (lf 131953275027600) (lf 15435907174) (lf 131953275027600) (lf 131953275027600)) (node (lf 119311441748167) (lf 1103500669249847366) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195149) (lf 7969876226739257507860) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397525) (lf 1035913684658733084) (lf 88521223397525) (lf 88521223397525)) (node (lf 32439015923739) (lf 119855224012890) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967038111) (lf 747685501624123400) (lf 14967038111) (lf 14967038111)) (node (lf 3359035) (lf 7453205266386399789082) (lf 3359035) (lf 3359035))) (node (node (lf 8338730055520019054755) (lf 119858847760436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 1130534358286712852) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177957) (lf 1071965570347876360) (lf 16175177957) (lf 16175177957)) (node (lf 3408231) (lf 7305658340891777351716) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 8781478931584518651940) (lf 548899)) (node (lf 1026919682631049348) (lf 1026919679543509044) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 98531217821735768226848774) (lf 1130496975293464602) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 110621361578709332299202606) (lf 747674506507763724) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 6346382602072256233604) (lf 1105992) (lf 8191327239711350259754) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 14227767368) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1130522265135022122) (lf 1728595) (lf 1728595)) (node (lf 16712130777) (lf 891794094777614356) (lf 16712130777) (lf 16712130777))) (node (node (lf 117110136283269) (lf 136348770959466) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 125351439925320) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136903762043093) (lf 765688905285599240) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162395) (lf 747687700647411734) (lf 3162395) (lf 3162395))) (node (node (lf 2214846487) (lf 119858310889516) (lf 2214846487) (lf 2214846487)) (node (lf 12685058205) (lf 134701985955848) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 1071946878649925640) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 8191183115727181119514) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7158066364012550996100) (lf 116557292929035) (lf 6494019617145101828134) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 131953610063926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477229061188648968) (lf 1103478676466827296) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1974449) (lf 6125039685380314759180) (lf 1974449) (lf 1974449))) (node (node (lf 1433745) (lf 16644104312) (lf 8781541988576371720240) (lf 1433745)) (node (lf 7449485359) (lf 136353133035596) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 1130525564072607792) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523735135) (lf 8191075026037589147668) (lf 8523735135) (lf 8523735135))) (node (node (lf 1269787) (lf 100066027552796) (lf 1269787) (lf 1269787)) (node (lf 34638441930775) (lf 9150621000632472748108) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610379350171) (lf 882786895388639240) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260711) (lf 792726996127137814) (lf 3260711) (lf 3260711))) (node (node (lf 1318945) (lf 9150539918246993887276) (lf 1318945) (lf 1318945)) (node (lf 105015575691422) (lf 138004682096648) (lf 105015575691422) (lf 105015575691422)) (node (lf 13208400238163494748198) (lf 828759092217905160) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490133) (lf 6494001599448057430048) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 981879286095626284) (lf 8781478932684030279718) (lf 13221666949)) (node (lf 32438613270563) (lf 1080963974583681078) (lf 32438613270563) (lf 32438613270563)) (node (lf 119860392116362) (lf 1130507971080994852) (lf 119860392116362) (lf 119860392116362)) (node (lf 2023603) (lf 7231871351402665394188) (lf 2023603) (lf 2023603))) (node (node (lf 1187981) (lf 1117004866834595916) (lf 7969903268128231079992) (lf 1187981)) (node (lf 16040583343) (lf 14362329174) (lf 16040583343) (lf 16040583343)) (node (lf 9003002017000365523092) (lf 1130534361105285182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293443) (lf 6494019607249497178132) (lf 3293443) (lf 3293443))) (node (node (lf 8043618172539944263818) (lf 10469851164) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515577) (lf 981902374967394390) (lf 1515577) (lf 1515577)) (node (lf 14832803997) (lf 118753161560072) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 999903577189629974) (lf 3522861) (lf 3522861))) (node (node (lf 3422871587) (lf 9150666019036560490540) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 137998641578004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16712081637) (lf 891817184522125320) (lf 16712081637) (lf 16712081637)) (node (lf 3244383) (lf 7453340377673756033056) (lf 3244383) (lf 3244383)))) (node (node (node (lf 614411) (lf 12214919222) (lf 8781623047872106397734) (lf 614411)) (node (lf 26941055131661) (lf 918836585679126586) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758931085) (lf 1130512369261789222) (lf 13758931085) (lf 13758931085)) (node (lf 8121147447) (lf 7453313345080875483148) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 1035947770391609434) (lf 8191264204709729747014) (lf 10182981046450943836164)) (node (lf 3959857203) (lf 16107044970) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068487) (lf 1103512763877933126) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326221) (lf 8191246162823429537812) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186389) (lf 98967589650476) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559979) (lf 1117019159881777254) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827033) (lf 855771894291628040) (lf 1827033) (lf 1827033)) (node (lf 3506491) (lf 7231862351899992031258) (lf 3506491) (lf 3506491))) (node (node (lf 6778363941) (lf 131953475846196) (lf 6778363941) (lf 6778363941)) (node (lf 1026937276964839618) (lf 137999849668630) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676909) (lf 666609712141336588) (lf 15906676909) (lf 15906676909)) (node (lf 3359083) (lf 7010528450110397169700) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 7305793448880598712356) (lf 1204357)) (node (lf 6912663591) (lf 1116991672091082804) (lf 6912663591) (lf 6912663591)) (node (lf 126457193447558) (lf 1130511268944838682) (lf 126457193447558) (lf 126457193447558)) (node (lf 16108085422) (lf 909804095509020684) (lf 16108085422) (lf 16108085422))) (node (node (lf 7527046286980775231620) (lf 14362402902) (lf 7453313364872084783152) (lf 7527046286980775231620)) (node (lf 103915460010125) (lf 15435874376) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 1103483075587145776) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 6125012668180596998164) (lf 2056411) (lf 2056411))) (node (node (lf 10256777044238822162438) (lf 131950456062064) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 99517816152213) (lf 126452293746760) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885015) (lf 891789696731021320) (lf 16711885015) (lf 16711885015)) (node (lf 3293467) (lf 882795691481792534) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 131952938975276) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705591) (lf 138001460477960) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603336999258325028) (lf 855775192826560520) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260747) (lf 7453367395972985421850) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483101701) (lf 963856091224653852) (lf 7010555472807673069606) (lf 2483101701)) (node (lf 3825606695) (lf 918834386655871030) (lf 3825606695) (lf 3825606695)) (node (lf 58829040083011) (lf 1130511269347491872) (lf 58829040083011) (lf 58829040083011)) (node (lf 811091) (lf 7453205258689818394636) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 1032203) (lf 7231979461982978293816) (lf 1433735)) (node (lf 4228243495) (lf 125358553464916) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522516036) (lf 1103489673193881656) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 14093884494345342271550) (lf 7010501419716539875348) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 50031738707987) (lf 102265050841116) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104730989123407855654) (lf 963886875604074580) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 999880487445102600) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522857) (lf 891809487940616214) (lf 3522857) (lf 3522857))) (node (node (lf 158331889238032) (lf 9150548925446248644652) (lf 158331889238032) (lf 158331889238032)) (node (lf 5033730115) (lf 1130488178260787212) (lf 5033730115) (lf 5033730115)) (node (lf 16040911047) (lf 909823886718533640) (lf 16040911047) (lf 16040911047)) (node (lf 3490135) (lf 7453232291282698944544) (lf 3490135) (lf 3490135)))) (node (node (node (lf 188423) (lf 1080958476085461003) (lf 7305793449980110340134) (lf 188423)) (node (lf 90068884532267570048622602) (lf 116560715481146) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 182524098199564) (lf 1130514568150859812) (lf 182524098199564) (lf 182524098199564)) (node (lf 1859795) (lf 8191102043237306908684) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 981901276328181844) (lf 7305793463174249873470) (lf 1204243)) (node (lf 7583703085) (lf 131956025983066) (lf 7583703085) (lf 7583703085)) (node (lf 52232775721031) (lf 1130514570298343492) (lf 52232775721031) (lf 52232775721031)) (node (lf 3547567) (lf 7453277320681902964756) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 981870486714122268) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639541) (lf 1117010363385987158) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451415) (lf 747682203089190920) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391797) (lf 999907975236206614) (lf 3391797) (lf 3391797))) (node (node (lf 11476967587) (lf 9150404814656219037748) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 1130494775867523092) (lf 46734412161093) (lf 46734412161093)) (node (lf 16644964582) (lf 891820483057057800) (lf 16644964582) (lf 16644964582)) (node (lf 3514795) (lf 7453376406470775062560) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1663115) (lf 12482723851) (lf 7453277332776530870314) (lf 1663115)) (node (lf 1351104630041640972) (lf 8486484160886587736122) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854107422429315212) (lf 1130522264866586662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798679) (lf 7305793435686459179020) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408787) (lf 119855828156506) (lf 8191327257303536304202) (lf 14295408787)) (node (lf 12148170915) (lf 16107159664) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270019068102) (lf 1130525565817438282) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3260687) (lf 747682203089190934) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638221) (lf 9150395803058917769260) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911276715) (lf 134700106678280) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810593) (lf 972865486348091400) (lf 1810593) (lf 1810593)) (node (lf 3244351) (lf 6789149501329412243482) (lf 3244351) (lf 3244351))) (node (node (lf 99517413499043) (lf 981883680853655604) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 138001057775638) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856929895) (lf 6124985642184786214924) (lf 62129856929895) (lf 62129856929895)) (node (lf 3506539) (lf 6789194542823244169252) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 7969786163542802956324) (lf 548869)) (node (lf 125905692565637) (lf 8412670159695316156468) (lf 125905692565637) (lf 125905692565637)) (node (lf 47834058006599) (lf 138002265882646) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826438324327) (lf 7231790286609372577804) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000834017446539126980612) (lf 963872580610506763) (lf 8781505956480817807402) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 9150620990736868098106) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 1103478677137915946) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 7969903243938975268876) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295474325) (lf 125352782102539) (lf 14295474325) (lf 14295474325)) (node (lf 12550824099) (lf 1117009263874179144) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 1130534363252768862) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227925) (lf 747685501624123414) (lf 3227925) (lf 3227925))) (node (node (lf 8117288054694580748428) (lf 102266124582956) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227824150619963546) (lf 137999044263944) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181475939) (lf 828752495148040200) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 7453250302382673575962) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597575) (lf 3416479) (lf 7453376408669798318116) (lf 1597575)) (node (lf 127005338427555) (lf 112162400469046) (lf 127005338427555) (lf 127005338427555)) (node (lf 40136939708425) (lf 1130522264061280282) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194349) (lf 6493947545257412608012) (lf 16175194349) (lf 16175194349))) (node (node (lf 253963) (lf 15435874315) (lf 7305793455477668479024) (lf 253963)) (node (lf 8707709976289488486540) (lf 116561923440716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916739) (lf 1103490772168654896) (lf 14295916739) (lf 14295916739)) (node (lf 2007277) (lf 8191048004439824875540) (lf 2007277) (lf 2007277))) (node (node (lf 14564139157) (lf 7895981168451274506268) (lf 14564139157) (lf 14564139157)) (node (lf 9002857885867424759972) (lf 954875279644983372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1794139) (lf 693635708220506120) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 792724797103849494) (lf 3522845) (lf 3522845))) (node (node (lf 10805829787) (lf 1026915279751938092) (lf 10805829787) (lf 10805829787)) (node (lf 96114251522628260181950494) (lf 134703730999304) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15906676901) (lf 1071947978161569800) (lf 15906676901) (lf 15906676901)) (node (lf 3457357) (lf 6125057710773940551712) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483200005) (lf 85770362912779) (lf 8781442903887011250214) (lf 2483200005)) (node (lf 3825508361) (lf 8486466144289054965814) (lf 3825508361) (lf 3825508361)) (node (lf 99740291179273090748661770) (lf 1130525562998865952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056437) (lf 7231862344203410636812) (lf 2056437) (lf 2056437))) (node (node (lf 2214731789) (lf 131948912115723) (lf 7969876246530466807864) (lf 2214731789)) (node (lf 12819243183) (lf 14228111444) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 1103512762938409016) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 6494001592850987663380) (lf 3187075) (lf 3187075))) (node (node (lf 102815008792731) (lf 10469572636) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802102669479) (lf 1026937271729553492) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853205) (lf 91262015422472) (lf 14832853205) (lf 14832853205)) (node (lf 3309867) (lf 891813885987192854) (lf 3309867) (lf 3309867))) (node (node (lf 1319069) (lf 981879285223211052) (lf 1319069) (lf 1319069)) (node (lf 14161584323) (lf 1130500272888872972) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 882806686598234120) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342681) (lf 7231916398394055458848) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4899020805) (lf 12080734260) (lf 7969885243834116915238) (lf 4899020805)) (node (lf 6862972516324592599178) (lf 12483117114) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15906480331) (lf 1130500274633703462) (lf 15906480331) (lf 15906480331)) (node (lf 2007269) (lf 7969759128750899150860) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 116557293273172) (lf 7969903271426765963326) (lf 12013707411)) (node (lf 131953275027628) (lf 131956697071716) (lf 131953275027628) (lf 131953275027628)) (node (lf 65426780905495) (lf 1103512763743715396) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260681) (lf 7305766418486741418004) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888305635340) (lf 963856090620674076) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 136351858475188) (lf 8855473103149164445786) (lf 136351858475188) (lf 136351858475188)) (node (lf 105785658223678075989245982) (lf 909811792090447880) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359031) (lf 7010483408616565243930) (lf 3359031) (lf 3359031))) (node (node (lf 15235080355) (lf 112162266251316) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 1103489670777962516) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630363545428901930) (lf 909835981346619400) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506533) (lf 6494001601647080685604) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548875) (lf 3424627) (lf 7231952429390097743908) (lf 548875)) (node (lf 1026915284114751620) (lf 8412679166894570913844) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 1130491477735243802) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438291535) (lf 8191020978444014092300) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112710479126669) (lf 1116994971498381370) (lf 7969885246033140170794) (lf 112710479126669)) (node (lf 103915460059277) (lf 1080966173606936634) (lf 103915460059277) (lf 103915460059277)) (node (lf 16174915729) (lf 1130512369530224682) (lf 16174915729) (lf 16174915729)) (node (lf 2039929) (lf 747678904554274836) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626117) (lf 126452293746699) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387139475112869924) (lf 119853881704520) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1549304248486510676) (lf 720652908340805640) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3277079) (lf 891800691847462934) (lf 3277079) (lf 3277079))) (node (node (lf 8117414157133615890572) (lf 112161729380396) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107373) (lf 134701314785288) (lf 12685107373) (lf 12685107373)) (node (lf 15369789603) (lf 909817289648668680) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 7305739400187512029210) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 3473791) (lf 7969903257133114802212) (lf 1335443)) (node (lf 1035923583015338118) (lf 125356540198966) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1477220814650114056) (lf 1103473178908606496) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1974509) (lf 7969687071156861091852) (lf 1974509) (lf 1974509))) (node (node (lf 1187979) (lf 16107233392) (lf 7453376415266868084784) (lf 1187979)) (node (lf 3288719403) (lf 126457528238156) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 1103500667773452336) (lf 14430134419) (lf 14430134419)) (node (lf 1941693) (lf 7231844334202947633172) (lf 1941693) (lf 1941693))) (node (node (lf 14497022100) (lf 774704906270769180) (lf 14497022100) (lf 14497022100)) (node (lf 9002857885867424645268) (lf 1026932872340865100) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558297154224209946) (lf 792714901499052040) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277089) (lf 909818389160312854) (lf 3277089) (lf 3277089))) (node (node (lf 14966579355) (lf 8486421102795223040044) (lf 14966579355) (lf 14966579355)) (node (lf 105015844192430) (lf 134705073340424) (lf 105015844192430) (lf 105015844192430)) (node (lf 61029808136231) (lf 909820588183601160) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 7305649331493499338784) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 918828887084204043) (lf 7453313359374526644262) (lf 11074117765)) (node (lf 1333096279248764936) (lf 981884782781349942) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 112163810721930) (lf 1130500274499485732) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056439) (lf 8191093036038052151308) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 1026932871938015243) (lf 7969885253729721565240) (lf 3288604689)) (node (lf 16040452267) (lf 14362165334) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406084) (lf 1130514569895690302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3252619) (lf 7453232284685629177876) (lf 3252619) (lf 3252619))) (node (node (lf 120409073868947) (lf 119857237147676) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107986675685277862) (lf 1117009264277127252) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1810637) (lf 107756703105032) (lf 1810637) (lf 1810637)) (node (lf 3440941) (lf 891817184522125334) (lf 3440941) (lf 3440941))) (node (node (lf 2617548835) (lf 1035922479409578028) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 1130514566540247052) (lf 15235342531) (lf 15235342531)) (node (lf 16175128805) (lf 999900278654697480) (lf 16175128805) (lf 16175128805)) (node (lf 3473755) (lf 7305739403486046912544) (lf 3473755) (lf 3473755)))) (node (node (node (lf 106507) (lf 1080962874132037643) (lf 8191264187117543702566) (lf 106507)) (node (lf 837765199679471754) (lf 981886979388538938) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886871693) (lf 1103489671985922086) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523817079) (lf 7453277316283856453644) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220629) (lf 1117010364392734806) (lf 8191246189211708604484) (lf 1220629)) (node (lf 131953275011216) (lf 131956831289446) (lf 131953275011216) (lf 131953275011216)) (node (lf 122610110881991) (lf 1130522267014070342) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244301) (lf 8191237155624174780436) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397517) (lf 1116978477548781596) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414164371814629418) (lf 1080983765792981082) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245099679) (lf 765699900402040840) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391803) (lf 7969714100451206758426) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 125356405981236) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 137999044263958) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177933) (lf 972888576092618760) (lf 16175177933) (lf 16175177933)) (node (lf 3424615) (lf 7453232293481722200100) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 7305766427282834440228) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1035926878798266420) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 1130500273828397082) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110621361574202983892762670) (lf 765688905285681164) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7526974222789667537028) (lf 589835) (lf 7010591507102250238000) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 14362001480) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 1130525563669954602) (lf 5839167571) (lf 5839167571)) (node (lf 16712130745) (lf 909808493555531796) (lf 16712130745) (lf 16712130745))) (node (node (lf 7822230220957683957892) (lf 8456585227) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387139475112755220) (lf 1117018059967332424) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14564384981) (lf 792710503452475400) (lf 14564384981) (lf 14564384981)) (node (lf 3195163) (lf 765702099425329174) (lf 3195163) (lf 3195163))) (node (node (lf 4228128799) (lf 125355869110316) (lf 4228128799) (lf 4228128799)) (node (lf 12684992669) (lf 138000520839176) (lf 12684992669) (lf 12684992669)) (node (lf 195719848542276) (lf 765703198936973320) (lf 195719848542276) (lf 195719848542276)) (node (lf 3490121) (lf 7453340374375221149722) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1089541) (lf 10469212171) (lf 6789167522324991524902) (lf 1089541)) (node (lf 3288653861) (lf 136351656640566) (lf 3288653861) (lf 3288653861)) (node (lf 1663051) (lf 1130500274231050272) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 6493974566855176880140) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 16643981323) (lf 7969903263730184568880) (lf 1302667)) (node (lf 3154468903) (lf 13691240524) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 1103512762401538096) (lf 1744981) (lf 1744981)) (node (lf 8523735103) (lf 6125057704176870785044) (lf 8523735103) (lf 8523735103))) (node (node (lf 50029725442067) (lf 8043600157037493141532) (lf 50029725442067) (lf 50029725442067)) (node (lf 31339772698647) (lf 1117004865827848268) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733373595) (lf 891794094777597960) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309863) (lf 909820588183601174) (lf 3309863) (lf 3309863))) (node (node (lf 1297054836638056464) (lf 954857687458938924) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 860289795624386718) (lf 1103463281961631756) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13208400242012120989734) (lf 855780690384781320) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3539285) (lf 6789149504627947126816) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221798021) (lf 1026915282100977708) (lf 7305766428382346068006) (lf 13221798021)) (node (lf 58827831877675) (lf 1116992771602710582) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 1103489671851704356) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 7305658327697637818380) (lf 2056419) (lf 2056419))) (node (node (lf 11879587985) (lf 112158642372619) (lf 8191264197013148352568) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 125358956118106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834291348) (lf 1103490773510832196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3318163) (lf 7453250299084138692628) (lf 3318163) (lf 3318163))) (node (node (lf 8043618171440365453450) (lf 131951865233436) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3825655861) (lf 1026938371241181270) (lf 3825655861) (lf 3825655861)) (node (lf 14832738461) (lf 122052099096584) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 972885277557686294) (lf 3178801) (lf 3178801))) (node (node (lf 6644097059) (lf 1116987274044571692) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 1130488178797658132) (lf 1613893) (lf 1613893)) (node (lf 136355549855972) (lf 909831583300042760) (lf 136355549855972) (lf 136355549855972)) (node (lf 3277151) (lf 7969849211738563002400) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1155211) (lf 12214255627) (lf 6789194546121779052586) (lf 1155211)) (node (lf 24741897609229) (lf 9150539925943575281722) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738445) (lf 1103492970520854566) (lf 14832738445) (lf 14832738445)) (node (lf 8523800679) (lf 8191183108030599725068) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981059645083369476) (lf 119853881704459) (lf 8781560015069509140550) (lf 10182981059645083369476)) (node (lf 3959873587) (lf 16643981418) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 1130534361642156102) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162383) (lf 8191264177221939052564) (lf 3162383) (lf 3162383))) (node (node (lf 103914386186381) (lf 810742495758942252) (lf 103914386186381) (lf 103914386186381)) (node (lf 105016045559963) (lf 136347898544234) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967054497) (lf 882793492458504200) (lf 14967054497) (lf 14967054497)) (node (lf 3522875) (lf 7305649328194964455450) (lf 3522875) (lf 3522875))) (node (node (lf 3557072901) (lf 136351522422836) (lf 3557072901) (lf 3557072901)) (node (lf 954875284410613892) (lf 138000118136854) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906480301) (lf 5682263784414951669772) (lf 15906480301) (lf 15906480301)) (node (lf 3391851) (lf 7305676355290286866468) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 7453367401470543560740) (lf 1335429)) (node (lf 30239724199971) (lf 102266795671606) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035945575395639430) (lf 1103490770692259866) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957436235950) (lf 972854491231731724) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 139275) (lf 14362001419) (lf 7969822198936891752496) (lf 139275)) (node (lf 130303739076749) (lf 868424) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586627) (lf 1130504673351368752) (lf 6107586627) (lf 6107586627)) (node (lf 2056379) (lf 7231817312605183361044) (lf 2056379) (lf 2056379))) (node (node (lf 10256777044239291965446) (lf 131949851967499) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 103916265447589) (lf 136347495776328) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711885013) (lf 909804095508938760) (lf 16711885013) (lf 16711885013)) (node (lf 3375389) (lf 891802890870751254) (lf 3375389) (lf 3375389))) (node (node (lf 6375596059) (lf 136350985551916) (lf 6375596059) (lf 6375596059)) (node (lf 69823216672799) (lf 134703328296968) (lf 69823216672799) (lf 69823216672799)) (node (lf 195719848296484) (lf 882796790993436680) (lf 195719848296484) (lf 195719848296484)) (node (lf 3293515) (lf 7453376403172240179226) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630585349) (lf 85771235967004) (lf 7231916401692590342182) (lf 4630585349)) (node (lf 3288653833) (lf 918834387998048310) (lf 3288653833) (lf 3288653833)) (node (lf 58829979623499) (lf 1103490771094913056) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 7969714092754625363980) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 1138814) (lf 7305766438277950718008) (lf 1433759)) (node (lf 7449468967) (lf 126458065109076) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522515988) (lf 1103490772705525816) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1040505) (lf 7231862348601457147924) (lf 1040505) (lf 1040505))) (node (node (lf 85231410240267290920763402) (lf 8043618171436002656284) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 93696104730988573316399126) (lf 9150548947436481200212) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675162) (lf 1071938082556772360) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162411) (lf 909823886718533654) (lf 3162411) (lf 3162411))) (node (node (lf 158331889221648) (lf 963864886713696300) (lf 158331889221648) (lf 158331889221648)) (node (lf 6644342851) (lf 1130491476795719692) (lf 6644342851) (lf 6644342851)) (node (lf 16040911015) (lf 972874282441244680) (lf 16040911015) (lf 16040911015)) (node (lf 3178841) (lf 7969741125347505913888) (lf 3178841) (lf 3178841)))) (node (node (node (lf 319495) (lf 1116987274916986924) (lf 7453367402570055188518) (lf 319495)) (node (lf 90068884532267569981440010) (lf 117660227125306) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495237412451287052) (lf 1130525563267301412) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859763) (lf 7010528436916257636364) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 1026937272333533268) (lf 7969876249829001691198) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 136354072559706) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 1103500669115629636) (lf 52232775720983) (lf 52232775720983)) (node (lf 3383707) (lf 7969786154746709934100) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 1116978477548503068) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416639157) (lf 117656200757334) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451407) (lf 792718200033984520) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424565) (lf 972888576092618774) (lf 3424565) (lf 3424565))) (node (node (lf 12013838499) (lf 819754096684089396) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 1130500273425743892) (lf 55530505183301) (lf 55530505183301)) (node (lf 16644964580) (lf 909834881834975240) (lf 16644964580) (lf 16644964580)) (node (lf 3375461) (lf 7969885240535582031904) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1155085) (lf 102259413696523) (lf 7969786166841337839658) (lf 1155085)) (node (lf 1351106279510409228) (lf 981886980462428218) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5302214727) (lf 1103503965637296166) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 8191237151226128269324) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525670547) (lf 119855223881739) (lf 8781623067663315697738) (lf 117108525670547)) (node (lf 12148170899) (lf 16644030584) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568621101254) (lf 1103512764146368586) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3293455) (lf 855768595756695574) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682637) (lf 810742499382820908) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911211163) (lf 137998641561608) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777825) (lf 999887084514967560) (lf 1777825) (lf 1777825)) (node (lf 3277119) (lf 7231871359099246788634) (lf 3277119) (lf 3277119))) (node (node (lf 125905692565667) (lf 1116991671688036404) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839556) (lf 138001460477974) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826572574827) (lf 6272559594774731063308) (lf 69826572574827) (lf 69826572574827)) (node (lf 3539307) (lf 7010555471708161441828) (lf 3539307) (lf 3539307)))))))
set_option maxRecDepth 524288 in
private def p39196 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94c6308c8504762ed28e0c2cd07651b4e369870f023146f619883aea36f08b48bdc33102311b1e32d864f069e0ec2129c6c704a60a5465c8bb5076208fc124917b1909467e0cd8118a30f05bc8d446c78d8e02dc8de46c797a6094c8c491b51892031c163806f0d8e326c8db91bd017606c40d68d07181a30ac0af80e300ba27548c3919f015a0adc642822d066246fe08c919da33a1c228dec253138a46228dbc25323120b1c8cc8bd304a646248da8c49005e465c615815f0d8e326c35286a10552076c64282b700be00cc063918700de1a740d884551a0e303468089d501c614a48db51bb904a1c5a363cbd304a646248da8c49018e461c163806f04e21a7c34e828104de318401780330086465c615815f01061bac3638715076606c422a8d07181a340407185290281462635286a10d3e0a9c155807b059a1b623cec2ab0db307741374253a326326c36c8253236a32e413a8bd301a2464c64d8253236a32e436c827517a601dc1398c61009e02540b78c2b02b61b648c98c9b04a646d465c827517a601dc1398c61009e025404c879d08d234042949188a373208c3c4479d997209d45e9879d08d234028dbc141015a1c5c8d9c8250df11e7665c827517a605ec5f680e100e646ca004c1410e2e1c6c36586d30df21e740568009088946ce22b857908ea341c67489d5033e46ca8dac1a9138b1a7c4dfc2c70765094e36c9193193631248c389bf016606c40d68d07181a30ac4ea89c504a6032c5da51b3877a050422291b18e36200c3ce425381c60174039919f015a094c8d7c13f233a1c528d6c073055e033c8d049bf937e0ec434f865b0c9e0d3c8d5c2d1076546a634f869d230701e40aa49c5a306057c03b8bd2937f1a7c4df91a7138a32e41d980b305c9469e34f91a383520eca4e2d19319361b641398c6104ea2f4c0278077137e31245da91a302b602544e28345234b08fc64251a380b6033c8c382af00e646640d88d0713aa4686056919f8dee4676363919b8e5206e28ccc69f0765465e0d689c6937f0b1c65c82d1137e32128c2c70f10061cd24dfc23f176926e61af83b0924f209438248558c6a0ba236cc8550d3e0ebc36c83b290ab215449389be8db31b6416882c7190a32e411e823719923184494c35f0419215634e8855230a196432780b3036206b40d48d07181a30ac07189291a0244f467b850109ca26e28cac82b101526fe34e86590c9e06c40d68d07181a30ac2948d01227a33dc28084e5137d464e34f918b80f6462a8c8c46908a1463e36b8736924f1a94351869d0cb2193c05980b7036206b40d48d07185631242ae85292306340489e84510a02249c234818aa31b44f428047f7904e1fda8c5c2cd04d546262bc8d06a30b46248c28c2a841b083400f8214a313461c6248191014e028436c89970d3e1a7403c815502b205b40ad816f003a00bc06e8bed17a6010404186ef0d9e1c1c1078c6103f203ca8c3c195181946160cd8c0c925330ac624918313aa01c435286a30d3a14a449481410316062438d804d01321b4c22b879d088a0ef423a8ce8a307056c0ae815f17da2f4c8bec04d0129275634e84850902274e67b913d1a0127464318c60938b1a7c05980b5076d26f603182d110c7076c11646d98d3e0ebc5da86d910c61a642e88cc90482091c6428c61105b018c16881db045d1b6634e917f138a275c4e9886307362ed44ea85cf13a2162433b917d0fde1b6441686bd0aba146c4de517da2fa16ca8c0c0b3016a0eca8bfc6bf134145f611f8635197145ee1a28cc890c7218c327864706c61a6a8bcc0210066082a431c863133d27564eb86c113a9271e34f869d135701e40ac48638d7e26ac34e89c70d3e262c4318d050d46196432385090a1626fc4db84d122c203f40ab892f027230aa1d8c69f075f0ec405f83ae8ed70b5431046dd8dba1daa8afd15f0ed945de33485150d3545d60f281e70cc51b6e36d881ea2e704e40b2517181de04b28b7c81922db209c3ae51698cd645a28b5c67d081213a28b4c2f90651459e0f08034a2cb0e4408291628ecf20ac3b351638cca0bec1b28328a2c319a425185170aaa041c268515f90561d6a8aec499097d456e179821d0679456624880c0901f203c32151578e421ec640d87b08f931f24415871e8dbf1b7c3e4852a8eeb1f443ee8774a2ab1eb48a9c82b0f91454606b82e48f7320ac3dc514f8d3e0e141c3830704d14536390875f90361d7a8a5c557011f023c0e4818aa2930b341335147859609a28a2c5052287125c25e5141803a00c41fb41df83be077489d513f8796113289ec07d079611521c4c69f071e0e2289dc69f07111de64118778a273019420e8689083544de401870ea26b019420e85c18b7217043315133871a0bec19341e183be0784331513180ca1072897c065083544b603e8454a257194432e84faa253267c1c78a6aa24f035c17641fd81f607f401a44ff8592187a226c07d089913e627f865309f144962be86b2a24715cc3595121975214a45d8511f89f613e4344911ca23701f41e2911aa23b01941e1841ca237118c22651198412080401a51178aae0e5c35951158aae1aca889c8190fc3209c3f051118a9e1aca887c43f0a6120a64158828a21b194c32583632217149434d510981d6054a883c4a7095200d2882c1e3059608d2881c4090859) (ReplayFast.packedGroup 6 0x3948cb40a785b2029c8bd82d5234e1a943519223233206b4310861d125e062408182d922f60b543108215048a16fc5c8421585aa187431089b924ae312c2e78214a4af0b5492ac5bf0c4124be49780b3016e49548be925724b2057c2df8c30a4b316fc60952578b7e2f0a8bec0b3016e45f292ad2530916026a929d25324aa2ee40ae8bbca4ab058c0af8bd6a4a72f646078161177d24be49786bf1259488e34f8363075d029e05389c385aa1b3e314861c8d970c8c105413b85ea48ba053c6cb014e0644158805f23261a7434f86cf1386262411f924102762e4c5c381d3138e096c017801d006203740728743041e44b45bf88150b522ea43668ba1077a012400b46cf8d96094c8c9922324a6488403c86cea44348845f7819317e1494e619819517ed488e36582532326469c05c86cf047e2e4a367c5e1047e064434e8b831752066c22a8b870062271a365c2530562017c8c989a1237a08fc365812317062e4c5bf807303a6037c08c870f10061d14927825b245a488a365c23f04a6464c9148b930d9e1b2a928c11901c6037c5eb524f80be1bf439a80ad0c1e088a8dec69f237948fe12d91b3815a46cc3a0473f90461cfa90fd23f243e2f12926c57509f91b3e241848723e91b2e02f8253056a01cc05686fb0d9e1ccc37c86cb0e82074c34f825b0bc247d42d791bd0445492e34e8c93227a323a924c69d08a22f3422b80390109491e0e985af0445491640a8732a48703340648b7aa447033491185e11751490611b823f171948fe13c8275189948de11b8c2ca467205437251f58d3a2ea489e8ba4a2f70024036923317ea45ec0ca81a3246e30c2036c69f00da01c40398c1318c606b48fa517b80122fd4915805d04a648ec15a869f22f548f60ad81b6a4771a742418487247331e489e8c74a46f15e4640523580ba02b48d68120a46703345c8522b81ba038c91552318d3a13642728571190148be187915f06e11db6415876ca45b0334064919116f548ae8cb8c12979b1a7403e913d08a211a45e65229819e03345c5522795ee489635f8af8a447464c0668b92a44306540cd8c0ea43f09cc5e0475d8eba0c3a90ecc790b5e33aa90dc8250dd948668c88bc2a42f1a746098c230b5e44f461052158d7e2daa8cac643232a1f7a909c6b516d9484606a920f809e0252906c731241720943a052098326057c0568085240f1bdc41186eaa40b1a7c54485ff1505480e241848719d5480636791ff8df602b28fec8150f1947ee02f806118e9464603b869d232147e61e091f789ca105a8fac9c7059a47ce017826ea3e3461c61b51ef8d3a120c24391c9995a44f46544cc5a27a33ca004c0092312464c16882530d3e47245e291a3198947ae02e86d2a3a3037407191971829331664480c900de0ad4168869f18660ecc0c881b1035a2fdc64b8cc518294726129800923120b4435286a30d3e01cc15d91c923d60ebc1d98331032206c40d6818b23de09d48f98489019209d48e88bf123e22fba8f9cc47185247c60af8924a3a3017415d8073015a1bec367870d023247440718c28a3a3017434e8119023e004407184e523a2308489e8c22a3df2efc5dd8bd1177a033c02e91ed891247a28f5c2d1234d1d663ac80aca393094c00482d10d3e2f1c8d191c8a3d3038c36951e78346476602e8118a39f01f406051c9857601cc168869f186e0ecc0638191036206b45fc8cb5182e33160af848923b1002616880630012076c8e4800905a2094c34f91cf032206c40d681a9075e0cc466251e5a35a02b2369c6d30159478640a870ca35b1c3440a86fa998b01dc8e381db00c608bc8f285c50cb2193c28091db0d3e1a748f0805d198a2e2c5c38ba517262ec424384e514be2b2409c91ac998b017415a80cd0492306466280e30da71b4c37e51e5a3b630dc60b8c8917f232d415d805d01c6122408c870d0d9e1bec05680cb172d1d6637f82df0daf1b5c3ac51e3983209245c351e197fa09245c151dfa3ba30a40d18beea3bb066c0cf8c0aa3b701c40398c1480130b4434f80090765474e03b817b22f9473641187088013002435286a105a201dc8e382a300c6094c0598191036206b40d491d300e60aec8ed822d068a47328edcc4f17e630446168c5f019e12248ec8bdb80ee056c0ae8095009a2f6a8ecc05d2341475e2728120998b2ff4662805d091202b28e9c1a9035a06c40c8869f191230545fb8c9718660ad403880e300ba1224067917b815a1bec367870d22f60eba8e5c2d100c647261a2822c80131a9435082d100ee471c15182530d3a007c0178033232e473c0598191036206a404c809508aa115c0ad91c9005e465c0e686a50d420b448e382a300e60aec8e5805d0012474c60b8cb5195a038c24485290bc211248d88140a3ab200c38d51d3848a09cc5d491d1857601cc34e84830bc2270c12d87410d961be405680cf181e14a46234009989e30446168c5f18ba038c0678008a39f0b448cc51cda39a2e5c1238c9ea39b09141218b9aa3971a9435082d1238e0a8c34f91cb076e0d145fe8bf904862fca8e5c02f232e00cc34e81b108aa2fe45f98bef180e302c13985e10a52270a8e4cbf71866322460a8c971926033c15a807101c6002624485290011471e34f81e304dd33262d6841684a7094c8e191c5199231841238bb4a38b1a7c1a283aea387)) (q (ReplayFast.packedGroup 6 0x8fc95f421999762eec01c81af18164b140d68bff057a069c5f880cb0322016c05f92c7015a1be441286c90dee208c3758135020602cc05b869d0d3e086421e815702b6020c964c27105c910f60d38bf1016e1a7401880dd01ca115400b8bd5180e10f40b18084997748e411d8bf319764a1a963c07300de2fdc1428bbaa58b1a742408485180e44f460252c382b6055a960c1ad034e30e406581af19a6064402d869d25822f9406f811b09ca333489e8ccf00ea120405652c1835a069c61c80cb035e334c0c880b700b61a7434f923901ca2f240ab806f02b602b424084852492333a95fcca106762fe265dccbb17e54ae615b81d300e61bf439a80ad044616b4304862125714af614a92bb8c6a0bba95cc9d51a0d4ade071819b00e60dac19d813f24ee4ad68f08718989f1f643a346d98d3e313c644807b0db14ac69588c2aa537077494d52b388aa3172958c36b19354abe0ee82a6a55b0b0c63147918f061e42955c62b05d90a1603b869f050a09aa954c2c924e945be8b79260a40f481c05652a7809e0a2c0ee820aa54b1be405652a38076016c065815d00d61c14079525b81960314618925b17854a8606f8bf4a53f32241b58ca0a53b01ec613529b8d3e01ec140826ca533076c8e5528580b6031494252958196031461b8c2d250e2efa942c08300d648cc377527781c60462937c36b04b1494634f9250a4b3018c9395251835a26fa323c07304b1040e3239251115a1d5c57c929524b2040a932d2770159496603c86a50cb6193c35081a7138e461c011926f06a6309c15380d7058a0bb411785d324b14946323875700f249940d389c7230e00bc928526595f2040e35f81028c8f2be435f86468ebb209c3ae415580f21a94351869d0d3e0b1417280b301a605548dfc9c701ca063a323c64724ca22b432d864f020646fc1a68c53236a092462751bfa37e22b2323c75700f222b435286470d3a196c34f9285252a082c9128103034e05540b6832906c22bda94ac65b0c9e00bc0ed919706a54a1603c86a50d461a7434f801d00a6013c0ab8159034e063a940c2dd15e9499657c86bf03de1d5c03c86a50c8e1a7432d869f0206069c0aa89c7230e05b4017832d13e607cc4cd92518d4a1a8434f82ab0552478e161826e820722b43ab8103237f0d8c57b4c278d3e4a02081c65b0c9e04ac081834c8edf209c3b74c1980b6032c0ca91be97af200c3a24757a4ca305c3ab8bd71832048c8f14c19970e22b43ab8bd724ca309c60b8249047e3064609812717de49445674c27982e0cc426c8bef2442017408f870910461b845c38249048a08fc60c8c111826049c1af805303b6309c10892850b5200fc60e5265a4ca1a7c94a82c707664a5e0599288a52b1d5c5eb88ad0cb6193c093834ca4cb4994351869f236a0b1c1d9928b83621602932c0db25164992949c7470fb21bca948cc11251f034c946c29505c949460318c2709b2138461091c78b8a1082885c1190022096a3abc8ad066203bc885875702522fbc5c38c2700ba00ec8e38c1b24ca0684928870910461b849428c1701ae4a2e16292898c6a0bb2942c0cd00d610a42158c21183a494e2e2911ca38f0d148da927e8eaf48843ab8c170d4a1a8c0778189115a255492992871822034c03b83312512306c93282c517de471c172805d24a230548ed82710e1e0ae40e8880325094a263ab8c170d4a1a8c0778189221622b44aa9253250e30440698331068a0b1c6098bef05ca017c0e7925104e20a143878c1523b6200c15b92858e8a096a3abc6a50d4603bc0c4895501de494c60780cf115a442c1af833117de48845c3805d24a2091411f87091822304c411804f068a076c3ab8c1b04160acc13882df25071b0457c510b81de22b435286a31832442c1ae9283250a062457b89550a4603c4560528780ee034c14a920ea50b306432d864f170e0d3412491b5182d4a0e323864f0d362bda885c0ef0cb61a9432383292216286435f8a1aa217191c327910aa503078c165826ea4ff304c11f8c168dab1d1c00b87d90da949f6162822ca4f71d8439dc8090e7549de40186fc915b499c45652758c5a187236dc6db0f6949ce1628862a45f09146084cbb8d4a1a8c05f80b3034e49ec17248ad8d3e299c519869f05ee2be493a81ef075e22b41aa8cbb245e27ca65dc8ad06ca4962456cc1b115a1a94323869d0cb61a7c65d927324ee0ca293dc295031d49e68bd8c66a4eb1a94323865b24ea0cb434e869f075e22b460d927781f604140ab527595f21a7c93983af13e632ec62a836703f22b942ea86c115e949ce323864f06aa0d6c1ab910b14311f2e41387caa4e31bfc056526fa36a46223d7c8270f5d49b617a8310a4d70bd41b8526984de322a933c69f24c6299a932cc131836196c327869f17de0d4c19d8a2124c728cc1ce8af8a4c30bd4187525f999e120c66a525d80f21a7c136826b005e02fc4e3525b834e461a92cc6bf15ed48e603c869d0d3e48e292bc0790d3a1a7c01c803b17922f9491cc0e502e6055a8ebc2f7073a0dc28e9c0d123a51c1638288250dc51b1e60a85e11845029e16c86c70012029c11e82491721029e16c86c70012029c635823f173544868908b868d8f0b5405386210b7e1b1a8e8c2af0562318a4dcc05d192e323c8e881a323ad24be2428481247108561228c4a8207) (q (ReplayFast.packedGroup 6 0x1cb440a86e50e1a1e2408d84d90aea3344270842b199a332c65dc3c308351e2635286a3036a08640c5815b0d3e0cc41d7833b183606cc2ac80cb00b601ac01e823f19764afa304c219016602fc11f86092512305a304c191047e032c02d807124ee1c3c40186fd0e6a182411d92548c13016c0c892770e1e200c38488230dd61e2492d80cb016602fc02d823b05ca0bb4138924f0c120afc315928ea49f01c405f80b70d3e0734002826f178a057c04146098dfa01c40c880ad0e6a02fc34e869f044616b4310928f0c12493c5b68a8d027225c2947cc9b2536318292dc05b032249dc38788030e8a1cd437e8071019602cc05f81d3056e02b411185ad05ca1884138825b04b24ae4304836b036233523c4c0cb032202cc05f805b0f1201c493b870f10061bf439a8745047e08ec92a828505ca0bb49478271189a074c15b862b04b602b4111860918c149560c880bf0db2074c15b80ad044647bc2d68621197132ee05f8285251e317c62681b1256e31523c4c219017e08fc11d878897b3200c39781b88f134a4460b4219832202fc05b869d0d3e06bc0d3821919761e245ec8c8118624b04631925d04de09c4017803302ae11540ad8c7900ea4b6c92d81b718321cbc950880317ba1bc491c808317852f6694e92e5258649545ec52c380e601bc03a9257978a47de8c88c9297b34a740d381ad0322016c5ec8c8b1866032c92b91f70159495e94e80bf05820acc64d9275191147de65d81a7253a30cc065878923ed2f669618789197606b40c8805b17b2000c92b8119057247925ecd2c325ca1e2465d81ad032202fc05d80b700b61a7434f8bd902ae00bc01880dd08aa046438788030dfa1e3c05682b9057608bc6678cd50b5a17248fc8ccca587069c0659229018a4b0c61b4bd9834e4ba496c81ad25d24bac0ad81a70322016c05686f717b2208c973872904ea06e461b52eb85720abc65052e982b606b40c880bf00b64ba49618bd9015a0ae415d927519a92f663c48cbb034e064402d86f70df6208c40a87290e1a046406f81b9177e48e45ec52c3826a040c0d380bf01962efc8c892c318854ba60ad81a725ce09c40aa52e7818a4b943c48cbb035a064405d805b01061bbc3768815104a1c3437c811f015a136427282b90576333466a85c908414b9694e87891976069c0d781ad0322016c6698c47192e032c03982b925ca02b48fbc6f70df6208c40a87290e1a47da972d29d035e325c03980bf016e1a7434f92e519fa44f422a8cf300620f14243815719ca341c0ad803f084e464430e8bd10c5a4a1413a8cb4a5cb02fc23f848319e6341c971c5c90c411e263c481af06620864640929d192e04d408180bf017602dc34e822d006610f422a8d0725bf178467e47898432069c0c880bf016e1a7434f878924b630c496d92c118c649741378271005e00cc0ee815708aa312c0ad8c7900ea4b7c41286ed01062f0c142824518cd4b7e39581b6a58308644978cbb035a31b492d81350206064405f805b00e60ae405686fb102a1e349608c790bc2321431085ad23f216f463a52db807200ec5e1923917b94b0610c892f197602dc02d869d227a115463a83b9078a1394207842718e124be34e892e8f131e2492ac489087a27523c4d29d197606b492a87890f1a1e3c411881510061bac37d870f25b6322c96082bb087a335296dd2550f1a205437d929d034e064402d92df1866032c96d8075087a02b4970c2c119354b7e92a878d102a1bec09a8103034e064405f805b00e60ae405680cb245230dc96d92c38bc24b0a96ed29d10c6313292ad25525b5332605f80bb016e1a74667913d08aa333401983b909ca332411a52dba53a0cc40d381ad032202fc05d80b700b61a7434f822d005e00cc0ab845502b6310c6678c93019601cc15c91a0a4ab4a741988cbb026a040c05f80bb00b649542f082330b5a17148fc8c8e90c702fc05d8862a4ab0cc492a8cba93a30cc405f80bb13a1495605f80bb00b608cc2d691f9087a171467b4cbb843204d408181a7035e06b40c8805b17ea2fc45ff8c0b253a032c9628bf700e60ae405686fb102a1e3492a833125b6301c2f08cbaa5b702fc05d80b700b61a7489e8455180a00cc1dc83c5046a300c2d692d1884e1042963c5ad045d49560d78c0b258a06b45ff821917ea4a745fb82b9034e2fc4065819100b601cc05686fd10061dfc1d286bb1977303421ec0bf24a9086609a8103034e06bc0d68191017e02dc02d869d0cb6193c34f821706a608649688bf117fe302c06582bd258a4b6c9638cbb015a2eec37b86f90df600e44118825102a1bac364873304762fcc94d8bf703a610f411181570b5a056c3108083181a095c35d8a22a5b74b4411f8bf8a5a3069c96592d125b3032c9148c36a5a34b2c10c81350206069c0d78191017e016c11f823b186e1b6495c880325a14b5e24489d4a5ab18ac62452d3988644f462052d18e5e1c3c8fb523da47a055a967c8030efd4b36619929b18594a3605980bf01960314616928d177d4b0e93a8c48a3ef064405b805b0d3a1a7c08c81b701ba4b0a10cc1350206069c0d781ad032202fc05b805b0d3a086419d8c3919a608fc11d821b043a032c6508c552536322c03986350c3a335424485e1015a333c37d913d08aa205466683b90f1a47da965c0b3017e4a2210cc1ad0432) (ReplayFast.packedGroup 6 0x2f0689e8cfc8c0b064492d80ad0df620543c6869d199e332489e8331199a139491a4601978201b405f861d00121a9462a82dd253a4a4410c86a10d3e18143008c2b19364a8415181db00da4a7410c92b11856064405f80bb00b608b419883a1181a2f943be460180da02fc05d80b70d3a0914300822d25ba499c01981db0bc24aca300c21900da4a748ed819100b6180405686fd10061dfc37b88230e521a7419883a5074217fc3ab8adb027206da302c21900da4a748ed819100b6306c66a8c4d0c0318043028af898ab01b405f8bc10c3a002494e82190d3a1a7c62a8afd15ba29a457a8257182a322c09e8139073a30645fb4c5580da4a7405f8bc10c3a002494882190322016c8ed869f0eb22bf45348af50c164ac466a4c4d815a091437d8c55102a218c5ff870d066249da5e0c21900da4a748ed8191017e02ec02d86a50d42188c95b800925222f0413882a3054e076c8c8822f0b8a1d645edd20319ee11fc6804bc18c4606d410c806d253a476c0c8805b0d4a1a8c1228bc100fe00e40c58bdb04ea313460d8bff1976057c9424c4d8d3e4a844cd87591342182c6154bdb8d4a1a8c0da821900fe062c036929d032230546458bf702be038c3c48c19073a256a5e0c06d253a08640c880b3258a2fcc62a8c1117822f6c626836b0f114b1603680bf0176196c32781db045e08b42e7892906994b0637b80aca573464466752b7887a01b2950c36b130d4a4697582b319154a36066862d186d49a62de8ca8a4b71a742408485199e493e89e8ccca45748ac15f82c118d948ae64282bd19a9484e8c88bd2998b331467e51eda5a233928dec07118e22f0c01f815f010946362d792d0980b1aec1b583a297ab178453f406d80da02fc05b869f17ea2f545fb826f03ba08ec5f94bd580da2fd45ea8c0d047e1b945fc4bd580da2fd415b91bd18164b1410c8bef0d3a2f546038c038a522ff62f0921297ab463410c8bef00e2064405b805b0d3a44f422a8c0507720f142d78c03007e109c208878b0f1a209440a86c90df6005c05680e1019609045ea8bf102462ff28dec06d0432196c327869f03620d4c5ff8bef17ea08fc11d8bf917e64a6c5fb836b0dca30348de821d1446181c51051bd80da2fd411f8bf90dca08645f781b117fe08ec5f9929b17ee0dac8c68071057a06ac5f880cb0322016c34f922b237a47b4544522b981a1a7432b864f0d3e097c54187410b9a209489e86f9180e120c05651ed80da2fd411f8bf90dca303410c8bef03622ffc11d8bf325362fdc1b5869f237a17fc31a8a84a37b1a7432b864f181a17342f0913d180d463605f80b70d3e07340e9826f17ed45ee34e8483090e4b4a304c27104d506ce2f08c8a80db01b410c80bf036633443048c1b234e303a668c1ab036230e2304c071036618240368191016602fc02d869f19a208fc11d917b234e0ebc61b92cd06620bb494682b723da4b528bdd2cb19412036413880d0c85334666991a7188d06ce304806d043206cc5ee8cd1016602fc11f928919693346038833b057a064405980bf00b606ac93b870f10061d1411f823b186e4b3417281d306d609c412c4be5902a1c3493b4bdd985206ac60741b3873608642ac81c5036518260368c310356320405f91a718da196c32783530432304c05b869d0d3e1824631826f0066115463c8529125f1a7434f8a2d15c20e74530460980da30c40d58c81017e469c636821918261a74327869f0cb20dac5368a610a52157463c918d14bd01b630491bd00d91b9605f927480db2f7430486e503623204497922b00da086460980cb032202fc02d927718321c3c0af880317861bf414280ad18c60aec93a8c8497bb18243728c67138645ea372d1bd0362032c10c8191017e016c11f8cd1020608ec60b8c112536305495c88030e5e2f940db46098dca2f7411f860919a2086405f80b310aa305a304cbdd0dca08ec11f81b504321a943518cd1182e304414a818b0c1133460718c1917cb056c3044bdd8dca08640c880bf00b6304c63680e324ee2f9460c870d1786056c0ae881517ba1df48be8cd118c60ae48d7c36b07411b9610c865b0c9e0d4c0658191017e1b946098c6d00e20cd45f28bc3235e056c0ae8bdd22fa09c46688c6305720dac92792871896074412c92558e82209439581bca49f08646098c6d18c60dac15c827117ba31ac038819100b61a94350869f18ce0a8c9338a6d06460d9c9278c85247617fc3ac524f817e18842e9861c99a30a141458cd0a35f2f945e182191826032c0c880bf016e1a7c3c4836b18c609bc14281dd19a308546334be58432304c03880cb032202fc05b869f02be06dc3c4872f06d6200c63186f104d609c401c80828f13038c03891ae8dcb0cec3c48cd11976086460d80e300e2032c05b805b0d3a2f9403586e110461b1400b83b908aa1b946674be5816602dc01b8039007e2f249278cca8dcb086460d80710196064402d806b0dc21b9441188150d8a1cb400b81b9077a2f946654cd1817e02dc34f81cd03a649a265dc1b5043206cc65d8ccb085615d46684cbb8432306c07181b50366032c0c8805b1976046c38488230e5206e45f2c0b3016e05740af8be517920134927c475012d32ee05d84d90aea33442708cbb19991e2610c869f06620ebc19d8c1b01c606d40d980cb032202ec02d815b0372)))) (q (q (ReplayFast.packedGroup 6 0x4bbc327869d027a44f432b85cd00fa114496b819f0d3e4b5435d919101122a3454485fd09162a3a044c07100b602b437b88230dd601f434e845108ae04e4044924917862f1c2d786fea5ab32144e8c23f1971114e9778c9b08a6031453a4221827a01f497792d7033e01c402d869d19ba0884031929d19a22754056911b191a274422a4cdd80fa01b434f80c3018a29d41378c5d804a0302110d2ef073648ac34e813d00fa4b5c0cf807100b61a7c05686f710461bac1108453180b09bc0198454912300e404344538d764bbc96b8071033e0e6c915805b015a1bdc41186eb0c9e1a7409e913d0cae173403e869f19a2318c2d78a89027229d401c8c5f0109088603e80710d3a1a7c64d826b04de09c401981dd08a6318422b8469007a021c5e9413d8a52224409e8ccf05a20b1c976413d8a5204f46498891055a4bbc68092d7033e01c402d836b0d7608841628cad019a02b437e83a390061dfc1d14221a5de14a468086bb027a324c1b58c7925fa0e6c32d864f0d3e0d4c511413d91220ab405c92ef0a52340496b819f00e2016c1668c270586333c63c8cad0d76033405686fd10061dfc09e92fd074d04f697792d700e2067c44882ad00b614a41618cad019a02b437c88250d9202e46138c791a020b3466786bb017a04f437f85ad243a447466e803f0842107426c83b9002e088491a92b28dff02b437f87d9100a189430a4891a5de14a468092d7033e01c4036805b18ba324c15d8891199e224c05686fd10061dfc6024893819603349738c429123324c34f836b0d76224c44880c101b64b8262ec52918b93016036869f25aa0aec0cf8c04a5ff1aec1d14c5d8d3e01ec62e52fd86764aca62ecc2704de31e40ee823b18b9123e03e869d08aa009c247861ca5df4bbc36782c905a632d411f8c80a5df1b3c16982c9055a02e4294819f00e21a74977913d08a24644231845507724bdc31486190b5a4be497dcc75047e32a297cc05b090a480497a52f7819a03145e352f580b61e34208842718e208fc65252f399124bc611f8c62a5df0b4c16492ed995a4ba611f8c78a5cb1a7497252e7a36a32b2972c07d08aa009c2474c0f8d3e01ec1378025181d4b866568c930d4a1a8434f80d5179e0a9c96fc2752541123e34e807d091e1142607c6a50d421a7c03d826b04de03040ee8c0ea5bb000c03552d9804e030296ac3b3199d4ae613980a6891f123c0604c0f81aa0aaa21ec69f00f60b3c13780330d3a115210cc2cf0d9d01b605f8219087a0334062806d182e2ef48c89275181d4a5660680e300b64a3626c811a8c5b1874971862d195101b60e2806ca4e7341c2728c0ca3ef196432784010a021a746458bf7192e326c27286bb16a930f68c88bd0985b334c5e48529257129d664b8bc50a5247da300c62d191101b621e80c5019601b494e869d18662efc8c88c43251a31242f08a75073618042948b0f80d22c3a53ac43d019603145df9191188601b494e8c33251a31242f0869d0d3e30e4616836b077a29fc61e843b08ea29d2616c43d019603145df9191188601b494e8c33251a31242f080cd186e028c10c91db01761a94351865b0c9e30e41b58bf101c61b5494a8c2d0312076c14a804f24e61b2c1a646d580b600f40e886d504bd4a3621e80cb017e4a3430e52d397fa333a2b1c6bb0ac54b461b58144a2fb31048be8bdaa59b001c03552c797fe301c962c44308954ade35d92de8e031c04056478986d61a7c3c452b3981614a4603525b981a120c603522fa53a323c97191eca407480c15c82bb199a4b8c66a5203a53a322c64792e313a947b69258483193533264ea8cc8a2fb057c5e649d38d3a274a8bdc69d199a334c89e8529199d33469258529192d332664582bb19a932ee272811a98bf115c2284c5580b6046a21ed2cb0879313605980bf05c9303e036929d0432300e0818bdd8d8e30aa225c5e10895275615c92e093a31bec40a878d077200cc02d8427258e1042431c4d90c0b038c08d460199a2334c0d48c46887b01b43008605194210f4004460580da180430291ef087a32e2302c06d253a18046448219182e0dac05f869d0d3e1814654913d195a4b8c65c87898bc21adc546444385720dac0098015028a110c12f4605843201b494e91db0c02322415c819100b602b437d88150e1a08643008c1700da4a74644836b0322016c35286a1087a32e43028c3717f2038c08c87890662056c0ae815f17be2f1c43182a322f91816200864f0d3e19640d58bf90a0232d427286bb14f51806036843d0c020864036929d23b6016c34e8009252227446688c1b19aa322c6698bff01c6300c30249d180da4a7400492910c0208648ed819100b61a7c4e88bdd015a275437d8c0f186620541b58a6d14ce1e342f08c5497bb120c62649d5835618040368009253a4a444e8821923b6064402d80ad0dfa200c3bf89d50d762f7464b836b07420cc4431824518bd275610c806d253a476c00492910322016c05686fd10061dfc1d283310746275412292dc93ab0864036836b10c648ba4e8c21900da4a748ed819100b6312495881ab1a0e275405686fd10061dfc1d0824513a1315662680b700b61a7435d860718aa06ac621913d08aa31041dc83c50822109c61e4c55816e016c34e8cfd227a115467983b9078a47b2626c69d22f6122424381ab1989) (q (ReplayFast.packedGroup 6 0x1a742218a8d0ae20b5c26c84170b5a45ee31486189a0b274415c8071033a016c05686fb102a1e3437c88250e821c5c04484431519332e66592a91a01332e4e882b900e2067402d80ad0df620543c686f9104a1d0438b808900da1a742218a8d0ae20b24646c4d9081e15d42148d04951b01b402d869d0ae213642078417085216b431085751a0927460ce808900e21a7434f89d100fa44f422a8033151a31c4613843d04de0b0c97d848725a931c603e869d08aa0f1421b81350d4a1a8c9258c8d084e46442bc8bc5031630cc0af8946951b1a74036857109b201f422a83c5077200cc89e839b00b61a7c5468c27087a09bc91582c3015a1bec40a878d25aa4bec02d840f082e109c2d78c70951b1a74036807d08aa0ee421b805b24962a343c688150df602b4156848f13a92746044806d04322744665848717b6120c8f6806500f6309c91d823f195a0b0c66e4ccb93a20b040ce808900e201b402d869d015a1bec40a870d19964a744318bf699d34a741e08a8d80da016c34e857109b2103c2148a8c999727440448ccb19d202240ce82c100e2016c05686fb102a1c348bd918d80da016c34e8bf510c7218c2b8517b8582016c05686fb102a1c341cd806d0d3a15c426c823f224f016c95f811f17f131f62ba8c7c99d301ec036869f19cb0b0c137802519bb036c0604ccb858201c40ce806d0d3a318c6658bf699ab105c668c4d90ae127460448219193601ec6138c850c022742665c57101c60cec616c4d92469180664d807b184e321411d928e84330674038805b19964a7416992e30c3a323c10c8c2d0f1a205437d80ad05661802665c06d255230f4979421984420864647422188fe088264ac2b3057a319a62fc69d0ae213640ce8071187a318c09e8bf6987b0b3c6074c2d8d3a01b42b884d900b608841e08417081e16b42148621059e2a362ba8c9484430864649413d81c60cec91a40898d3a4bbc044813d227a33cc1108a8d14e2334c8ee8a8f9a0e0aec243807100da016c34f80ad0df620543868a8f19020b441db833124ee302a538ca8d00e206745384a8d818a30f2538cd0705761a7489e8cf3090e01f402d80ad0dee208c3758a71196a46445448bd094e31a7489e8c2d1a0e33cc24382bb00b602b437b88230dc21bec40a878d151a341c679848700b632042d792cd08210886044813d192e01f46138c8114e20882616c69d227a33cc213911b19c929c603682c3137104f697780891a0e33f409e80cb019a03146238cb517a246d46698285192e17841b58a70950718d48934a718d3e01a4538443b8b5e2a0a142c2c3050904f697780891a0e33f42418071026a01b402d869f027a334c21d8c97057630b464082d1076e0cc48ef91e9256530b60448a8f8442271603689c4887701b434f91c0827b4bbc0448d07027a4a743c48c968747097c008813e827b4bbc0448d07090601c40ce805b058202b437c88250e82320409e8c970bc20dac0e9825e827b022464092ef1a0e120c038819d00b60b04056813d044308fc65a413d80f61be441286c90dee208c375808900e2016c34f82c3050a09ac1378bd104e2073401c8891010610ec09b801681134bbc036813d011208841d18a8f018a30b416889b900112a3e04492ef027a08841d183e5057601f496b819f00e2016c34e80ad0dee208c3758a8f001232845448c2c951f04f41108a8d80da1bfe16289b88747067c038836b151e0b1437f8a8f058a0ae496b805b015a2a3437e86bb07452a3e031807d00da2a3c602c0c301812a3e15c92d700b602b437e88030efe301497f8a8da5ae0ae402d80ad0dee208c3758cb900fa1a749098a8984ea317c4484221811204f49778cd104422a240628c2d058e1bfa544d2ef027a0224668822107ca01f434e8455078a0ee4156913d25ae067c038805b015a1bec40a878d15120b1c97d92f90b5e49e2544d2ef07ca016c8bd8c6d231a332a110c07d0d3a11541e283b9055a193c89e86570b9a094496b819f00e2016c34f839b06d60b5c11080ad018a2f3490986bb151216bc90c4221855a193c32b85cd033e1a7c11086bb15122a342fe8635151d088637e88030efe1bec40a878d0c9e195c2e692d700b6321467b8ce90442109c2ae840e99a304f40368cd113721bfa668c08925de33441f282bb0d3a04f489e807d25ae067c038806d00b602b437b86fb104620543758cd525f6464488d845108aa115c01383b901824bd406c85af237a30c266acc05027926e603e869d13713346977864f0d3a04f489e86570b9a0224036869f06d6334435d8a89151a17f49728a8e99a34b54602c69d00fa01b44dcc0db0f0f4b6422a42218d3e2a2410e83a6811301b434f808904424a748d58c8a844302241108787059a0b0c636896b847e32823c3c221027a01f434e869f1809114e2ff8603240a04e44b543e584a63352110c0890d3a04f489e92ef25ae067c038805b1936318c64582bf07ca3374900822087cb022464582c725e50886386806d0d3e0edc19889b917ed022609e807d25de4b5c0cf807100b61a9434e86a104420ab4228845508ae00cc01083b9078a022494e82c519a23234644803f084e033453a80ad00fe1bdc15388230dd61e1c04383e5243e16541074089827a01f434e822108aa00cc156869f08a60b0c13680890dff464497b408984e2) (ReplayFast.packedGroup 6 0x325a47ec6fb102a1e3494e8ce9192523d60ce819f19a5110e036869f137e0224036869d0886036c47e92a924be23d492748fd888601c4036805b0d3a23f46698c3903264aa42b8922b09b202b437d881517fe1c3490948fd8886036c044806d0d3a4aa41f288f5199a019489e8ccf036603041618bfc83671a7403d81b311f123d61f28c6d0d3a195c327869f080216bc2e688f311ea2d9453e8b69018217fc1618b6719160b8412b89c088870224036869d0cb6193c0ce844311fa4aa44e9895d227a0d4c92d8cfb24760cec527860b149929ce4118a7292bb1a7404481350d4a1a8c5ed9191223615e42ba818b19b245f4677842b12b9274e34e806d011204d434f8401090e2f6c4dc911b0aea0b0c67092b114dd23f634e92a925ae341c243848317822dba221c19d00e2016c22192a9245602b437d88150e1a4634221819d00e2016c03692a9245602b437b88230e521a742b884d9027a15e40de8bf088870224036869d0d3e4aa42218c81190a1aec06d8a8111fa2404060836b2559110e0ce807100b64aa491580ad0dfa200c3eb80890d3a1a7c8e88401227a110c4e9836b14fe4adc54049d380ca01b44e99275992e493606d91de93a70674044856288870674038805b015a1be4412879b0e821c5c044869d0d3e18044e980db06d6074c22184451112050c12c84570102056c138809b17a54746044806d0d3a195c327869f0b9a2dbc92685af11e62d9453e8b6906d61aec2ff8c9723a22d9a926c0890d3a1a7c683860124930dac90fc6b9150148663c59205904a1e6a8efc07b05860302228c07d08a1477696e814496df1a7432b864f0d3e33cc67b85cd0d762da45408b6d11fa17f41b58b6f191e4746161869f00f609ac171c2e301812ff65fe8c8a8acf1aec2b3470998c60a145e1413797920a14645408980da1a7c04481370e12032c0668c39137e218a384c06d0d3e1c248d591d10e124a748ee81370d3a3334650913d22f64a4492f91dea3a31c24044857923a247148f4c5750261474616c91dd0e120b14316806d0dfe04dc92f92048e131a74044806d0ae2136409a87090bf647448f4843b0af2488493c9219047e47ba90cc07100b602b437d88150e1a08fc5fc921381c631528f4c9c523a31c242fd91dd026e1a7466691e9227a497a384c13707ca1c241f2919985aa01b48cc4709811204dc34e806d0ae24aa48ee84d900e231b46668ca1187244f461e91d10326333c5ff8c8b23be110407181d318aa1c24387882310061ca43a281b90272097a902d20323bd480628d84fca3d348ac8efc0890d3a01b42b884d9026e01c402d8bff01c6066c8d6c0ad235a046a003c0ad0dee1bec41188150dc21e340358007081d30e62bc8c38a3bb1004044806d188146f609a922098fb036c4914c418d3a15c432786592499274624384010d3a01b42b884d900b627441dc83c1150a48746658414950b1a7489649d1890e1a74036857109b2016c2078417085216bc63e48738d3e4814542443b856a0afc6334137811201b432d864f0d3e0e6c09b80c30196033406288630f120dac43980770876248c5e68579188630c4954835317e231244c5c33b12871784510443b811204dc06580c510e601dc06688630f120dac061806d1246464421d492380c60b1406048738af22efa21dc4010cae193c34f92a90b9a15e46218c491862178421d48638af230da3c4c57918660a145df445399360a145e9413780da1a9434e86a10d3e2744128836b0f1210dc03e913d08a204dc8de84530dfe32a45e6886310e601fc13a89d30c160a9c4c544538d3a022489e8251026a1a9435186a10d3e114c9548ca9179a01fc13a8579054e31040c5815f1245114e03e869d08a244f421b81350d4a1a8c32b864f0d3e274c2e68bcd00fe15e4245917d0316250c2298944a37b02243c491bd13a14706169848ea37b01f434e8455078a0dac34f857514b23386214842719c104de34e808900da1e242b884d900fa11541e283b908a2115c89e89d105720674038805b015a1bdc37d8823102a1bac3c6870d237a336401f8137231a1bfc6548bcd04ea021a09bc78900fa1a740448455078a44f403683b90ae213644e882b900e2067402d80ad0dee208c37d88150f1a46f466c803f0df2209436486eb03a6005c09b9248a37b016c2078429084e15d46704789833a0224036805b0d3a15c426c8789180e038c08d870910461ca42bc81bd188545ee16992e28f1327443c4836b088221ca67dccfb0e1215e44118c4914e71ca40de486385a6218a439c69f14cd218e245861c8f13274415c819d011201c4036805b0d3a02b437d88150e1a21cc3c48863180d21ce53989d1057201c40ce805b015a1bec40a870d011233ec682887299f71a7403692950ae121ce34e808900da15c426c89d1057201c40ce805b015a1bec40a870d06d6463409e8c0d10e645ec646c23f24d121ce1648872827b0674038813c90e70e6c036865b0c9e1a7c93a8cf700ca33741a98c0d067621ca539c9d106d6022434f8c8d0f12332c35b8a72999710a42ba8cfa991b332c6468d011a0b0b4c3674c8d93a20ae4038819d00b602b437d88150f1a1be441287410e2e0224036869d088634141698c8d0ae1332e66592ed13a20ae4038819d00b602b437d88150f1a1be441287410e2e09441cd808900da))) (q (ReplayFast.packedGroup 6 0x2fda306c33b02311816624918717a5180664d85af18c5114e64d8c6317ee1aec19d8a5288870af463143b780f246a40ac802301ca030406980d7031d050e8dc86e0826f0054036869d0d3e306c645807923e60562044c1a1034a302a00ac06d0d3a022400a80cb019a04dc0a192f7186e464444981b304a6270464485e1161d06ce16a91a68287271409bc015019a032c0448143026e06cc4318443196906ce0448143036601b41db82c500c6274a0d9c1b3026d0ede09b8089002a03140a180cb0d3a180461c8bc907ca334c8c892d2826f00540668143019604dc4318ca11972181465a413780da022400a80c50286032c3c48137076e018c94e82c50c1a325a1dbc015018a1c2406587890286114c0368089076e2dbc03292750c0b1aec00a80890d3a01a458943b78d3a195c32784010b5e17344798b690d7649d20a1c015019a01b49548143194206ce1b5801501121a7434f806914dd00561db8015036618141298009043208fc91d4605a33206ca247ccad090232d20d9c0890d3a1a7c0d9848f06d62982247c015091e4b5c34e925f07ca334c89e848712b9123e682848f0c0229f2247c015076e01b430282d30c5a123c23f8cac8c0b0edc65086018112158e32d864f08970d4c49741b3802a0edc044869d0cb6193c0d992d704320884243848323da01ec613844912ba44f41a9892f199d112634e8cc48443326c03d8c27234908668f78cb8836700541db806d187a322c0d9924b086e120410c8c96836712141108c71192d050e61e8c88802b0edc36c8015028600245a84143a332005636c83b7011201c402d869d11ea158c94e9291015a1be441287170e821e6c48086050c02050c1f28ccd227a333c0d985e108961124009801508ae050412d815b04e209d45e480d50135050e94888f500e21a7434f836b111205140a1801101c2038c0ad825904e209d41398bcd258e2742300c605120223d4038805b0db20edc2b1929d252202b437c88250f361bdc41186eb01121a7430083e5149a333c03e919115122f22300c605120223d4038805b0db20edc2b1929d252202b437d88150f1a1be4412879b0e821c5c044806d0d3a1a7c1b58a7f150222240a2814300260044070815b04b209c413a827313a218043038cd514e127465f68bd318c2014c546460591ea01c402d86d9076e158c94e9291015a1bec40a870d13a2323c3028a8f80c6471a4e8c563253a322c48088f50db20edc948808900da24bc94e80710d3a0cc48fb8bf70ae2038c61649019a0a158e36c8a7d11ea01c402d8901245602b437e88030fae1bec40a870d01122744642918d0ac63202546c0d50129274611f86d8920323d436c83b713a24bac4804a7d847e31b24e8c6d9076e2a3497848f5833a064c61c88f492030224038805b0d3a1a7c05686f9104a1c5c3a0823f18da0dac4448145028600440ad825904e209d41398bc32422312a47ec45709251b661db808900da1a7447e89011972002463386d916ce270464485e116da090464f9223242927061668c0e8db300246338cb90d4a1a7432b864f0d421a7c20085af0b9a2d9453e823b0db209442f08257195a27048c882a68db3322416686d89203466447ec3b7011201c402d8ca1033a2f0465c82c1015a1be437d86fd104a205440187170e821e6c38687d711fa2d9c480929d258a3222480cca1197206740448c67151e158c65a48fd876e32840ce807100b62f0465c82c1015a1bec40a878d0df220943cd808912024a7464488fd088610a453885751961240665c89d112012f0668283b719420674044807100da016c34e869f192a319c05686fb102a1c3461e8a8f253e487c65a4b678d3a47225a8c23f24f12a3e036869d0ae213648934a8d80da30f2480c4010c9e195c2e6869d1942319c65c8cb50d7616bc5b448fd80e2016c1db92eb015a1be441287170dee208c370825101124a7c8ee48f9996a13945fc44439942180465c443ba45610ec8e143b7811201b434e82d90886018c16283b7151a48bc31688fd07ca036c06089010c1623e247ec08900da23f2546c2c5080226e49548bda876f0edc8de91b50af223d21dbc443058a01b434f83b3076e110c162929d00c60b64044807100da016c3169203015a1bec40a870d13a62d9c47e860c93a70f9406d89b917aa030247ec69d0d3e2f02306c69d1936322c35d80db12020302300c69d0d3e0dac35d8a80876f110c162929d011201b434f84010c020edc19892a904a623f43068c4113a51bfe37f80ac8c1b100432786590ab2140430648fd888601b4162929d011201c402d8bf713720aec60380ad149a1bfe90286f88c1b01c434e80e309ca2d445aa860d2469180622182c5253a0224038806d00b64aa466480ad0df21bec41288150f361e345fe8601151e29c437f88fd19960f045268a8c8c0301c402d8443253a0b149548cc9015a018c044806d0d3a1a7c5e0860097fb322c1f289b9149a333a300c6fd10061f5c04485630c012f560d98cce96cf0b1494e8063011201b434e869f16ce15c43028bc186d6222466e460589b2016c3028bf696cf1a7434f8cf3192e341c89e836b17aa33f2547c6fb102a1e3437c88250f361c5c221929d011201c4036805b0d3a29c42b884d90dfe103c47e801325a129c604480711a0e325c5388cfd149b0f0422549d3951e) (q (ReplayFast.packedGroup 6 0x54036869d0d3e022460d807902b200c41db801501122ffc60d869d0d3e01e4036815901ba008c017811d11e6040c03a821918da4a7464581370bc20f94169841b0442068c0ca8c3919a5088602d82210159106e23f917b1999088602d86fb102a1c348db4219823a25ac044c11d00da1a74044913d04324a7409b91c112021a7489e807d002a01b434f84490d3a01f4036869f042a0054036805b0d3a305c5f791db1856033424380ad0df620543c68a8507720f1460e8427081e136427285711851086608e80890d3a01f4036869f08a608560ac803108a9022600a81030112085494e86d90112085494e88890d3a1a7c03c806d02b2039406e8031023a23cc4ea841d00b608646758c07192601cc11080ad25ae106c67e422180c6016c37d88150e1a088210cc089042a4a74444869d0d3e01e4036815901ca0374018811d11e6275420e805b00ea08640568bdb0902120c683841b8ae215e4277812c84330054081929d0c5a018c02d86fb102a1c3410c85e1191e088608d84d90835086637d88150e1a018c02d8cf7023613642e2841e842b04740368453235208540d08197038e2fc210ac11d083a08549748b66842b0224915811d083a114c3028251042a08642418220842b497413880750d3a1a7c03c806d02b203748d4815b11e6016c05686f70df6208c40a86eb0e1a183411f92db01062f0c14582148c1b016c5fc860d18cd181634e869f00f201b40ac80dd0062008c30287088c0306845f7441d8112047400a8103083a4a7444488f30db2222434e869f00f201b40ac80e513aa10045ed805b0c021b1c6498beb00e600ec05686f710461b84665806a8d8f1a7434f807900da056406e89d5002a040c02d80750c5a02b437d88150e1a4a342b8460191121a7434f807900da056406e840117b60054081805b0c0201d405686fb102a1c3431686c70bc249cc08d46c780b632ec64b462d8c5a3032300c05b1926301c67e807309ca46b2247ccad1912178465c441d8802240434e806d0c9e100432c86c7011248ac08e845300f223cc34e869f00da056406e840117b6016c24780ad0df6205438688930112047491584530d3a1a7c03c806d02b20374479840117b608fc20e448f8cb2193c20085010cae173403a8d01180e33f490e84e511d9107665692bf17f223e403a923481130054036869d0d3e1804044806305a645ec61080792352056406080e50f35022620e81a1032e02242bc8bf0883b0474229807900da46a4479869d0d3e056401180e5121e0b3c06e8c9500b6123c2b884d9083a318c5fa8c7900e6046c38788030dfa2614056441d8d3a01b408e860108a601e434f8159004600c44ae823f083a32a24aec601047e25724dcc33b0241261632d864f06a600540818441125d257608e9268891f0474300845300f201b434e869f02b2008c018848f18ea16f420e448f823a1804229807900da23cc34e869f02b2008c06e8031192a08fc08e8cad19524afc5fc848f00ea48d464684d90845243e03680c10f371a94351890e8c0301b435286a30d3a1a7c30080792352056401180e50f360b4c060890f81b203540c7479b88021804480811d11e61b3c167879b25d92406036869d0c9e19640d0819701122fc42b8857709f923ce03680cb019a47c497b479b878211fc03a8c950d3a1a7c03c806d02b2037402d80ad0df21bec41288150d921c34979879b11272fd4918811a8f371a7434f807900da056407280dd00b6074c00b803b047e2f7a363d2010ae11806682811d08a7005493f4137a5d64a44644411d802a040c036869d0d3e4aa408e8c1b07ca01e40ac8031026e17841dbc455199d04de08e81370586322a08ed2a900da047494e82c5076e1b1a08ec01500da1a7434f8453023a01f489e844988aa30840188158823b114c954922b002a040c036805b0d3a196c327869f0f3601e40ac83b706a6008c01880dd058611242b884d90e12224c2f08c7919d6301c0e9833b0c020472449cc9317ee0684302470980b6303464d8c8519ee068419d81d30e12180638788030e6a088c2d6841c88930b0c34e869f00f201b40ac80dd002a040c02d80890c021814925844918f2301c0e986bb0676288c08c82570e1e261440182e10e6a29542fe82228c0b1a7434f807900da056406e80150206016c03a84830bc2318c5fb833b02321c3c40186fd015a032c0628c33230e2f12300c0890d3a1a7c03c806d02b2037402d8c9b1a0e1c2403992d70e1e200c37e86050159114e34e806d08a615c4200864f0cb24802229c64f2552195c20085cd24560054036805b0d3a0224229843700fa115401883b9078a271c60e8c2b1852485c21384870d761044487878d102a1bec05680c523222ef2229c64f2552195c20085cd24560054081806d0cb619645ed8893076e0d4c28082c308a601cc47985e1243a33f460386bb0c0123ce34e869f00f201b40ac80dd011230349398c85067648d4302c0cb018a1812449c64f0cae10042e6801500da30ac6098c291112036c35d85af00f60b0c48680c0876f1a94351869d0d3e0eda444c0151805218e03992348d8f0054081806d185626e4363460189ca2d6a229c64f0cae10042e68c970c02114a3cdc015020630ac60986c7253608ec608478986761b4a384c05b181a183464246d983423034603862d8bc2) (ReplayFast.packedGroup 6 0x6c434e8bef256606ec0ac8ada837701b434f82c7076606c45f792b3236a2fc435286a30d3a0a140c58bbb02be253a0acd2a90c59055603780c904f2010c041406d82aa01b400a815917522e7403a81a7235205b40ad9187002a2e5c5c1924316f62dfc159805d034201040dd80830dda209437c80ad090215e45d841bb802a09c413a925d1725056600a8b9d002a2ea40aa8159253a04dc0368075002a2e5c9148b83171601740d0844b16fe037c22981af176212040dd4453802a2e0c02e80750d3a46a40ad81b70e5a1cbc40a88030e1a1bf408d80ad09b212042b88bb0889700545c98b970d4a1a8491c80e516f60a9c4e38275035e268435c8bb082b300545ce8015175201b432d864f06a605544978135115a110403a8c95083e01e400a869d0d3e2e445cb922917062e2c19d81a1015a1bdc37d8823102a1ca4386811916fe039491e411981be04620aac159058a2a0c00a8b9d00da04d40aa88ad02b24a74225415586620564162929d00c601b400a8ba917162e0c5c98075032e017415c92a9176a120c2f080db076e2ec435d815505da09c431186131002201c40a87830e1a1d2488543b780f206bc66e415980da01e434e869f076e069c0ac802f08a61a7c8f1445380da196c3278353026a22b4225c015175211265c985e125522ed21dbc41b00da196c3278353076d110e0728034883f017402f8bf4876f04d44568079002a1a7434f8b9117522e2c5c1805f057a01d40cb833b25522ed424185e11726497494d8285058609bc1388b8d16f600bc06380430206271c21f81af149e1aec5d8406d823a00545ce801517520edc036441d83b6083a1dbd29d1a0a1072135c2c505d9022624084831a0d01b608e841b00da15e4044425994d22bf41ce8a34811300545d4801504b22ec2036c08900da32540ce80710cb6193c34f8443016e02fc1358c79195a3404621805f019e0d4c60392670676287c51c836b0c1617fc64986090eb109ae22180bf016e01b4044869f076e09ac20f828b089230c491b8c36889309c432d864f06a624bc64a819d00e2112406792670882112c2298bf500ba18943ac4453a4ce017c3ac85ff046e28e419d8bf28897321411b8c608893196c327835318ce32e495f844a876f196c3278353192a1a7c2248453186230cc6248bf106760eda229c92f033a01c40679267088218b402e80ad0dfa200c3bf84550bc2114c6314455833a321464d833b235d112634f848f253e299a221c015175201b404480150432110c2248b8a88a70cec225c6b71471112664a819d00e2033c2248c85247606f439788030dfa02b402e8bf48893033c0ce807100be112424181ba8893017c067819d0d3a15c426c81bd0e5a20543868c0d01c626e2221c089002a1a745da912117621aec570441f80f61a94350869f0f3a09aa20ec0150d3e2ed45c985e106d6299a044c06d011201ec167869f04de077410c801524822e42044c089017e1b3a12cc5290ac5022600a8089175104f628d8580811304f410a8579002a02245d84219802a2e5a09ec06d192a0674038869d0d3e04f46318c6718620dac067887914ce298422081bb815a29cc37b413d80da325434e805f043215c426c81bb06d6096400a869d0d3e48a45338a61088204f45c1425980da017c10c8c950d3a15c412c81bb06d615d465885630d3e299c21f8a5b08ea122c652861914b2109493441bb992a1a7c6448c33019e158c0dd8a670882317a0ddc19d00e2196c327813903761cbc40186fd015a11041a9926284b3136402f819d00e21a9435186a10d3e0a9c0c5841d06d6074c221841f08922efc13a80c91312096422091b288930dac20f869f019e4a845338275088204f45dd444386d6136434e869f186e2f1c063815f128224fc220813d17f110760ce80710d3a32245e28c3302be03240dd8955129e1cbc220926484431bf4056421980be01b464a819d00e21a7c10c841d06d6110c2b18529188e033c5338441015a1bf4401877f044246ba221c65b0c9e32d4294844a883b01fc32d864f14ea112a10cc6a50d461a8434f82a7031608641b5841d083e14a496f8bd0883f1a7434f8a60883b1a7434f8c37178e32d40af8529127d086634e8bc51866325c0af8529129d01b6036811d802a2e1a036c015173a00545d492a9245601b435286a30cb6193c1a9811d0356086494d8285031601c400a869d17222e0c5da8b8b171a2dec02f833b0906010c0af80c71272482421f89368433196c32783532552086208ec65b0c9e0d4c95480150d3a2e445c18bb522422ec419d811c883700545ce43e5802a2ed21dbc36b1285086600a8219172501b634f806d00f63392081d207010d01b603688f50c02306a036c0152552040c10a8b9d0cb6193c1a9806d0d3a1a7c1b583b718f2301c680805f03a6038c19d8a2314421aec3038cfd044615c439b84d90fb21c4409043b78cb6193c1a9821986d60862110c52925660cec6404219802a1a7c5c88b8313162ed210ac0151725047635d8a4e82072f743ab40898a52005434e869f24922e72036c06d05720adc636406d8886322a00ac08900da0054081811d23820022081c01500fa01b434e869f042a086200ac08900da1a7c8d58015020604740448221059a0b54247825325e6178497442218d3e01b41d980888433114c08ec9c50113))))) (q (q (q (ReplayFast.packedGroup 6 0x262e0678e5904ea057c0c98ecf008226260418bd90de126162d4820c92d7035404a495da0ca250e2d4847512830f0c1fc464381c6473439f880504ba096c34084db06da076419e86dd0c8524fe06a8475013124e61e183fa926f313c12d492f80860744476c0832526096a407c8ed1cb209d40648da300720924827812302523cbc767906d0336038c0b08083101e1bbc38391e1121f03d4282811a91f30cc447c490182fa05fc35948f990f23cba479c3c9078e198a23dc04f053e11ec04c46fb853e1bea476c0d118f231dc6d1824504923fbc8278123025223b40be817f0d6641b4767804f053e026423d85ef20be135c94084bb136523b602780d1030f02540c38096915b1d9c3ad435182c20d42449c1230df1224611f8d6690571a642ee48278c5a124a1a8c0e10c090d261a4865506a12096091904e8d9f064c367410380de040a36ac0730da9208e1e5913483fb04240fe46058572181240dc07324dd159e2448566902b01849234813890247e2408c0e12545203e03792848233065408c480980ca3372402c19518a9200e03788908ff7005489046cb80a61b2a035c05b00d504fe038813e810f01bc043408b80de022a12dc07304b505060388140828b01c40a2441380c2104a208c0610821020e0378082888f01d4223440f80c2103a20bc061082d105603084148447017c111412180ba048208dc05d0235047e02e811e888b01d4222408580de021212fc07304bd0976039825c8fdf206c40747e390361fba3ddc81b0f751f7640d87e28f47209c3d1474d904e1d32366c8150d991f0e40a87c28e0f2054383479990464b02362c8230d891e1641187988eef1e143bb47658f0a1d923aac7850ea91cf63c2873c8e4f1e1439347d18fba1f423dec7dd0f791ed63ee87b48f531f743d447978fba1e5a392c7dd0e491fd640487fa8fe320243f847a790121e9a3cac8090f291f9640487e48da320ac36847eb90561fd23edc82b0fd51e0e3c187da8f8f1e0c3e347d98fb220123ebc8030fad1f1640187c48e5f200c39746c9904a1b22321c8130c85202e40886428da3202c32140178da2005a366c6cd002d1b2636480168d8b1b1400b488986d6067415c83a090f3038c02e919e8def064c37b480780c649f2400c68522ed1e761c691628f3701ec8a3478d80f6452204ec0770139026603b8098865719ac195432d8cd60cb2116c0630459113e03e844e846b018c11a423180c608c2117c063045d08ce031823284df01ec137426780f6099a134c07b04d109b603d826c870b1a7c1c244d18cd2134229fc69d0a7d150634e85408a871a742a1453d8d3a14f204bc077012d025603b8094813701dc04d45ab8cce16aa26bc66909ad134e33484d2899f19a426744d58cd21352194c66b06510cbe335832e864f19ac193469b8cca1a6a1c5c69f07150e1e34f838687071a7c1c1478180f244220a9c07902a5054603c815082af01e40ab442180ca10820acc43702b11dfe00a91f48efb19ac899477b879644ba3a8c06322091d2600a8bb08e8f00545d64741802a2ea239bc01517491cce00a8ba08e3700545cd4719802a2e4238bc01517191c5600a8b8a8e1f00545c1470d802a2dfa384c01516f51bf623c86b28df70a7435946f99a72058468f46f780e203840ae813e8ddb09f43b086d990121d42367c15d0c1918b623c9124830f17dc14e9110830b061c35881848c0b01cc0ce836b0c0a04fa306c1b7074701cc397872b100620943a287170745182e3a188150e1a18260ce805f067649da056c0ad0c19158e2d483f8881b048c77440ad815a103482190391b463e0c797807306d603340ce80e30ac60a143048145027e182c7de815d1d9e495402680730566097c12e81cd03a209c43658fee8c17056c293805b00e60acc068862d0e862054386860b20de046c26c86c68c17033402d82b30c1518b6039807704be09740e88271241e3fba305c7430e822054412870d0df218b408d460981c60674066836b00e60acc38c87170e36205441288030e0e1cac3a2825f04ba073400281d104e23fbc02786091f7a06dc0ae86cb1d9d1826027807701a2474c04a8ecf02b603cc186820a8ac7067402d82b324ee1c3440a877d235d10362b18609057a01c40ce86cf0d6e41f2056c60d015a0a142b190432072368c7c18e59056601cc1b580cd007209d412e87470fb21bcc041815f02c23ef40918ece815b182c3068071033a02b482190391b463cbc72c82b306d6016c13a825d17ca1d0a056c19d00e2017c15e86d91b7a41f479f8e6f06d6074c07180c50072097c3a18741102a2094366870d0e661be400b8121044602b41dc840d09b216b4857842380ca108a36cc2bd033a01c435b86cf86d6074c12f8741104a1dec8d746c7835615c235bc23f1b5d18b62ad80ac8c1b4164851823f1bad182e7c186099ace08fc7c5460584be18065eb871a8ac70cec79f823f1aa5123e06c849288ab1f643c04453847a09046de444ba13a08fc6e54285850a3cbc19a904e850b0cec1998f4882b301b4928815883770ec4036415982b201b434f82c7076606c400a869d22422b6a0acc15900da1a7c16383b3036246d4910807503764a6c142919304e200545c38b8b22422e345bd80e30086057c063808302821bac224c8230e2906ee00a844882b301b434f82c70766) (ReplayFast.packedGroup 6 0xb1c15b81d303060a163008369101e26ca0c1c9b91af62e9c3a0828502ba0a6c14c8d39009a060c35949b99316056c0d48077174e1d0416380c1003213a414c809493674b2412d498b83520b1c15b81d30336038c3008369075a0cc44c588788d8f1b1c4c5c70b05ca482c138825a87470e8c6b3495d8b5a44c47cf48f985920b92306c19d03363d421d1c1cd056e074c6eb836b04be1d0c8f086091aa50a160ad80951af601340ae8d38839b02b481c81cd058e0a1406d895c850b02b406d80ad1f06368c3068e59039a0e8c7de8193050a0b1c062803900b601c4955907105ca09c404186eb0f32122483781b113663cba448c457104b036c36ac63509250e8e05690390c1a39641d181cc889318cc35943a381ae0b1c4ae8f831b460a1406281a901ae0b1c01c82e504e2020c37786eb23c21cfc12e836911f20eb2142c2c702be2a0c7de41cd9b46183472c80c520723e0c82c82b906d6067436a83a3039a06e47de41cd815a035c7c190390c1a39646d1803920b21b5415c80c511223fbc22486eb010a1b84035808304e20734767828505c90736224870301c20d4407980f5039a0c341ee820b00ae417a36acf832072368c3068e59018a31e463b80ad02be05847de8ecf01ae20947f7828505ca0a5e14b829322490a1682c819d06d60ae402d82c920e2262c0918285074e1aec36a498ba0b2067415c8071259e262c1104825848e20924c5c2c920e2122436ac57920dd183605680d3100a3e0c81c898b1f7a416415c86d51b46032c1b581930c191b5605680d30daa201616392888dab02b4069815b1f06262c7de815d1d9e013404a82711b46032c0c992871fde00f481c81d100b601c482c82b906d6206c3a1920b24664784952806b0daa038c79746d5a0721b541dc840320ca44bc26c88051e5d262e0568c7918ee126e069849a88930dac15c84490e7e262c008825e93170dac0ce813e893718d4177857d0532126a4aec2bb255641c20c3c2c7030d250e1dd840e925f17bc359418783623372056c187208602b4229909c921f06e404288eda4361caa413c8f307f51b1e19b88788d8b149c363440b8e0e1bba0c3c187015a08fc11e8dca83bf43fc24490fc815b077c05690431f1641f473782b703a6209c7e5819302be031c44890051b7a00e4150827108163b74191820d0b52049c85490b7085623b4035440b856e074c0af8039018e064c038805f01c2466c8e686c50f32102c79f48ed818e2f64373440b8772102c402489184ee24ba413d07d1f1639bc6de882702463b72413c2b703a60584150827101c200e40628cab195a08ec80281291e7e42dc0cd862d0c021bbc1b4808501b2115c249862f038e449418f83988c5b48cc38391e1121e01aa150c039018a23b2056c1df015a061c1508891047e36bc6a982b103a618b235bc55309a118b607181931a3e09d40af825b0c020da440742a1830e22440c382a10d6d061e7c181872071077e3a081df20863e2c83e8dbd00be074c15b862d1f9608ec8028943104e3cfa4a1c04f007e00ec8548edd08ea16a419183f900660842413c0e30196064c038882700d61b848e687990d8a046c1dc840b89b2102c89790ae904f01c40c980e3200a032c41390b7024e3b740ae919b239a1e64362811b077213648978403215d209e2158429215242bc027894286330c64108462d9956034411d862d2009204608d91850445126e1df80d1104d0efe31786b283bf077c35b903883bf1d0405682af0936017c0e980d5046e08fc6c78ba71ace013c15083bf030620440ef825a9023013c0c180d504e2025404c81810df9077e6b38d53009e2e9c3a086fb012a1b2c0c081df101d060e06a818308ee025a1dfcd671a720d546a982af02ba064c070860106da0da40678d8f009e0354039880f04b609c404c81b708ea1cb46ef870723c2012408d88790d9a1a041df480f8e860ebc8f0833110f11ef619883668df300cc1fc46cf8cca1aca321c11b239a1c0a24dc1871f05112e2728120877f0efc24d42a1830e08fc3218d7b047e08f40e982a10246112a150c2af0d9e096c62786f30542032468f46cf84ea347a321c23f1af6034411f82370e822e9c6c7862d809e05f40e384e88c0304fc300825e8ab7154c359449b81e603d4930849b0da21d6a274c62d012d0a9623c80988543347c37c8d390082020a12ac2a50d5e0a820bec04f01a20a740be8094830f02b44078fbd1b46092482780cf055e0e6c0c38e59131609d40af803901063cbc37586430ab5061e6d18249209e09147f780cf18f231dc157804f030e09c412a8ecf064608342d3896b0302060c359425580b6064c039815d01c200ec36781b704aa1cb439486c524661c1c1dc806b01ea0f6c25b905f03b316a41fd4187a09e3fbc1cd818703b23b3c79784e90ab7049c83644e98326190c8cd41d99fde061c827805b032601cc070895d20da1a64797881113724734224873f0f3221e440286f70282096c34084070ab612741b681d909d21ef440549b98326466a408c03b00d62044370830d239a23e41b3495d809e064c8cd873f04b607344dc842b0852257482f49b98076038403588110dc60c34493821101ea16a425d905e830f056c0c34643a39a190c43c4187809e31e463b80d5030d26ce07181930dde1bac8f0844923b204fc19883690759)) (q (ReplayFast.packedGroup 6 0x1a6a656c3e31017202c655c7b5097932a62f686b298ef31dc3b14ca58b3232863f28760993f0bcc1884c9b8a9a325e2898b86992b18543ec927099273aa40af8dfa992309dc1398e68991f391413a8ffe991b161c2cc4c8180fa01e42a38c80991710fc2f44c89897e0c44642c7650f6d3206252854298f307d45eb4c778f6a12fa63ac1c7031522fe35f88be98e31a1434d4c6d82c238fa633c6850a3a1a6a631c2cb03c608ba630c2c518a9317e028809883d307a40f5866298b701cc157927098ab076c1174c4b97520e5c04b4c4981c62ff2623c07509021e62621c0c9019e343a620c1ad187b0dfc0a84c3981ae30de0d480c088d7153c23586b2986718d41734b218d861afc5904c31985230b657f86c115f530a636186bf15f9309e25684f5079e198a60ec4ab16c923362c3859c9187302c06080792275230646188c107c22332461c3e307ba230a402c805081d306e03284f8982f14a42224c0f84ea303a608c2751125303e04192930c8d111e2f08446981b066c071813e8c2717843094c0b80f60b340604705885612ec382806a980f037c0718df698070b1c1da47058e0a03d25ffc6fb04152ff602e91ac97f3037c0b0819b027e4ad408d4bf780ae00d25fac1d104ee191a5f9c59117e31a2c3314bef816a18725f6c5ab0be617d404e4beb89de10825f2c19523ca047a3c6c2f9072a0ca21b0c37f0f190bbe34383610d350b9e17780b505cd2f7e12b85ff210d2f762ab8093031d2f6e1b2832897b3414419a8f3097af16142cc4bd58fb61f7a5e9c5250aa216025e8c365179b04141944bc98a9a1aca5e3c54d099d2f0e255853e978303940a84bbf859a0ed25dec4a5099d2eee28f8b9a976b0f2c8984bb18be217625d6c7dd0ff10ffe34e86b287eb0fd401083fe9753035404c446d80a211b41e283f6974b1d941874ba18cbe16aa5cec7a708b92e6e2a384a509a12e5e17d913a8a6715742994b93894a13525c8c20506592e3634685009717128c2694b87894613425c1c2f906552dfe3f5874a96f70fb42d54b6f8d1a0d325b6c5ff0bcd2da62a58b6496cf1a3428b84fa96cb052c29f4b518b1e163401a4b13894a14f2171c2e105c52c3e1c786b2951b07240e180c09513041c2684a8381e205a2540c75504f929fe3b6871e94fb1e9c3e74a7585ea0dca539c1dd04d129c603a806f08b929be03a807314ab161c2f44a4f893214c2526c07509061e62510c01d041527562a4854293a70f0c89749d180a2025a4e2c32300a608424e0c9c5033627024e2c9c51dfe068c7cd49c5834206740d28f049383067c0ce8f54937306ac4d9c0d90181262e0b1808287430acc1d0495d8cd6199c108492f856649c422a83a09127032422c8045020522462a8818e901f00fc2138411100b050c03546d58d8e42c421590a68d8f109c21490aa8c1317dc23e46058a721e0224dc1a1067647621a8c4ab0a8a15a429e42a181ca069c0b68150850b083410782fd065107360a8918301d614f20c1c5550d6505fe14c86b282fb0f3c1e68662815b0e5419340a3815a07340bf80c3014636bc06580c51f8639946498c91047605f47fc40a382fe07340568183018a028c1a88e2c814705fc0c180c50196028c0e680ad054238f41428123048239d2142c285080639e2142c1d306d6097c3a191e10c120a12150c17f0306032c0e680ad0542005411d86c723a60a5462d849a854302b415086048d8f1b547d84605830607340bf80a3015a08ec36380e10c0a1b5480c460583a60dac12f874323c21824302815b250e3c82363c6d51d850a9614d82a482ff02b4201817e8c031264295417f8d8e05fc0e686010482420a3a2c15b061a03ca300c17f1f0e42140e686c7015a08ec7fc86d51cca1d14402860100721c2c90d8891010920160af81231f851d167fc86d51cca3e1c76b80e102c2180401c870b226e486c49386e70106021407980f500d609c418683dd041a16a484446d581a64af2363c17f1b5d183617c83268c03182479b417f815a100c0bf440d81b64a22201c0db10090ee616382e485430b1c069928882ff05fc7cb82a103423c02150c18302fe02b40e683511f2e0ee406d8e2d00720adc0e9840304823e4411d8f7905420c8c15b81d31e020cec206825b04e208342d48f9d024e10ac7d1440d856e074c039805f0e86482c8f09245254a047c11184d9080e16b42108f9e85433db471682b703a63a8c0b182a087733e5c1208f911c5a00e415b81d301ae048c1dc840380d61b8439f860104b50ee671680391d463c0415b81d300e6017c19d80df23b21c2c38891370d92463c11083b908062574111435181a608ec95e8f7882ff02b406d860d03060734120823b056e074c056817f06a2430473c8039081a3f540af81b90e56486c04284570da91036206816105430a84300c27125750d4605681cd030608ec0bf82b703a60dac12f87430e8a4784397860906a2387478883a382be06e21a8c1cd056e074c1b5825f0e86478430480ad030608ec0bf82850482048c7a442859c3a0d4474b417f82fe4af480c417f856e074c1b5825f0e86478430492bd1e4105f60be9287052a013c0bf82ef125e02620c1c1cd015a0e8c6b380db1aa60b1c15b81d303061b1c6e5418381c6066c16382b703a6060c68f86011af6057c14246019126262a0c1c0e30336) (q (ReplayFast.packedGroup 6 0x1b2c6ee8d4f1aee37942708195090e2ff48d58013082d1b2e03f8c4300ca009421280451aa235e40ca8e97131209c413c86cb1b193a5e05d8065004600640ad815f022e35943028bc6915f02c424985790ae617fc05d806500c601640138de9175635546d28d7d032a36cc690806f018e22bc6f083bb0c6a18a46df90591be60ac424391ff254a47f4902841709b215c422785271bde116422248af8162124c0318da5004a467c31a88af1b2136ce058801918962ea4425c5f10d650dd638681251b9e0dd442549d5816200648bd487b80ca2eac5d18425173d212e425887b1b22018c6d280bd081a22be11b8dbe90f7212c24580bd00ca21ec6c688af081a36ea457c06300ca08dc6d048a9846e36ea43dc4251b16018c6cf80bd01620bb411b8db8909717fc05d8023003200941918fc30d9625748918397022e2f1c25184a50ae117fe05d80650cb2193c34e84fd0ae1175e05e802504e2099c43d8d1104e634521bac0250e1a467c7e8847308ea118c24581251b9e15e405e80650046006420690c922460c842ff8391071e045c1f683751096175c44e88a904f236346a284e11b210dd6032806300b236ec6cc8dbf1ae235246de8d17032a138403a847f018e458c6db837706ea357c6d482b7189117fe3868fd108e604946e784632192448c190848b0bfd22a60328d211a3a1384685487b84ea09e46c145ff81763a5c2ff84c707da27542b885d7a032420c2eb45ff817a008c00c8025022e0e5c133861d109622bc43d88bb1152095c2ff8db2a19302f405d869f076601b27e8c027003219a433383fa9b9f01946f88dcf1bd610946f18f9d9dee3e56013801908e213341fb4ef782461602092c70d024a15d477b4f4d808a09d40814ef7824e373a77ac0bd01620bb273bd2b90429237e54288cb82b21d02460c8c111960f7c46f41258e1a39dc0924ed3816218bc23384929cef109c03285751da5049638685751cee049c0928fd09cef019473b8ed3824e434273bc57b0a4239da75ad0e1080642b273bce77024e4322753c4930be6177a73bc0cb002a018c02c802700320fec1fb86670be6115c23184750d66049c8b58f9520a63d3486b8e7701c6066c8da4e998cce17cc7ce470d80ca1c348d98ef49a7b08fc76d470d9a7a109c21491b323321c3403180591df23b4c74c8eef0afe15ec75a91bd08e6118c77b8ea7226614f426281d904763b128dec027003246de29083f69def038c0ca80cb08ae118c23a8ef71c1e46d623f821b82be086a8d9c5751a7f15e409641d780c634b405e80b1057e0ac469f92ab1a5d07560eb81d50da146be34986d1102d34f669e91af0af234a28d7cd3d036a46b62ba812ca3571e3c8fe913723fe002c08d473b8ec21cec12651a98cba194427e51a78f2e207a8d2c5df0bba162c2d5519f8b52271280cc6892031466e2a98b86a333009c00c86690cce0fec5f3518d847e3b6276fc23f1dbd461e0ca8df4a2fb06547b241d9804e00640ec517b830202528bbc06500c6413431a8f6ca2d702ec011801902ea3a5c1c68116843701bc01c80850dde1bac8f0879904364762205c16308153dae8b58f6b02c238ea8b5c16302ba38aa8b1c33b057a2f928abc027003217bc2f683f8a2930f04222514783363122899c0bb0046054c78089aaa24f126425e87ad22a614b40ae81b6a24302f405d83b4a22b442c6948d0902be349a885d10b1a1e05846ac510b82c60574686510983f6167a205c085081603d2882c2bf056237443158db49f7b0e447de50d38b0a165a865c49722d5430601380190b4a0fea854c5f50d65428e34383630d3542262708f14901f0eec407508780ca018c6d090859fda091482050838d0a4062838c237047636fa837cba517ad41660328df30b5e37a281cc2f303f216145eb867f2329406603284a309f93ffe20690b89fab1a1c34d4fcb9aae0cec6ed4fc3803200942f985f704252f761cb8bdc9f7b152c0a581889f630e343594f9d872a44527cdc28105c93e5e2a586b29f2332149364f8b847e08ec7fe4f838bea08145d083269ef301946e4823b20213db60328dc91ea308fc84d4f49803200941088393041d3cfe01384650a6e11321d0c19707413cde346817c9e5f0c04790c38f07093c461dd8425081d303e2e28c548e3b0f142264539856a03248ff413f8a7226aa002d1750459000e1b58275000a04fc0018011181d001638e91d5189e1bc440d800501053c1604a80991e030e4488a4ee98a520512607c2af181d3b760cd80e302413b5e05880af078a015401a4ecf8a7644fa761c2b704453a8e0d081209d2f05d45e04e69872e062c44880e5135538f63fa87ce9c3b1fac3ad48218eca208434947c980c608bc01580c082cf1f240b3416b810205aa6ebc4a31a731a343314d07894e0fe2682c3e11913161c2cb46398c7218ec644478d86be1e32680c3df0b2d33f625285790afe14fc1508b9a99f706a46054cf38d5e1ab40c58189009a0262677c45b19d71ea43f3410185fe04041964ce98fd6178a672c3970bee024c153416b82d6455c2604ce18a422e6a66cc051013933568658dd1084e434a669cd9b2096109c8264ccfa06e413c2f09054999b161c2cc8ba5974a1fa2665c07700f617d410282a89993148c34d4cc587ae134a65dc5e1208d32e60fa859e996b00ac1164cb18a4a) (ReplayFast.packedGroup 6 0x132447281d710a61aca3fdc5590176019401380230cb2193c34e870f150a271c28084e50ff623aa429c12716f92146314861e8baf1c3c5c0857b0d3234f20ebc1d7024e34920ebc4e5090a06642eb8851063e016434c81271a12075c03780c704420d9c89b8331023d214618f8019004a0a7410545d789ca15643578485033202c400c86990bae312c24591a48baf02f42eb840d024e34ba2ebc0cf0562175c42881271a69214635780bb004621441cb838f07263b7c0a88d091a4e01bc624485190a6247428985ab10a20f8442b45d78bae0e341c88edf1a5609e468448e589921c340318d9b024e34b2264c70d00ca018c26488e5209a049c7664d3d9d1e1aca472c4c9002a1c3403288e50af634f47708cbf0d663a9c76f83251ef13b7e01180190a42045a753c019004a0e5c1ca820b1ef134f605e8065024e103469e48e58e1a239474ac6991d1d2396472803f09921c3409280bd0162019402c80251e8e18bc769857f0346124c8668fcf08ae17dc23c8481019609a47399081056e040c13a82e921353a3e058862f1d4d246613c808691cb132410d870d00ca43140938eea89931324213812504361c3448c84e511c934ee2b087830e2524667a281271d251326386821b084e13240938427043602c4031904b092608fc31a9098899302c40318ecb092618d48c6421b8e1a009c00c91b709921c34093821a91df06640d18d428437049410d870d09923a3c27286991d2a122c2ff891911de34ec64d81d91a553a563868e9509913b4611f8e009d2b1a641ba848b0bbe16a474a80631d6f08fc1228eb69d2b018c7638e9184763aea747c0bd1d1e10347484e8f9a4a018c11f8e8e82ff02f4058817f05c934ee31180631a5a08dc77a8d2e923b019432e86510a01086e264870d024a049c2bd80650e6e3f446e786b30afe009c00c8eb1043646da40fc0bb004626ac1c881528437019469b8e950196068c0318ecd0ab202ec02c845708c611d42458ef11c1201d4240803904363a8440f81cd02b6243a40fc0651a6e032c74a80631d9a02f4058805906d20e3c1bb82eb1dce3b6c19d892e8437032c10d44c99fa21c340928065004e00642648dcf103e0fdc22b846308ea24747708f47219a39cc0d184811a753ab63db8765062d34ee0328dc9018a018c8268f470e3601642bf8fcf0d6645ac10d8f8e923b009c00c881f07ee118c6e784c90e363f4438681250ab224746988d4b1b961394359916b0a3635842a0852911d5247640f870d024a018c0ec891d09ca3ca411d8f1a923b009c00c83f711cb122c28d852510f717fc477481f8e1a132c40f857f1d59207e0da812a8bff1afc361891c89931c340138019099217fa386c02700321c3440f887b11ca239e238854d07ed239603288d591aa372421590c491ab10a42128dc690f7207c38680651dc637348678f95084e431a40fc70d024a156460d85450a9a227440f88db0aba239a40fc1250ab2306c386854f0a9a1544013801907ee2394011887b022e0d9444e832300c6125c25f87b5103e34ec46a83dd1bc2418411d90209a7719cc34946db8db612f2472c023003234ec08b836511ca236428588ee9a77019469d8d3708563baa69dc429084a34d243dc0651a763bcc2138eec8437038c10d470d824a40641ba870d1eda10a4768887b1dbd3b462ac80631dee3b4280cc1251eda1564032806320323bdc7665019824a0dd47b6855900ca406477b8edaa03308fc3864fc3847e419a7b6c70d06ea018c7b69051047e427a7b6c06500c610a47b6904c8e1b04942ac8c1b00ca1c346e48dcd09ba2272386c12510f61c327cec7370d6521ee2ac8ef68e1b04942ac8c1b00ca34dc69286c789ca2272092c12506eb02f42064125824a0dd443d8429084e018c3869061047e1b1a386c70d024a0dd443d842900c600947ce909f208a467c11d90069f3b1c34092837510f610a403180251f3a41448cf82451fe13e7611f83749d2f07ec6f2c317121332842cf487b86ea0494032887b00c6419c05e8909047e3792484c12500ca21ec386837500c6419c8678025233e08ec814487b8e1a04941ba887b0af224240984dcf816211cc8ab849292130dd4215870d024a00944848e971b9e467c4864e978c6a019403180250daa41048cf88ae92130dd42158125017a01944848dcf1bcb103436a4dcf80ca018c68dc23f20b924263868375004a467c486890891cb142428288e4921b0b6411f9086921301940318ef5208222be11d900290f7019487c90d108563e7487745ff8a9e0fda1bac70d024a373c2bc81310e1a04946e783750bfd1ef66b286cb871e05422ffc8af0162124c2b985ff00ca1b2c3de887b1b6634742128d1a8f7b02c42498063004a3f446d98d130c6a467c68b82371a211b2e45780b1092615e42b985ff00ca018c02c8027003201bc3658b8f1b42351c6b684250c6a18a41df84e1018e367c6cc8da706420fe415a84870baa1ef45f246cb915e02c42498065004a1b2c484919f0c6a22a46c649098162124c00c802707f200948cf86350c52173c2ea8de512121afc4864de58b5e370c11b8d948d9715e42b985ff00ca21ec31a8629077e3a5c19086cb1bba16bc6f246cb80ca10943658dba9d2f21ec2bc85730bfe019431a8629077e0c8474b8db9084a36ea74bc07f00de019402c82b11886)))) (q (q (ReplayFast.packedGroup 6 0x20f42b0852702a635a40b085291a4237bc234809686a7194c3308352843f010403780df032a05bc06386ef0dd647843668799043e476214dcdcf0162006423a8c4b0dee1aca0eac3db0afe075409240f58346139408d4047808e15fc07a4047824a011c0eac0ef025d011e14d80f5008e0dd46e78fd100ca1cdc0ea85a91e92449207bc019004a07642d48211096e0c3407b42e984f2020a14dc0f5008e0dd4032806302521b547e1806500c610ac68d40f5808e049403280f509d63f241ec82e90536158c0588019012e019461f87370aa205fa2b1c2e90536019461f873708ee05fa174c065187e1cdc05e80b10032025404c855702fe18c417443d980ca00ec71d80c507b2158c377808304e2190a2b1c0651e1e037c0318fbb23c2126c2018fd287b3019471d8f0f01be018c7dd803b017a02ec058802302b63dac0a8836904763ebc172827105023f0403180651f76074c15b80c500de016401380190c8e1d0c62786cd0de608ec4018faf08ae0f642b18fd889d7011c07a806500c608fc7dd44bb8db61a4a23dc0bd01760ddc1d643db824a03bc095421b817602c4011801902ee1b2c04a40f581ea065403281991eba049407791ac83ab2434032870281eb011c09280ef0162006423d872d03aa03d43578c4b091611d4096821b012a149414e91a4843702f40588065003200945ee839505d2082c38640f581ea032c01d80650e6e018c10d8f2d18e6037c31682eb20cd086e032873701de08ec10d812d05d715ec3fd421b80ca0064012895d18b10756023812500761cac90d80ef00ca018c02c82eb1122086c418812d0a06148428d8525107620f442184970ce61a4c40e88170f2a1ee421684eb07ba0f6c06f816f0d92075472b42eb808e0494065803b0e56486c03280b105d612ec4c5808504e2115c24991770c861bd4386c90d0e0722bc84346f58032009418f820a8c8702f405882e48977019405e80631cae08fc2068e6c85d702f405d80b100ca018c011815b02c63dac72b8151047e0e3c175447b808e0e9e06581bc85d70b94736421b8176056c0118065024a011c07a8f6b02a615140b18e730436373c73e842b1d2a3a1210dc06517963e7207ac15d02b6019439b80bb0162008c00c80970a9e11d407a821b02a60bac66b87fa85d702c400c809708d2153c032873708560bac3258ced0aea14f2175c0b10032025c2a787fa8437019439b8c1f0ff503d6058815b003202540ae80bb00ca018c011829d071e05447bb823b1f01011e0328737024a02f40588019174637246a880df0436011c6f480f51af2065408d91e10e5a15ec1d380c7019e34746dd87fb0532312c24582ea874f15ec0328d51032a2e8c39b81b90dea058c3fd8d1c82df058c0b7425f816200641458094831b01cc0e986c882df031c04240f580ca011c0948de881171a341a9404780ca009c00c8047096e12ec6ee83f701ea03cc2a7808a81e7140c8b8408ba18201945d187370d6601946a880df00c6368405e80bb00461ef408d870b0e22482c22a918f011635940a8870d06d20dec6ea8dad057a0cec1d381d304be088c30385ad0c4237b2045c0651aa2037c08d870b124e486c013801907ee115c04584751a39022e06f804117f2058404580f306d209c4186839881eb011c25b80270032019425d8ddd07ee115c8608d5101be03bc05e815b0aae03d468e804108f605bc6b2818d03360e5c08d870b24360214064885688f7019468e80ef1af2063c06386f482df01945d1873702e21aca07ac027003211d41fb404780ca140c07780bb0046214c3218d1d008e35940a9816f0259011e03280ef10a6190c68e850317461cdc0588019008e025c04a85f701ea11dc23d88eb02722c3c442447b8bee466c46d8139161e220207ac83d233620ea023c0651aa2037c0cd811b0e16249c3218d1d0a0603bc0ad80f50092011c6ee8d8d025a02c423d806517461cdc480464380ca354406f87031aca066c32188508e0701040328d5101be018c6d080bd0176008c0a989ab02b603d43818707239a1bbc24d811b1baa02840ca837f010635e46d6827104ea215e8a88dba90a7140c0328b9b11b215a427c48518082058407a470d8176008c38647bd80ca354405d80230342066c6ea8d650e1b05c41bb81508def009c00c88e68deb01946a8819501be018c6d080bd0176016437a81b90e5a1cac8f091bb0232126c1988dd5075a0da41bb86f71ac91bd603281631a3a02ec0588065004600640ad815d0f7a02522ffc163121d132600c8025063e2ffa10dc125099203bc10d812d00ca372434c85ff1169086e09280651aa213246bc80631b42122c31a8dbb04360cc419d91211ba913260328d510af215fc6f584df1bd1086e0328d510162016400c8195019e04648f0872d0372056c0b180971a39075e32e84d4824b1324386812503ae15fc0938d2883af0494264870d0afe35ca092c8e50992086c386812500ca06640eb871b173234c46e48dc7090a0eec2bd88510dea34643fd89d503020e4c76f46f58dea02c402c802300de031c0228701220a0af415b84931b8a36ac22b808502b6057c6208d6090a301946e48d4b09ca121405e8791082e16b42d788511ba1075e264870d00ca075c0938d368ff71acc05884791b66124a0ebc70d0af6075c2928e8e83af04943fd870d0436) (q (ReplayFast.packedGroup 6 0x155c0c740198092075402381250032109c02c80e1007615ec2ba857f0e1e02c435982eb1b9e3c347ac8e1b0196066431788fd0bfd03867e88c0080b315d42bf806300b203840cc8f3306ea08fc7a140e180c6038202cc57f00c60164070cf0706ea08fc7844059884e018c02c80e11e560dd411f8f3a81c31c3c031829b1c2a0dd411f8e1880b3032c01d806302c617fc4c4845704e2190c37a8059047e091478a4059884e46f479d40198aea15fc024870f03aa011c0928b811a86355c477818d03b2006420380591a150066242870f0162006414d8c4b0436353c22b84691a820eec6a980e102ba14a422291b102810166024870f1702011c0ea818d03b215fc2ba8d5711de12146a181250082031c0b180631a8e01641ba8d4905624a9490d82e90106351413886f4831b1abc2eb417f8b523d2207bc64b0c8a1402055c4990979029602085fe80930f6409281d5008e03dc02480a5043e0f5c09491bd08ae0dd4020850301be018c0558d6d1b460654063816f08fe0f0420586ef0dd61bc48f087850e5e03d48938444815701fc02c80ab1ae235ec62182b108fe0f040bf81a3039d05fe02c80ab008201fc03780df00461b4c0bf833b243606346ba80851ade056c620910a8157010403780df032a031c055816e843f432409480df00c60a6c68f8d0f1a2601d423f83751a2e0ac436384e50aea348a052c049014a0f62055c6ef243647840bf811b0156101410f41198a76054a052c4632379012607b83d903aa04940238375023204a42b1825f01be15d41b083bb00920af40ca845708d211ec05284850bfe348a23dc06300b211ec6cc821f1a2d11ee0ca80df00c6033c2ff8d130c5a348a1b0c19500c6367c6dc8de30562033c272848517f90af6013844e84bf037c058806300322e246b68d710562097c2ba8d7f034612142728bfd188611a4625425f9da6009c54281d98af61aca0e7c5751afd046602383d901ee158c1ba81d50252049406f806300b204641b0847f0782073c6cf8d771b72374c1588195019e1e220e7c0df00c6016402481d91ada35c46ba82b10342126c19d86d30e16310c49386c9031a073c6b7825f1ad5076602480df00c601640ca81d91b6e366424d833b057a1c2c36989270d92063406381cf1b52345c6c2825fa54e1d1412f41d9832a037c0318059019e11ec6ce82b303b111ee067819501be016415886d30d8e13942ba8fca86c3018c02c8d7b1b4636f40ca80cf056207660ec81bc8233011c1ec80f70ac60dd40ea8129024a037c05e806300b2009408c8d7b1b46377c6de81950776012406782b102fe46ec90d86c9031a073c6d78d8f08f60d841338d6706d20574606447b84e20a2c4c58d1e82330754864804707b203dc2b183750252049406f80bd0176016423f83c10c8e1aac358847b04361b3402486db075a0cc426486f30e16046443c8d588de7018c02c86c90de61c0c0e981d11b011c0e0318d97039e360a379c0bd004a0a3c13446db8d561abc0588019071e3c12366c0df00c601646cf8d771b72358c0ca80cf056205740ec81b888f7158c09480df00c615d4290847b1b3e36e46f182b109ca35dc363c195019e2ff223dc6af0d6211f405d80230032009446086c7103e0ddc23d853d02a20d7c32e83970d97082c2d546c781de442c0c2883b07ba20e2323c04703aa43241ec80f70ac60dd409481250c8e43242bd85210a4a34f43538667173e11f4460464788fe037c031857505d62ebc5c48b8f172a18b60d184e5019e0ac45fe4563804e01d42b18a850e81158e2b1840700ea18b423b846908f22e9c359462d880e20cc29082eb106a0f745cf4563880e01c403a806f16f21c246868d1f1e7e3b4c359440780e201bc03980bd0176008c01284071a1a34541bd8267072e0542203c07100ea02c400c821b189611a46b3417f8e1605fc95241d98e5a1ca48f0879902ff101c08d40f787b2075409480470162006400a842703b203dc14d8c3b0ac63f1c152857b02fd158e0318015053608fc7dc40f783b2011c213812507b2075409480df00c6158c7dc8e3501ee3e9c1ba82451f69158e05e840d03b20f640ea81250ac604a411f80df1c6e08ec07b8fa88ac70764023842707b20754094823f1f8d07661ec857b008e109c09283d90ac608fc0ca80cb0076037c05e8027003215d429086470c5a0fdc22b848b0bfe02f4058823b05da0764720462d832a037c31691e10e5a06e40b1840d1cd5191e0ca80cb002a02f40588019053618b48f0872d037208ec0ad8097012a122c1768ca30df64002316c0f509363ad214dcfd10535158e0ca80cb008e109c092803b002a0f6406f80630aea148428d85250ac618b407a8c7f0536418a316c0cb002a02c4031801923c21cb40dc815b012e0254245847908ea31bc37d91a48ac70f642ba8195024a037c02380630ac639548318163233a03d22b1c3d90aea0654092804700c6009c00c83f708ae122c2ff8e5d09ca21ea275c06f00ea396207bc0c50076009c00c80250b5203dc1fc820f0e0e115c13886ef10050f6609280ef07b204b21edc16302ba38ba1ecc5791836011c1ec86c7008e10a405e806320e608fc7ff43d9824a0f6402384e122e215e460d889c87b30494077812d024a011c06f80bb0162008c00c8579183637c40d1848509ca03d438981c70f06) (ReplayFast.packedGroup 6 0x238657086bf15bd236e161826e91b300c489648af817e22ba46bc7f514a9234e010821091a312b401a48cf8a9e1b3a463c51909ef1a1427b48c5898223063da87e6915f09bc019912c911b20648b687af0622190425f4885806a0c24440c4af0cc521ee24c8a4f22aa12f2437c6bf12b521b63328c3090d7009405e826e90c329d48af926090bb2b1c3608ac290b710242d845eb8b12181c2f545e98fde1fe42f448598916210a42bc7b1098121561f0914490a744bc2e64851a5062bd2427c53f0c961a74587484b87e2212610385aa908727d436089f89083069c060483d80ba2f9241dcead098520e656388358d7e2b12419c6bf15d520c60f182cb04dd207e05f81509037039408b4815859e1872409c9f7100b1afc4fc48038aa239a2001c2b300051ffe0638988814b031c05247fb9922323a29cc06f0a711f3e06581b88087010c48c47bd84823e2a3dcc19f1dd11e6e2a68cfc8f1b19a46eb4789838e2f4a3a9c2c718711d2e06d8854808301044c54533893a14ca3a2c2b91035159e0d285668deb0aec40a447b80c2204a0f2c1e508f504660d781188de70e545e6416f808205ba377c39517a11b6e06a8c4a8c8f152c60e42a581aa0a92318c0c5100510f6038869d00ea308c89e8c2100e6305494e8c13087a30ac32b864f0ddd18b634e869f02ae00c48c1912d035a01b2280c2fb0a0103ae0d780ea809316ec02446258a2a420a302c3931995175e082878c8ac706bc30244eb8be217bc2758451089e1c1c010809c89d718c43a2427b84f6158c038807500de01cc27586250c8e1bcc7448e651c5a1bd42eb885d0db61dcc366888d06fe39e435c891e8baf01bc03a85d70bea18b237ac6470de601bc03a85f10bda158c37a820d1c951bd62f685f10de91bce2b1827b09d6175c22b86ad0de61d2c42e86db0e461dcc366888d0ea621043a7870708a11d4e038806f02d203c407788e308a2113c25283c509a91d3e228844f00660f445b2826c8e971abc35686a70d420efa323c56304f613ac3a580d50c4a191c2eb84570d5a01c403a8c5f01360264026875310ba1b6c3b987cf0d9a22343a788fb0a62293c24a84d511c51d4e2eb85ed08ae0264027807500e61d4c37a8ff88ea7115c04c804f003e073c13482c30dea01d48028d8f047e3fba3a7c14b0a811d2e2b1827b01aa175c22b86f30e8b0264386c021089d1c1e35786ad0e07052c29f866122751bd60fc81f310b11bce31286478c8e175a312c5d700ea01bc03986248d9b01c40398a748c6302d41348033089d13ae13d85630bae01d4037807309d6189648886250bda240c0fd827d0ea61ea422f83df118913ae2b1827b0bae191c36685ed0de613ac106863100e601d47fc907d00e601d41228dae89d71bcc2b1827b0d9a175c32381cf09d602d413481dd0c621bd2275c5630bae09ec32381cf0de61b342f687030c62083403780751c9613ac11b8e6e8e07073c2eb84570132007c027826905861bd603a86f50def1bdc6c7823f20091bde11b823b1b791bd67f79043048a368a379c56304f6175c32384570d5e01c40378073089e1144019802107a60f2c29d86f317523892379c07100de073c1368269016a0b341678099070a38c47158e230caa1bbe2d785cd114d1b362eb864708ae1b342fc46db80de01cc36c81f304f91b3603a80730d9a246c53887a10fd617a42c486d38ba2229a277c4ef13a51b3635f891e8c8f01d403785f50be218b64828a6f0ffa1ea422f83df118d189648885f110b509ee2b1827b0d82245a2f3c6c1117911760fd827c84f7175c13d807500e611745378b6d0bcd17fe0ed822c8bcf21842fa890688bb175c13d87f90fba1b0443085f5120e161c2ff427b80ea01bc039827b0bce11743fe427b80de01cc316862504f518b603a806f0ea611763d4845c8baf01d403985d70bea17b42f988d111a6213c3168b6d11ad18b603780730ffe1d5432345d78bae01bc03988cf0bee17bc42c8905120618b4323c2dd04f518b603a80730e961fac5b689068baf01bc03985d70c5a191c2f7891110ba29bc0fd8a810ffd191e316806f00e6213c0fd88d104fa2dfc537462d8be217dc46945d78c5a175c037807303f609f43a587eb14de2312321c3010695175e2eb862d8c8617dc31688d08c87216c316ca6f0b0e1fe43ee85ff83f216622ebc07100ea01bc03981fb04fa1d3c3a5875f0fba454c3f585990b3e29bc31e863f07c214c418a86c301de244c4708bbb11ed158e2eb856310dd175e2f888490bda21ac4368a6f0ff21f742c381f50b31158e36088708a030e341c144c9858a08ca24dc1f5049a2f5c3f08738800f00bc00e82108003001c000800f100911ee1a18230888b076c118440b8cc20d3a203c0d501351016167861a87b7074c76143d980a6045a1bac3e311990d8607883e317cd0bae1ed8c6d1edd0ba62a684d0857b19f4339867916e904fe346868b084503ae075813e85370774107425f835e2f0210fc66311e6086e2c9803483ab16f489841cf83c61e6a0c6c5a900ae083c144828d03b105fe842823f115d04961c98f8281c30b942f882ec816315441cb884a8093194432486570cba45d4023c2c5045d006603180470092006405884291e620dd411f8f4081631c3c0318b811aaa351c2128d4f1b9e0dd46a486f70d6605fc11b8d4480b3))) (q (ReplayFast.packedGroup 6 0x133a58ac4a30a2a133a587c0bf0362453a472c49d11c9190e343830107220e0c0e7864295032dcc1f18b38843f1a7c01a8307043d0256026809494e317c44754a1b99422f5a503c69f140d190e1b18642804f009c2754a198d16164c3314a09a2760e141668268940f0c043c64a01a2261a4a4fdc0ef02d127562a384a5099e2e6c4e5c3c5139301541fc43d38bda0f4a4c5cab701022682221c6890cc5084e4c588cc804f122c10984a50a8e14fc2278033004e008429084428fc71fe43f185b29363015c02984d4935f199434f83010d0e198a4d6c3010715269e4cd8c8893470f84682899b99561f9a4bcc6b10aa2054c89d4967892e2d4a4aac3e310f5084e10984ea92670d5c187490d8d3e3c023d5c05707f51e860b0845e81a3034404a47078d0a198a27bc48d012913ae2458450842713dc56082130be217bc38384f7129613ac10984f7086e1e842c387ab03f6243404088c707be2a52495ce0909ca383a486c5ef154d1eae2f889908f4317b455e44eb842617c42f7870709ee17b4275843712f2280450489331416281c040858707ea27ec1ef845f1cfe1e8435a8ce88e07094452a44f7842617bc2f884370e0e13dc4aa85ef0d5a27cc48687ab0e062ac23d5c5ef0bda1ab459780810f560f7458a490d8be2266a27bc43712ce13dc495890d042617c42f787070bda2544495896709ee084c2f686ad086e020450d492b842617c42f787071292259c27b82130bde17b455681fb12560f842f78a92925703c449388cc89ef084c2f885ef0e0e259c27b892b0d7e17c42e9899e9257084c2f889a089ef17bc477843709ee24ac1f1843719de2752495c5ef0be226bc4d8895d0ff21f7468289a289ef17bc2f685f1135a273449589c901e225743fc87b10d7e272c4d383dd228a130c26089bb0a06125427b4967943227e435f89669433286410985f112e91c1e356874f0e0d286610984370bda27bc4fc89f114322572528c2f30cfe1b4251fc21d0812410250cc7f90fba31e242dc7f10b12181c42d498f85e60c3a4c5cca1062d084e245821293131a2c1a7497398ee327a386c69f0722052c38649698d1a13ea4b3c5d313ed246648c89f8918f117c675859c8e070f8c04087aa8d97117c1b0cceb1911084e3658703118e252c1b083d3118e27a410989668d73013c04e42138d961c0c1b0869f107226445538abd0a8a113c04081fb0d9e00cc01083d1013a084c29f8e4f06ee1ae47224967918e0d8436589e90e062c9c4db8b47010207ec5a38b27089e00cc01083c5013a084c723890787be2c2247ec68f1071231e365870311fa25541b083d306c21b2c38188fd1262241c4638924921b07ec1f18cef06e9231e21b8949118e25442c381fb07c60dd422787df006600841e287eb0426408c35a85e2918f2524477897312d207ec1f1844f06ea00cc01083d1078a1f9c10988c7203a408c3da8967092e137425e49078e0621ba481c359174a0dd2381c54b07221c0a47ec36107a60d8448189f301e2056c21b922511fa266c0408ae507c615143d548fd86c2263c5978b390a8a23f2481c36107a615141b08903121a262c21b898901e2056c50c8081120e286e3d583dd1535286655688fd83f623f41b0869f156a1b3c227803300420f4408b82130a7e3b141bb86b91d7924364c5843706c21b2c48180f114361ac429b913b05e20c044868081120e29441ab8311173a1d82486cb33121a07ec3b087e51432233250dc98b086e0d8448180f102b623f450d8081120e1eac1ee8b1894372ccc0fd844f006600841e2811704263afc50cc3e11605262e2a2898a93ab07e41ba498b86c2240c21b8989131e03c40ad898b132e0f8c47e83610d3e267c367844f00420f441e281170a7e3bbc1bb86b91dc9262e1b089a08f5703c422f87a50f561ec439384c11506125409a853e93131afc8bf8ab701022bac483c1fb07c6241a481c36107a6240a4aec5890c0e178a481c361086e27bc2c389e707c625d4040845f12061e9248fc08108bd1c3629f864b0d651b2e365870d10710c563b28314921b26c451f81fb05e60c52365c3610e1a0f4c12884370d962ad457b89f715d2267c2c383e314aa07ec5d6859c8e1b1a7c22783d10a8a1b3c1bd853e8d970d841e98251086e1a3c486922687a71c34227803307a60f14365490187ee16aa427c04f012d0d861c7869f0916213c1b089010d9e14dc1c3913b060e0c044ae891f07692576059844f0042025c15485d50421240641c848b244e213c48048ad867a22b464f490190262404333895d12e303c44b7c86f12b125764b78ab512ba2ba24b7c6bf156e2bac4aec3e303f20dd4493c7e70fd21d943da89170629247e05a82e1089e0a9c0108096923b0a8c153891b809e244a48cc60713e1245e32084c09227035404b490f8ce62b52483c37519d6117a1b0c361120e20e21b0c361120f1994480436186c2199c48043618916213c483844f006200841e28117121e2dc450c8b3706c225ba487c6bf16e6286c59c897106c30d84480490784a2122c21b890d156a241c574490d8d7e2adc575890787c6161c52a87f912071f742cb49018a8a23aa47ec4b3029e14fa47dc1f917ad23de1f1914291df0f2c227484f8a96052c42748eb8d3e2c3a473c6830b9923962ae852a91c71f74466444380fa133c26883c50885) (q (ReplayFast.packedGroup 6 0x190c1d583a918ba2a041c885510d3e1b3c2fc81110c860ea41d58c5d0d0e1a6c0e4857107220d8404741118cd2326c2518625022205242ec4a818ae216020a3c3910aa21a7c36785f900b2051c2398b14828f01641c885510d3e1b3c48185f90cd207ac1b0814b028e15c2506c67716b127f62a889db889e150a4dbc0b501660ed20a4c39116fe1a7c0a441eb8aa20e4434f8bbf038607aa1b0c55106c205b42c049078cc22a22481c52100b1230e1e184228f0b1244461474f9b0e3fa411f8ffc8e07016438186691a460e4417d81130d3e1484174865318d91c3621f8b2a8e0701641c881130cd2154434f86b30bf214841b0c47309ad016602c868f244e1c0c18082fb0c9a0bc402c85870e9e30a469183610e1a240c24c89b71302289c0fd8784920726545168aab03f6240a386c9ed13b2279c24c867519590d8634f85510c9a0e443598d2306c11c0e02c868f244e241c02c874f0e1a0e44245868f0d7e23843818ab68e9f23f402c470d8e1a1d3a4dbc5871a4926961798ca8920f30a402c46fd8d8626720f5c6fd0315016602c81eb120e1a7c2a8864d07221acc69182fb06c22b144098af711c2267c0fd89a513370f8c55a490780b207ac61846fd8aa21bf20f5c1eb0722154434f86cf0bf219341df4361860219842a8839102962da42a1856b00fa304c05a81c719e507ae3268d2306c22144323864d1a460bec32a82f110ba210c0f589b686c30d843268d2310a111be64280aa86c31934691830105f61954178836108de241c4cd81eb83d612640fd89a507c235bc5504907920e26de0f581fb15320f8468789a786aa32c2237c3910aa21a7c36786610296150c2378c74933712644d189e4920f161c50689db13fa125c34091951a090d863268d2310b9016602c89a7244e0d8402c8907134e191c1c8899b11c10d864838059134e191c5a68b25168610fc58383df06c2116a323c5690c8d269e2a883910d3e1b3c2fc8665077d016648380591ae9269668680aa80b30164132c36318cd07ae4ca898d0932268a047cb7f070a282489d834503d6099202cc69f0722154467488511ace023c34285190d3e0e442a886cf0cca45940e385810ab22e7423c8bbf00b204d407789b7092a2a044d384bf07c21eb460f89a4950303bc4d384bf07c21ecc3d687e522a6323429681fb13f926de33184fd184e16e489849079ac2241c1c888390e9e2384913899b8e062ad23a7c3910aa2052c504801f070a44ec166802516fe1d3a483cc15026a052c4838adb1582266c56784990aba14b43e687b101560f8c558499b89322a046a94907982a052c1c891651336241c55c87031551241e60a813507221274483855d136e1c0c29687cd0f6202ac1f08a92936f157424e852d0f9a1f744c889e903f63232483c49d182a04d41c889070e06268c581499b93362aea483c9b7164e07d488787cd0fba241c4664c158722154434f86cf070a282489d8c1503d644344d74d619ac235d25cec391028e2e72386c5ef0722052c38680251411292633c867b149135d62458c308e1b15441c8814b0e1a0e1489d914b0ad6302a587c39102962c3c1c283a9075631726b9c1470ae21e226b0c69f0722154467488511ac21a7c1c8855119d2359c24c8d6f13462a826b7c6c113462a926b3c69f07221544674885c9ac31a7c1c8855119d2358432183a9075631746ac4d618722154434f86cf161e33a46accae11aaf1b0456e4c5d87222dfc0a58a09229631726a9c4bd0f5a454c29685590f11353e1f08cb89a97126424e8b3e8033006444a4d43891a0302687cd0f061d35062f18e3d0a5d34f634486630437164410d4d258cea3492694ca190069023e0478d2896330f5c58c4d3180ae0fe42b7c033041d023e1c8814b0956191c2a583851412150c2b783a9004a00cc227808f118505265f98a19029134a61c8814b0c8e15bc5df4c3985e619ec3f7474f98721d3a693c4ad17e51e161f18375118202aa375c7850dd534961798359235d348e2f7890c9a3732142604d19983e1d6a689c8c106e9343e65088cc9a1b230446646df8dbe1f7a62fc43f203d266e5558ac918be0f8c24b899b06e9342e11087d70ac130561c88c148f0f01f43c3497f83f225fa67ec10719df148c2684ce98bde1b3a3a7c54b02961d3c2a04ccb83f64424655c27d0eaa1fa2587c54b02960e445bf8bbf03822c3c2a0846f031532a60fd8ccc9923162433f85fd191f08742d94c779c7a178a639c4c11182322243dc1fb131d1c0e21f83e3015621ec3d981350fea1c0c89d4c6d8aaa044c26b832d00ae23cc1fc4c5f83ea2652625c17d08453126460859e9887125c4054c39975226e40c54c2b87361402611c4ad223130862568662983f454c296410f821e0824196493385e607cc4994c1d839e0d141c14c15977e02cc0d48cf2977f44ec5df838498270ed48a74c0d87ba45125ffc7a70f652fc624c910e97cb007c01983f697a7199c2c58bf097a30fa42d54bcd86b62762521c35714852eb61ae8ba586ae28da5cec0b7161d2e3e183838284cb00940f6826501812dfe03c802b14110c261c2838700f60c1a0a4c391060e00d40a48a08860f0c1c184803496f3163c0f64b73a25a11f25b8c66719512d961e2844e968f199c34f83070b1e198a59cc43f08b52cce2f686ce965f07cc1874b19892a) (ReplayFast.packedGroup 6 0x1302715c1b1076531b68d1812a96a7129425489aa821f113403640f9a09208ec6e24099891602641cb810f0bda199c2a88c6d038e1c0c448818b0d3a03e45a98e1d88a201b2610c58f1a712a063468c20857b0af45404dd785520aac170826e813302642a8810f0bda199c62e8c43820e071c2908581030a03ac26840998b9e0262379c68b04520d3a04cc09906aa310c1ca85ed0cce1c0c32d86f2988702641aa8c430a06071c0984c5f86ba2792621c48b0cce17b462e809916b20f4c6e78ac515ee2bc4621858906a2317a6e7c6bf16b1310e5518af11b9e2b4c8a287b30f2a440a5e1c35d13cd2836105867183b62c2a237c35d13d902662e7809882270be45f940998916044c1ca85ed0cce1c0c32d80988227044c5068afe8227044c35f846f22c2190a237c6bf1606044a1b0c3610a0e142c54b43b98ad22f0a089c5cf0916199c2f68c5d021e044c1ca87030d3a114403683b9014d044e33385ed18ba19c4087846f141a0e540898ba5838e2242506c6670bda317435f899f244e204c5788a6b0b12181c12b8ba51c3a1792237ce2b08de17b4333869d0e060e541e9835118ba1afc5069227102620e45788a6b15a6162417a8c42814f0864053870888df38ac2f684510cce31742a886bf08de0e543818dd70b521cca6ebc5ed0cce31746eb8d0d0e0519c63388afe982b10245b1467195e6305433888209c571afc6e7cac515460f7455a446f9026267c5628a6b1b9e11bc56f4e1587d6129c26a4dd7877201b435948818d1222026e7c1f313ed34e62f68d389aa717b42d580551aa536f63fd90791cbe09e47fa4d6f80fa35ba6a9c5ed1aa624026d9cdb320fe39c413b90069b6736cc13982791ccd36ce72682751ff5343610c806d1a1a1c5a6d7c0af01720b9260ac9f9134207cc60a4d7f8d6646fc0c5436f84ae0dba1dcd1810771029e8c980a704ea08526bdc1dd04d935de17d832896a706b44d54a21805e2882386cb530e1a2d726b9d06d1bde08fc85b4d6f878a00d26b3c44d1ac316346a9c3c50b5534e600f80331201349606f811a9a470b341374d0da31639da679c5e104b511be2379260990b00cc017919718472a140364b0f87a211320e0c04f1751043e0878107021e15540e086f58a42135a1ffc6670dea199c5b48c22821f31b42f6866707fe2c3c1ca87030cb6043c6424b0f87fe2c3c0e38c85009a140c0964cad816615c2587c3ff0382173c2f68667195a16ac2c186570b1a1c0c0bb8cf3161e122c35f8c5f956a2b7c55189f714d62bc456283dd05ea19dc24c880a961f122c275922711c2204c4d08ab7161e07cc62f4a0d857a2832679c65d0aa2150c674c48b089d32b61ff804f190b122c5d44b7796162dbc168822e93af29641ee8a5a8eaf2ddc4eb46f585f234e21ffc1c10b9e17b43338271072e024c3ab85510e06195c34e85ab089a0a2c14a83ff0e8201b410a821907ca0ebc00482af2262178419887190e6e074c37a920d04b5259e6a5896716851d5e1cb81c10b9e17b4333858d0b560a2c14a8703042a086415780730cb200c40e387150c5246441f283d50e8201b424184210bc2465c26c870f0eae038c36341c1838231b62f6866718bb1a7c1c88702984f1a2c3b58662982b27e49308a6c90c329b412b8af88f7b07cc430474f8f7a1d3a609c35d13d52f361ae89e8977f07cc1254ba583e649825bbcb7704ae2a420e0c1c1127d2da6346888085ff0bf417f80348ed70c0c3b543ff87fe1aca49fc051127d1ef65b487bc8ed70c1401a446d85a608ba0e0c5a903810ffe3b5806c8383024c1cb85ed0cce070423683c50aaa0ffc2264b7f94d60e7451b486ba0a2404c11d8dcc83830e5c2f681c10546199c4658702838321ac046805100ee2dfc2aa81070382148426841c1820e441c2628261018207040964b9d82020cb417e803496ff014404983970bda199c1fb803304de0b340368702946728cc3038a30923324644f94a879516181c5434b69848a08dc6cd4b5993f20d7457f4b3d8d1a12bc182866281ff1554883803501fe1342593c96909f212b48984b0f954a2adc1ee8ac696171a341a74a0b94f249845054b05820a0cba581caff15b72a942858ac68f7b40ec3de8db4800301840004ac194ba0e745144ab18aa21b3a555c0e701d2198a524c66f14912a362ab860890072a34060808d10052a063388b5a93fb27641ce89e09207191c4814907a13e373411f905092072e944fb47038aa21aca323c35d179902662a881c709220414196818f009e02620a4c48b0291190e552850915a9052661880590a06428c24581488c4b28a41ac89e888cf119c28585071615119e582850916790d8654a8509157105260a48c3083d7119c3594149829207264d086c1133905260a48059039221442818c6706aa191c42181fb1952323432087df22a6356417886650aa207ac09a852d0ab2071c2c041c982920164428850303920bc432a869b06aa32a442141c98722154434f86cf0cca07ac5878d7282931a7c2a8866b07221acc0e38479020a063a0a3c909061d04462c38d00811f1b0c57a405980b21544481890700b2458402c8669011e348c0888903038e15442c08b9d0ae1023e0478c3082230e44252814b141200cc4fe408f80b21544047866119f9023e1c885510d3e1b3c2fc89030e0601640a3820d0222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20f403991f7801e37fc20b85ad18c5203e68480cb017e076c2ff8c0f18aa38242d685bf1c22121c4078e0700ae16a476951c7866208b262dc2b318fa3802408c39322d1185e162840c8c2b0b2495542238b5a0b2c6ff8073058a38041698e1100ba0ab405a8c5b23b61e643ec91fd0e52088c30a86170c46178470585c51c12105c1dd91c70925088e35d8e0f0af206f46fc40118342017419d800d23fe48d4922801104450036005800d102147d615682c5058e37f470281d306763b7611191851db947ce3cc872924e2115419883a1111237d41b48df723d61f3c06e91e2a3e310a48f7c5751c1947b606d8e00a3cb0da48f1c15b02a147760cb82b30f31476e03982b923fd2fde15882b71c0249346ff453782fa44ba202c8f317ed09a61678405089e1144019853704de29c413451d585964a5a8e8c23f1a1147262318b64a38f118c70351c38a7644f28e0c2451bf50a5614a893ea37f13445448bc0a37b28bc1ce8a62a36f13c42768662930326044c3839d134146d627984f522e946ce5bf8afea3170e3c8c54e19a36609dc1398e18a367384c13a8f18a3632b144ac80f113ed14ae24e852aa35f44dc00b4d398066079c69c83fca35b199c33581db042146ae06f91ea9d7701cc75d519b8e16482c3a2519980ae0ff28cbc04d022d465602a81168c270aec309519397fa3ad48c6c013081d462e1c481ad070545ee0e285808a6b06bc29a9182a2ef057c3ff510b803e442a8b5c355003145962518442a22f0d7c5c14f6b817218827b1c4970a0e12fa755c5f31ec50bae1758eaa9ec7154c1f68e5e98ef006c01582108a5710fc63b852a9d770ae48f54ea984ee09d475d4e9d8bee445a230c08108c13a6e03b807b1d3a0a9a649cc931d3538ce7198f6302c23aa274ec077003601ec01585f50422095271ac1611c69360e7b58e9c9a2f360c8b28d1104e6345a8b2c27504ee36126d3c5450a85365e6cb85e11b4d458e26583fa972f01ec03c838d172d360e68a8d8304f236a239dc73b0625457e01980310615455e2f886ce83af154c1f681d716f545464ab86c112b521262fa83f31091453e15480d3012d452e2c781ff16f50e061c08662a28f0f8c64451338d7e2b524b8c35d15a503ce07986650cd220e2079d13301e6071c3328970a26719ac3328812985f08fc6174ceb88c233ac2cf51278c7e0c3a3aec75d0ed1448636e87f2a227032c03542df8d820b7a886c0570422442e01983faa20b122c1fa414382863bc2881c46921f3035424950e1a32a165a86bc2bf056232da864c0d508ea2742501c0f11405290e0d08d248c4b189452189e8a1831aa4851c1c50ada1602843c6670cd224e26a0c43f1a81323e33f8c8e977f49ec5df4b2f85e619fc10e8357165e16cc842c7db0eb504660728118830719a41cb8182a10707e41ab82f319991be600f86f8a0fb0bf419350598aa60fb42674b6996d200d282bc42d1dd202aa19ec21d05ee0cf26a8c05b1aa1343635286a1054634326a8c05d00c23542811c05b019a0abc1104b8f8d5a1abc0c54025806600ac012801f07222e3a80cc4a31fff1a3427e4ffb98460f140364b6789462d9a36fc4990b0e0f8c2cb843f0dbd3fe664d854d0a263f4602a84ce9f97155426a4fc782c605747114fc38cd60ca4352866294cb2bcc532839d14613da6168822c9d670b3c1374e3981b21602714ce2902c2057471c4e299c52058c7b44e9d9d3a3822476c8ed1bf93aae7068ea502be3aca750ce9f02be3aba74eceb102be3a82476ce9d02be3aaa0dfc0c702c605bc47681be996b32d4060403d807a01aa7dcc2d50c393e76119822f068e45d27cac02d07f1020e01c80828237038c08d4f8b8b7e08ba7c1c52702a53e0629085809dff065c77f4f79a2ea39a27b6c62d02393d6606d84929e9313842864f45807201aa79fc0b309253cee00e8f3a86e30bdc1b84e2580e601c47124f3b80620fe2799c03300620c2c4794c6198c2413419d90be98c30cdc19a905683c7078c165822c8093012463085aa9e630b4c1194f2b81e2327a78dc2ff006a03ec1944f09871a0cb2338c35f05f219c47844f118cc2195427d41138cd6044a786c4af09f93c261af8b768eeb1dd42964f0593f20d5c51c49b3834e01e44d94f01834e0542025c5ef0bee0b9a00bc3bd0096005a625c1e50846312c019834704613bde0d184df1a493bd62428f109de701ec16580c09de311fc1e0840e8e0b06643e7403b80761c12225c1a308953bb606a8469012e00842264ee98f5e1e4a772c33b21852a262aa8a889dc70bd43684ee19b3616bc6e44edf97aa16d22e4c5c908d93b4e108820f1d8b0e4c17c8ec386be0ca2546c09315192c161ca8b0499fb155467e484b8bee212a5bdc5f316f5010e06480428083031c02043b98a8a0ee26bbc38d1aed2ef62a38bbc9d7b1a1c1b18cb099ef1a7467b8253227a01b2274c0d509d124be0cb892e9d6b01748d54ead832a3492753c071228d32e63d987e519713a563f0859e9d1f03c49364e8987261aca73fc05507ed39e68a6926c9cef14841744e6b817e1872734cd691ef608ec7c24e5f80ee01f423e4e5da26213f25b4c76b16d1396651c835913f1391e72389ec9c9b25a43308b6e9c8f0d645164e4596c62c8c2828b4e800703240014e3d953a181c54f4e3795e6162457c4e318932) (ReplayFast.packedGroup 6 0x37fc93885e103a624da1dbc2c305d90e861618f9a846b185c6fe85ad0c2a38442d78e09176a18d4412911d05ce008c3044223a2ea08ba0eac2b523fd00de11a8150801b00dc70082c5057201cc8c380cb0662018c0078df5001a20f475d8c0700f20edc404892a801b036c162800f2402248c0068e10806f0ae4039918701960cc4031805b0002003c1228dfb23e6076c0ea803700d6088c7038057074100de0318001006e00fc70383a19ade494c705847f1c11075637081d50ef208d61b483a08447109c2158c4b1c12383470785c517d50756000800f0dc21b9c3bc872f11121f3c8f18df68243121c15a82e5024237fc03981451c1a10a494c8e051bea13840d091928243318c0a240ed9bfe065c8ed4047808e34249548e010c5203b2023d2a91c02003c023814481db03b411f8dfc81db02d42df861e81430f0c0ea404785a616fc3e440238a9e124a008c199188d0036016807d1c1611fc0ea8e088003003c014802300623a8c70480471bee0004243848508fe38447078e0b0a7611346a182d3059208d46fe4001801a383c00080ed044637f47518e091bea2fdc05085771c2216bc008844b1c09028607682231bfa00347078ea31c1237d406e80a105ca38048da82c9058604847088dff0e2216bc75a457781da088c6fe8df517ee037416a82cf1c0a37fc0d0833b10c503b60068e0f1d4638240768df488970b1c11ad1d11c01088e0068e0f1d4638246fa87b91bf215dc2258df5046a0b1470082e505a238140d082228f7308d41658dff00e62fdc1628e0105ca37d402e82d11c0a06843cc87290e01112e11a82cb1bfe01cc5fb82c51c020b946fa805d05a238140d087990e52112c6fc8701834206f2225cdf5001a383c7518e09089615de27085771c19112e11a82c51c020b946fa82d11c0a06841658dff00e62fdc06e802f1f1508d60068e0f000330147518e091bea008c01489b91bf20654684800101db13848f74001801a383c0238df71d4638246fa8bf701ba2ff40008075084e382c703853b22350036017800d1bfa03b416891c7001a37f407682d11bea068c7518e0909ca011c6fb8bf701ba301491a80731bfe0dfc41840ed9c0a3a8c70480dd1bea03b422587130f2247840068dfd0346139402e8bf7046a48d48ed91f6846b0b9470082c5180903b60068dfd2406380417283311bea068c7518e0909ca00bc1188223045900368e88e011d46382411a8e110b5e1c046fa81a309ca011c6fb8bf7001e03b4039809f001a37fc00883311c0a0dfc1d640eda3a238047518e09046a38442d780ed0e033a8c7048df501ba0b0c1638dff1c0a0cec8c2844a81db30140764235a3a238046fa81a31d4638242728bf701ba0b246028bfd008e37dc018802f00e601d46ff8e0b04de053c89640ed9bea2fdc0d18ea31c12139406e8bfc808f011c0768e11004600a400782c919b9011e7008047028b47446fe40ed808e37f46fa80ed046a380417281451a120cec7688e04846b03b47518e09008e37f42d78df505860b1c6ff8e0503a647d419d8edd09c247bc70740ed980a37d40238dfd028a0cec70280ed001e0ed20a2cea30f723822076cea31c12121c6fa819b00e22fdc06e8331180a47aa023c02f028a03b417280471c0103b609a814501da00bc790870081db3a8c7048023005200bc0078487090a384470782d3046a030418280ed096612bc6564145826a3a8c7048023005200bc007814505a230141168331060a03b425984af0e0212140608cad1c1d05160a282e519a3185c70041458b5a38142df81451d46382470887b9890e1c066fa8071033603745fb91ea828b3a8c7048e11090e37d40cd807100ba2fdc06e8031001e0cc49018e0105ca078c95287011bfe46ec3c8836b028a149c8968e0b07821ee420b8cd11c1d3a8e6fa8ea3240a37f419d8e051a120cc400783b51da30b1c76852058b8a48128dacdf5004600a400791b4a40b00c489851b5830e036c7028923067637f2751cd091d4638040189131047e46d2751cdf501ba00c490282c5058e0b0c6fe8e051bfe44bc89884d90b5a3a8c8c2d18507b54816014800f1011480e162802f238d3e2e91a8f21866208c2602c0230052003c60245cb8b8e172c3314bf78052008c5fb8e11056a3804156800f19b92fde5fb82ad005e3e2a0e7cf21039e0e2a5fbc0231bfa003c5fb4edd857e13942d78edca403121c2418e091c1601f440451f99c0a47560d08df48dcb0b0c3724cf3857633ca8dac5c51bf93ad68c783da989712146258e08801f003c6844c4b891212047088e0b101f0f2c0ea400f801e37f405f823f101d1b96140874a882b07a413742e5819a34220d5c5c5045d004e2438e10801f02fc684800f18aa312a007cdf50b7e38442e28e09090e3424172800f1c1e06c40d5801285cb342405980bf045a078c0ed8dfb048a091c7008e0305da0b9407085d305520e4c1b340138dca37e2007ce0909ca38442d681910662047c3898791082a105c034800f002647ac15a82bb1c0247546ff441589ca1052372cd09017e1b9419885ff189737ec122880f881a3802372cd090196381405f8bb9176e203c6fd8245048e380470186e51c220b0475a8e090b8a08bc6318c4b1bfe13648da80731c1e122441e4eb583220b042438eb509ca383c0d78df7180e01c48f54eb59d6a)) (q (ReplayFast.packedGroup 6 0xdce3b78372a033031c0434ff98cbe088a7dac9f51f37420c57a4f8b8192040a7bfc26f04a93dd634284fc86830d041d74f45a23a46a279ac3dd052d3cc68de8aea9e43303c2a14a578cea19bc525468194921a0452b4f1b81fa042c01a43a383260e8a702c5471c0900de06c80369adb19dc6b646138906184a78bc66922c9343634f8d0c9e1301cc81141498b2a052202cc59500b1000e0ce80029deb11fc8a44cef8a9a33ba11ac5f7046904561c9811491f3036c47c40a7a312029a779c0c51e893b7628b90189da70b1c8d14ed189ba3bd275ac0631de50af634782bc9627151c589493782da24da712c06f1c493a8e2518ff89d13153437a418d83ba063272cc305069d375e2f88dd6920317b448048538d06214a497c0cf125d310e2a88c4292f315144bc42bd8cde0af250cc3031431391e7238ade9c33014c8b343a3818e0e8a08dc19b0235020e13a8082992b06b4605440b8ca6102a0d2c1a50d76325270bc2d1046538460868c969c1f14545064e0d8d0210242c2821d0b6924362fb890c9c1719fc19e4e09872e455a703c10702652a262908a889bff14846ff4e05977a47245894e038bee23aa700c585191d37fe251911f178d37f628d84f8979319a45e44dfb8b0a16c26fcce390925059607881649bef396457f4df58d1213f26b8c35f1e3604248b44d6d8b12181c2d94d29958e03c44ad4d098aa6133a679c073247d337602a9162980b301470c8e168887162c2214a1b94360c5a111c34d069e0b441114cd1864e195434d4a0d89462e1c267805507f20f0c27e43ff85f20ffa30bd1790c2e1dac5064ccd8e720932656c2f71019316e20084fc989745a43068109083930de0fd87e122da449c2cc4c19832a06e20a3c2f5028d305e2df8f30981f05440ab81af0a79003e241800e980f0e545584c0580fe386478b82791e69209e02a8826907703c441d4bf7873a2a925f5c481182d2ee60c5804d0311182e0e9860b0e892ede1f18c7291a303a44684ba1867a44846474b9d85f2044c6944b9196a208140ea49b981ca054a489c04d122524de07281a702a524ae026809684d7081435686b104d62e841964889896612c488c48798cd60bfc611866290c707e43988316901320244318d7104763ed2431c245046e35b2404cfa91ad608fc7d347e38bde44423e7c39305fe0cb23dcc3e30b2d1de617c835f02120caa39ac2f906be2dba398cca10b35185628d8577045208ac3158615095a106427e462b85f20d7c5b7851b0c1a1df41d9861f8d62428a30ac35f0c2a185e029812e8c2b00d407d8ed28aef0be41af8b0a8acf07e466645498efa4602261c393172111a62e28bb4889701f403182d30181111e23484508823194c330834c8697199c854431992ba16243f142e58be217dc24942c38946416214bc0f11f22130a135c3eb07e613345ce42358d3a1524101c66b1d1107562fa85aa828b141c47b41158406045419641218cbe19441a540479ac63dfc11d8f74806f0b5461b4013819e0752007c3bd088d00361b38699025900060008d09001a37f415882bf056e08ec7008e111bfe37ec315828105cd0036000800d015e003c0098c5b1c09004e0908d088003011c7008d09047e37f40238e01000234248e081db001a02d41178c0f0b7e004c70440019a12000401b8dfd024304841a28e0304923342090c00d1a1226f46fd824523d9012e17d8f08806f00340258d08800300348f680011a12091411f80371bf6076c6fe4037801a02d4684823f045a37f2000ce05001a47b409080711bee002c1988df5034200346848001001e03646fc91d918321c440ad8455006d04861988df5034200340618d0900b61e648ff872923c237d40d0800d0186342402d8001001e036406d8df91c0221e44978df723ca1f3a025c23f23d9011e06d800d809605140258d0917722edc0068e090b8a2a3c89883cf008e111454081e50492380a023d1c11a11003668482350096003422291c0801b342411a804705a638441658dff05a23814025800d1bf209141248dfb1c0604a40904235808e0b4c70882cb1bfe01cc1688e05055a02e4031804b0b86089c1358e0b2392381c1dd823484d738446ff8073078208d62d6848705ca342402d800117722edc12282491bf6380c0768e07084e10448fe91d523fd03b602b85a906321012023c06300960b94684805b001e473c705807501da382423f83c1048a09240238dfb1c06384462a9299056a16b47028df5034247fc8fe841108f647c470740ed80c6003c060802d0b8a44c2025ce01001e03b41358dfd00ca477c6ff81d30c6a008c0238e11104a08d417682e700960b1c1388e05052e1cc439a920b0fae33cc3a28e0b1bee1dec26c8e11227a470c29385671c1d0a5e1738d09177208ec1ed8dfb04820cc41498e030d9e177c102836684d70b142e287c881db18d4076826b1bf903b631a8e091a12112c705844d1c0e109c70486350896382c2268e070776011c7088487046a342402d841123fa100c14b82ed1c0a37e416180cb01d911362318492852f18d46848bb9176e08ec17382971bf5112e70480471c22121c31a82351a120f0422580cb1bf21134208878b24160bb417382c304e237fc0e98cf2889b3424214857f1c19112e03a80471c220afc70484870c6a342402d840305da0b9c161827123f2) (q (ReplayFast.packedGroup 6 0x29a424589d682770d0409d89d9145a28a4078813909323464936413b8d1e0e7419e8abb113627a444c850f02721f04158813b0942127c0fb81f10d910cf633d839d06b227b4078926d0eb61d9c19e86c115b2174c56e43598272126415843419262252c3608957091617544a3894912a20f7416fc1f9028d05861cb82d512de20d40b088e085ab09c435f912882833784396411f86aa31c47238625023e05040b0c499027214b43e9877723ae058215cca3912b629b44fc8ae1158e34a424c81390a5a1f343af8c9f06aa31c46fb42b18eea0dc214ed12912b227dc56f8ac5146e0a3e09c816514fe475a141ca1f1e56278212ed13f161e13f20efc41105a2102a0e8c9e3128a03c453c41bda2521afc536419f9472058635f8a36828324d4498835912b1047e50f89e106b244a2051c60b1279005e1c79023072e00dc8c1851b07261aac3528341002e028c08f8c711f26240c28d81410261047e0518283071e408c1cb803723060a6471280170a363e2406d829304e2067c198811f1da6058208fc51b1e0638bc7bd81d109b23dbc4df8195018e3e6408f82b90e1620f4905921b1ad239a412d8631124610e403e8fa2833f0e3c8118397006e460c00b851b01460a4c06d8e6900c60b1465a4161802e146c1c79023072e00dc8c180a305063e247cc82b90532389471784d90af2048c7d28ea51e0613e44e08d691486017489e80c523c205847d141418af2306c8958e4d167a1d4c00d8117025d028e00b8341071e408c1cb80372306146c7c680a302820d541cb83931ad20914098812f1ef615e41ec84af12d105061c79023072e00dc8c1851b002e028c78183311f1a13641388f93033e35a406681410342047c38884550dae0b7c1d2414182823e4a0cfc2b305623e641a28f8482833e641a2823f1f09028e28d838f20460e5c01b9183002e3e3405181411f25058624091fe8283408c6b4839306ce1ac435586a50d5e091411f8f7b1f0a1bec2ff844503b602d42e985d109260844010805716e5028e1aa8c7107260e3c81183972306240c7c940378a36187a00bc141006e146c00b902309b209c427c913d01460a0c14c8293081a0ab40b0855f21cd058609a89c1053a1d0c0e8816102363d8470f8d55018a34fa0b0c70b0e26482c3c18745037a43a20a0c0370a361ac400b8581204613641c784f9227a3b4c051d0b9216e0a3c7a040378a361ac400b917b1836160471c81350682408c26c838f02c213e401b913d21fa3d7c67d819f0236424c3888713231e1e0c1d7833107660b4416a906d0146077c87f83db0c0e159201bcc1b09b233ec14e80371ec2067c24081bd0fae3c246aa403789b2306c67d829d055e408c1cb839304e2066c08d870b0e2644dc9058783037a050422584830882440412e8037027220fa0a0c11b0e1646ec0cd80e3028215842419101006e006c01488dd10d2045c0788ef88ac3046c89b819b08973c246f8429da12a3ce4147c19f0b91058628d8017204613641cb827102c23bb4147829d089606742af87430ac242542e48f388e8740c479185c98a52120469d811a8ac313640e887450e8647841228f128abf424c8178f5f03a2466c08d444ba1d2439c0cf8529090215843ea91e102363d4a0b0c51b002e408c26c816121d2067c7a984f9023644f438990e70f0606f629484810ac1058628d86b1002e45ec71c902309b20e4c0de80c902c231c4726844b0abe0acc7538481120643622afcf4b1ec214a4723444b82c20324159851b18e2005c81184d9072613e489e90d51ebe37dc7238ea70abe43f20b0c0c90566067416c851b0d62005c8bd85811c72408c26c812309f205842258d3f227a35ca225cdf1047e41ca0b0c0c90566067416c8eb504aa076c2e4913d089634fc77c909502c2000a69fc0710a5212046858ea700b63552225cf5f03be3a9a0dec2b309b23a2c70f8d21019a3a9c2408489047e3a1c746844b1cb5005e69f85790a36005c0de8e3f053a0a647d982451f9906f628d8d3f002e13640c980cb1bde387c08d91e10e5a06f278bc23f1cb537be2bc80170a3604b402d8341204613641cb83931dda0a3c14e8299232e432406e8def00e241fc80390b721563d040e891af023537be0658193037a09143968f231bc3478408d460b8c16256a00bc51b1a7e408c26c8d55023644dc00b8d21051e0a746d881d11b21005e6aa80e300ba01c41cb8d211dda0a748648def1b22005c6f04d3f8682146c81184d9072e0e4c1388d3f02be064c1d187ff0e5a00e48f08f138236355269fc5790a36136469f8f131afa046c385913724361b9c3188ef308ae39ec7ed8459084e3f9489f8fde9cf745048ca4341872e0e4c1c782710a36428c6ff85790682326a6fac6bf16fd182e1ce89348683432425186ab0d4a04c478b8df50946136403284f5223a0f0c2dc813101fa0d0473d8f1b22ea07a43054e7b805601ec18583430c173de470f8e7b1cce182c72d4f79a1523de46aa8f13007245da7bcc11b23c21cb41d18fd71f8a182c7df4f178262097c07e84a31e2e13d488e83c300ca44447bc802b06160d0c8cf8e689ef303f435586a51e3638647bc51118d4a16e278bc4a31beb3dd476e83668b73128c78b85b91be942a60ce819b1ea5428e2518bc69f233e448ae50238a3615a41a884ab0edf13ec27c86891769) (ReplayFast.packedGroup 6 0x1afc5524c0b8126155c0c54bf7821a3382498c54f12612e765128bf714b12e4e0be91349723095c2f44555872215520b3c1670a612dfe09c8d1896d3043488b4b5185da09522aac1070aaa071c290818f127e1f52471c8e30ee12c4e4ea8b12968f0a8c15480d381a60bb258bd15f0a6d0a0e32e8661050506162aa8c431512041c29081c70faa1604028847501d60612312c3650ef9006600c86248f0700643c1455b8032156a305c0190c15134e00c84d28f8300643e0416580320592587c0191c312c0e00c8f1a8c2f006430b4a7f8032325253cc0191ae109ae00c826a8c2b006430a47cf80321f3a444c019111129d600c8b9091a30064468421b8032086a533c0191a7921e600c887894c300645ce440580321012076c01901d9295e00c8c26948700645a8488580322212506c019196926ce00c89b293c700646b743ff80320ffa07fc01901fd0bfe00c82fe93af00646a1478580321e123b5c0190ed5200e00c8802860f0064183430980320c2210fc019043d270600c8cfa937f00648ef499b8032302a3a9c0190ea50b8e00c82e292ff00648ac41878032061a0fec01903f9255600c9118818300640604035803200d24a7c019220d252e7758eef09ca3a4a4a4c7f70fd920d63358834928b02c402c493d983e1f7a498c5f704050526701814891ef2a4c0a28a9691af07342a0480b8492367a3f7cebd14491c4617b86750fdd0db62c3843f09320f8c38888f710161ecc1b688d6924703c424f8000922f2c1c4cd8b1691bb0f8c54a43b787ce342206bc0d7076d22ee10282aa916b433c82885af21b522967638e911a5d22762a38b92912b08ec793418583121b6c0c24875922e0c422dcc5b91ea921a62728f4090af04146bb40bd847a361205dc5df0bb20196341869a80c717c4101401980321afc45d4019a2d602f405d806500c622d400c889518ce227442b86830d0e0ed44528875081231847a783331e59215e8b58cb1116921061228da4907f16e47a94835871a1f8a410c4a50f011f5e1ef808119d510c62c284308fab155426b47c18cce1a7c5a3888482bb057464947958bc242723c1c07910810576719816302ba3882001c15f00051dde0048c228eeb0024036475f89a21a8c2e547458e8a42d415d907a8e8b0abc15a90908e8701bc03a8e2c876702dc5cb83b28a5f037c2974721871e0e0a388c43f12a91c2e3398a568daf01cc03780751cc91b263618ae68c4b441c26a461f873a29a2305ca8116d1172627084df216516e62dc84e509be438a2dcd0e509c243a22b2ca2b06b62b4a2b0c68b0699134e78d84d2869b0be41af834c8abf2b543608ad08ab712cc258803482270f4408945358d424a74153452f83423aea250c0e907b107c62e981f0893f0f648ca85aa88631f943ca87f10b3610c411d85b488ab0d8c3438cc884b7074c15b825a8337064c0cd8f0e8897112c0c9819b1e0d112e8be8efc888311040cd819503423d9a220c4410326067478544419dfe3bea205c4df02350f6e05a8492874b16140fc859a86e345bc34943598cd2156a1a0c1f512fd0cf6754800085ab01cc15791fe85733bd490c8ef084bf03ac12f853509a10ac626e84df1e9d0a7628291451dd210b2147c5851a010a0e29b85cc84cb0e5c4ac41f18baa1a142518515162a3dd450683e7226106f625185170379077e410926c837b133c88e8edc82cb128c64b85171dba3c6c1e184ce82c3006c7ca413b845e318c1628254806f00c40108116802f06f40ef81650d4a0e4c00b8503006e04ec0de8691002d04ee09d90a31d4622e445a8161175906f6352838f006e05940ef82650d620e4c1cb9023002e140c09d8c9b01de428c751827106221d6c3b681bd0506256456f88b903e10a0e18887630e4a1d6c3b691530d7e256c5709173027206d453a85810ab214bc296863d15f217846a08c3109162ada132c2f105e60bd43c68a1e83e32bfc45a813924d62dfc0b0c78d02c21daa0efc1f103be00da0fbd131235107c601b80170a06197c88841df802e140c7a290a282cb0e4c35280170a0600dc09d881282c30f0c76e413ba1460f5c64d80ef0946319c7ba8355078644c42e985d10b720bc409d8311108504ee42887610fca322408fcaeb0d822b9a01bc0170a061aac352811f006e04ec34284f91e2205f489885d310b904ee41c8037871e0e4c1cb9023002e047c09d85030d6216040da86ab0d4a00dc3428c6704ca0d5427c8f1102fa44c42e985d1108645440b08a6314ce420c50f416182723a3c8a68164806f00dc1c78393072e408c00b811f0276140c3588581036a306c71c827102c207c44b481f7225222e44fb91b1018245cc0ef872106aa1d7c74741f78a1629644f2813901e20d7473c816483e305840f8850b14b22794512828f154907c614e8afe8277140c3588581129e27b409d8adf0a162a6209dc0f114c2140c3428c6704ca0d5409183af145a2b8474784fb073a1d8c24a8d330f6a2a6421584c0823f005c08f82651606047c132902311c2047c132813b093220e209dc11f04ca20e409d811f04ca15641cb839312de1afc61881392362122c2968aa3156a1f341ee885682c3256428589468277047c13282d4823f408c1c78559002e140c26c8397072609c415c811f02c204ec49e89e114c2297414180f109321d8c3da84c10d82)))) (q (q (ReplayFast.packedGroup 6 0x8c441c8ab711c2306c10e843f0a1641b2323c68f186202443d287a10d7e146c33a868f01322034323883913f221bc470881785e63cac24c875b0da2173c71b47a18d1e205c618868f0d7e1b7c03186bf0d1e20e4575886f156e23848a383e3093210fc3ef87e7176e454c3d487a117e1205e35f89f921062baa36fc51b038e15442c0883915d62adc2ac85690dbe2382406c5450ad23a1a3eac3df11b91e96048868f183e30c472d85f10e3a1534334801717921c4653886fd875e01b2364c3671ce91b0e2fa86671f2d141e34e8f9683bf071c082812c8313372c6e885e11b5502460488c2882033aac8a58cfb20b1024635f8e790d7e02440ef83610cea1a4c56a86750d1e20e42e78c1b091620643d78c0d103a1fc40c48aaf0c7e3aea048c50703be17b404886750a422fdc2a6810d02020ba470a84d7092a19641eb83ed17920e3417f85cf08461b0c4c98acd15922aa45c88a5e8d871b2428486c28d93251c54e8a590dfa162438887a48d870d5433a8693103220743d187f10d861bf43ea8999155e1b2456c47d58b1210244068f5b067216d237ec98d15322a4c364c43f123d141e347890303be024433a868f0a0e077c35f868f06ce0bfc0778ad50d9219d43498819103a173c8b687f1193e1bf2283c3610d26206440e916d0fe21f542838ab88fab20e42e786c31e561bf676189e48d93142460d46c39ada254a283c6fd13d5077e0ef86bf1cf1077e41981df0d7e19d447e86c310321a4c2838ad48d871f846828c1a83bf077c1ad88330a42043433a854d09ae1afc1eb8c890fca2074321869283bf1a3c48181df01221b244f78951157a1b0c07887630f6a3a3a364c68f10260bcc2b346c393de25447958abc83bf1a3c48181de85ff148409741df8a4219d43478c1b03be3ba42848693103245b417f80ef14021b2441942ff8d1e0bfa0efc6c30a9a148433a87d503be03bc17484d7092a0f5c47b41df8faa15343348675102e2a2458c8acb13de2b9c2848a7103be298a58cc5870b2e2c643684a898cea1fa43f28765103a2a2240bc6750eb6205c544cc9f0d2614244f54a0185e6204a47bc833113b161c87047d58a9a19a41798d3914e227d217fcc9f102509ae1f6889c820309ac30282050202130c70a83f305fd1bf6795894c8d93161c3f0880d191212546624091838e02441aa86c9020a04aa364c64701210dce1f482fe8123024408a8c2883131ebc24b880d0b122a746068aae822b1a3c04c40918cea024425b83610d2620643f087af022a122c5908d050d91045625b8eed1a0a23da048c551038e19d477c8115072a062409a80910dfa2af41b080590d262974752881905ee0dca37ec1c71ddd045677c867501223ba408a83610a1235bc59041158cea3be4048869310321f848b681150a4235bc3ea83d719121bf44f74091838e2f74048836114023baa048c1c70aa20e5c0c7809117ba2a242908d070fa93bae7758abc9df3041c0828abd210627a277ac1c7020e3bbe290812c9ddb2af45658a9b181a2ab2775caa702222a524edc4a513b5269635f868f102620cc4d289a09dd327ac4c989a5159534e61798d389da707e44c7463b861e18ec3494ec785fe0c9a762c2dd1325236e15488db055535b610e8d6d12b53b0e4f885891d77087420485b480c71a742a280629d6b08fc84b4ea983f207d44ba4ea594ba095c4c84d3985ee278253ac6bf156d045655e899110f627a2080c393020229d40ea865f0229318621183cd099d07de2c581f68d03148463041498aae0522339c6730d01020e06280828e87076c69c45358d4a14d2344c0710e8518563448614974319fc5d048858d3e2212707c6851c1d0c66303831894c319ac5304ea3819e477269cc01f1a7130de5a991be84d718141354a758c0a29d237ec6c315ce30dc37e4e938d7e381a141c65305053a462f88bc89a87113c6a143fd80aa0ff25a0c5cf18612c3633188f3098e39fa1d9c0b907652c265a08b0d0a0e2c225a0c5090a162d02747cacb1ec62af2746c10d193524464888a6f12092d568ae8f6316a93a2e15f81d30bc233ca71ac14d0a85009e013854091db23b47e38e351ec92e462c4843f17213a1e255853d11de13e2430c861134139e61ad8a38834b12240d24e698d7e28e25c8c2f71721396e2b48dfe9ae335c41514e4d826a05a2723cd4317350d662fb83589c7f15b46ff44d581aa432404b84d5024e3422719c38f0be21a7c8c582a3054e1934058884e81ff0fac07f4e2f872e0d2a716c04f00a6063a6f0c4af1bc1387e2ad853c9c330be40868ec2917717d445d4e07931621ba6f8c94f1bdf2c0c73b43ab87560d226f0c68d1cb935c642782a69a7f1a342518d3e83ef16340fb49458d3e25126b7c54d0cd2041c0e38521030a1f541c88a71127e063a41ac69f106935a62a286b29aab00cc010820e9a8712942a38d419e4203942a14d3f8cd2198c35184d09a7b232c0534d3b8d1e373a697c2c1056a42921d4c3a90756030268cc4b10966113c78085409a03154c67d84d1099e0f9c5814cfb8aa6129c4a78b0307de135a2c8c5930cba164458184d0992b3a8c64a4cb59fa2134264bcea30a2632561fc90a2992706c40604c61838e381a5bfcb7f24d907f61c982f91d8a0d7c0fe832694cf12b45334c4398362a8a613c0311e01307e28990a29837) (q (ReplayFast.packedGroup 6 0xc6633b831899bf109c66f4ca18b1214aa3aec2f50eba382a1bec37d0f093206650910890cf361c21390108f9f0f8c2cf450b80f201f42a0414f8a16053a3e5c9e31c3d15562aa81848f470af4349414f8d1e30c408a814e8b1b0d744f8414f9d62053a22fc35d10cd0fce0268da4829f1a3c618814f0b1a024475c8642829f1afc75d858d029e0fcc15e869310321f2c347845f1ad223844378ad51a7229b222fc3eb1a8633820a7c58d0d7e0fcc0a78ab687e717b42d5865d044b14845e3414f8b1a15343338a711d760af434988190f460f5c0a78d691d26117a0a7c58d07d6113c1f985ed0d3e2f242a68667012232040a78a43044a00d20a7c14f0f9d089618085210a9a12943e78e3506f607b41128f9d199e1f2275dc58d1d720242476c51711d9134e251851709a53ae62a681bc9d63048469d4dcf9a5227e231cc813107218e443749f586ba27d22c6c68f186204843478eb1057a0d846e7858c9d6317b4750851b0b5639ec88e812d0af237f2757c6510cce391a2c6c69310321ebc35f858c9d4b05fc4548d8c9c8f197432b8ff89737391c5cd8bbd078a350a476c4a31dba44c40fb83eb11d9369e5b28da69d43146c0fb40ff909203fa0ebc39703ad223610e8b4a8c7303c431c888d0d25346e0788d1b1e553a7e8098dcd048a427a747cbff123d3a1e1eb84609ceb33ec5ce840914c9048609082f9012139961318b30824304841c9832706be02426d2cb31125602d41374b0d86be1832090c1210bae0242430c09918610486090850b8b9e30a2090c09102420d7c3be41218d1e02441af91170ef203ec090850b0bba122c048860d0d4a39d417c866717ca33645868d531b4a09b435f8d691d262184732458d8d1e306c41c8ab7181a2b52090c58f0b1a0d7c88b877901f638dc0f381209ceb2da4048450b8b5617b42ee40ab8a1602aa29fc5450a7d2c965928081136903e607c900c9ce330841364a61838a04b22adc55b14c1079e0f38a43017208ba5a8c07b00ee02bc05c8b509cd31e0427d48a982fe22a46d04df39be62bea71bc0fb021200d2714c3dd081239f270acab515ee10fc56f4e07810210fc4634df78cfe087476f8c7887fb0ff48cc832c9be70b744cf447789322b12170c5f1016a0b8416684771ae1372e3e8910e84d708c4222907c803309ac00c4267817e099a6e1c94f1ced36ae6628da988122b4a60acc1516452d262278d40967f2cfc5a48409160d245e44789169b4b194c32a8651064e1abc35885ab1a822f944f14d9f9c523a8400048d191a213ea690ce711e2e34826cbd0751be608fc85d4d6d867a3ae2321c6bf0c8535a634786bf11c2489c21f8ab69a73127469c4121876604826b3c02d07f6397a69cc1390a6134b660f883893ab275472341ada27606b44dc48c5963e2c0421f8b108f730f8c46287b887070e0c1da81ad870606b489d4d0d8cd61a7c1c681d89a0f1b045524bd19a1a341c5e84d0da1ba374c21490de9a0f10ac2128dd49a0b3cc41f08bf694b7289c1ce8a5a8e0f12b43834a87969a2d243038b4e94ef2a1c548481d969a207453b4cfb95aa28ac1ce8a5e999f072c0984cc58d7e2a8a5a2c1a902612cc68a782a2911f223c5988b44997720cc5744c9581022ad25fbcac1158d2cc61ee83e11661223e1ef83e11649217e42f8257111d2fce3608a3497e302448d94bd98d3a35a25e8cdd9084e438a20ac41504a9251e0be84fc91ef144c60f83c3192906260c48947199e092447b444981b61124249423b847644525dbcd83222a109c7148001176e057c74f4a679102299c01a4bb79d5e109c7584b919a4634325bdcd2b046e34b259dc2d701812c8601883fa91db133c35685aa8477057411d88ec96332cac59d855d16592abe6848eab129d2aa62a9847c908336842128d9e8f2b1e548388d91047e401a3cad04510823fc22b7c05507f5114e2d4856e8313114c11e823f0311114e22990770f2a4282229c24108a5241e4838a89951208f41208dbe95133694124904493b7276c6d2433395120ccc7728f4a86670cdc1998f5295132f6482d4a57a13642642138db488ef11dc153446788ce2d745a68505163d15be2b783fa94031b5411f89dba0c2109c83349a58492091c1208fe688a7114c6e185e11b51251e81a8cbb208523de6cb8da2902f205c86348dd8fb61eb240ec2571369205e6e68427219d20361f08c4910a91b0e1ee829c83af1a74361401983ae3aac1f685530be638545b9804f0032452c4b547cf894a276c1e285428c8f2fcc10d8a568c0b07bc13e4091812239a21b9ceab03ae2dec07e810b148504961c986470c0a0814092832702120dca3d2c07b00ee02bc05c82ed054d1b7e31e84c08d93075c1f6914b040e0062048c091244919d603d80770551191e10285f7065a191c32f8bd08c8f0814302832d0f9e197c4254091812230a225dc51709463422048c48b0122146c323880d1d1a19d434786bf1072238455b84991cf22a9428583dd0975191e61480910a361b7c40686470cea1a3c3d286c90d7e20e46fb89f911c2205c4b746c98122191c36f851b101a1a3c60f8cd90e3a1afc4708e07156e37dc21f86c88f4b1a3c35f8df713491b7e048868f0132458435f86de8f4316243038c8e8c8f1a3c61880910a361a3c3d287a10c8e081440685f51ace1afc2e78c2115e6) (ReplayFast.packedGroup 6 0xbe40a2868d040207f432c869f0cae3f0c39a8577045608a47158e3708322e320fec201028a0d2417c866b06aa349c0fe85cf0b162cf41ff8b830ba20d7402a858d006907f60a2834905f219ac1008d2706aa1cd42bb81fd0452312c71b838d127908060a283490ce218aa0a2c2010d22173c0a282010d22174c65d458d85f21bca1aec60d0d5e4692104c40d19c908061a485d706aa0d241ae846f1022082435c82010b1a16a44adc6bf08421e6a2c6c34906aa0d7475e8209040220444ad846f08421ae42c6883892b70d742d48810840308040868348902308041aa834906ba11bc1048ebd0efa048430686b10d5e2da408480fb148617742d58d5312020f1c6a086148c2f258c59f881d164a398a30acaa3158a2ad44ac8ad3133e385430a42099d7a122c2ee420186920be41aa835d1d7a1a44245832b04020824408846f0c2e218621086b90b521afc3cdcac715e62b544ad8aa5131638a455b46178842204441c86b90b5216364cf858d0ab62c8a2c6ccc50ab72b4c55a896f15e2102404083dd1cf911be1c982050c190d760a28ebd19750d2675e8349028a218415b4349828a3af415b83490b9e11ba1a4c349028a3af415b85f506aa0d7428d8ea11d72156a1aec46f1d7a185c4d2835d12e21634204848b0d862f0a237cebd12ce1b045ac435d828a3af415b866706920d542a685210bba29c409885dd0b1a10840e28617134a10243cd8b59134a11bc2ae82e30ae242cc1248dea856f0d7457441d383a60adc67949a598262b4a4b8cbcd158911be2378ade8b1b1634578496793ea2bea175cd9f05d610946c14949899e0fac581476b97ca163a111c68d0ed6088a2c7c5f50b1e07fc2d548498cba21244a748ed8d1a39621a4cd3b069120462a685211be2253c1f584ce86930d244088ebd10c120862a8810707da1bd230acc0d07ba3a3a1a4c8111d7a2d04408866706aa0d24346851b0c2a391c34885ed0ab50d2675e8ad312b2267c1aa83491862185c2458bc310422b141ee8c0d17fe1182410c52102610d264088ebd15a625644cf8355036a30c42458bc301020d24562849702d50d260e581c50af215fc24584070bda199c384912507320c041d48e050e86073c1a44743904226e473b40498bda01243a1822e9023051475e8ae882d72a8c4cf91b112b22ad41ee816a8faf15340b2461798be2a8a1aec35d13dd17964a485e48c2b23b428b86168ab735a424f812e81a3013c068455780ae00d213bc27720f50fc62ab85f31afd0fa64d28247048637021e8c3e907e21daa0a2c3d1028a3af445c43d18fae165430a87d71d7a05141aa897107a220441c981fd01de03ec084810d0c1a00cc0f7855b12ce1a4424587579072489c5548ab487a325c43eb82f91d7a05142ca835507a21d5c62589888eaf30c42ca81ef0bae1ac41c683251af6122c35c8d310dea165448b899f10722b4c4b79227156a233404087e71cc21ed43ab8c0d19890f4675e87d7028a0d542ca897105f219ac3068b8316d21de435280fb0de6191c01a855b078e0f44618848b122e26d470a901e936b07d44cf49719d7a359a49ec22b18d91f5e75e88130fae3af45ac81450d2235bc56281c71d7a0d5466281f9101a25c428d81308faf3af40a28b59198a07e44da8ebd028a2d640fc8cc50fae1a442f889590b2a19a42a6852111d629ac2458bc3173627541ef897115be167c2ae8139093a24f23ebc691028a3af44cf81f90fae25624dac83923620f84493859e8faf3af45ac8cc509161f5c5e1492d936a03c4496497783f207d44bb443190aa10c43d949a5a01209246c9433d80020cf413c8ed4817b2cd44d280bd1b012cd61218239048e3662586c7e117ad2aa66898d289347125c28289a2921f1dec4e9847c8d233af4618468192d62aa222fcc1516e9083e5958409166905160a2801b00561a442ca820f08be175c5868b6910de1abc3588cde828b16540a28d3b0c2b1cd42bb82d10c56185462a41458d1e35d40a2466f8cde243a0a2c68f0d0234ec2eb886f03de1afc41c8ab715aa0f8c62481448d031a442ca85210a9a1a045b4810d1a62135a340c6910b2a0d54340820d10dd156e34e855a99db01ec03b82a68d2316543488d3b0c5619c439a83b30c291a466148d3b00c60e4c58681ef06aa204408680ef0d22379435f8cec9bcb1a3c3d987e5191a489a6b3c5950bb533b65aa8ac6954f0f841ef8aa699bf006c6b34621817e188265cc8d3161d313e66f8cec91a700cc469425b989e096a055c3e1015521be0a7886f1065236e00b839887e70fcc46d452b8aba14aa437ca750d7e21bc0488cb916d2379265cc6bf10de0d54048868f1bca1834315883915aa0e4c1f18145197226826f2c68f16b118ae39a862b05a215da694c3e309812e6e47b8edc923f14845cd486f94ea21bc04886bf06be2c343bc8393013a3a4c4d081f51c8521be70f868f0d7e34a43348805186221bc2a68a71134237dc74b910901de1f9c3d48ce1123e238421f92269a531afc3478805107234a41f181f91bc9387e35f89f903f21afc53681471bef0f7c60d4de18b0a37da383c6650e0d2abe1f68aae9b4b0d5c7694d698062378245dc393117519ce26c8672876f129c1db4d438d3a44f4036869f058e38aa69cc07912fd1d7e0598e32858319a43af41a5858206925e1cbc31569))) (q (ReplayFast.packedGroup 6 0x1b840d99053091206643cc41b38186035472880d91f6e05bc8258d9b007210ac88986e70e5e06cc7be815f032606da0d9c6e101b640ec15a8d9b00b60354728806f01b23edc0618253016602d405784870906413482789d71d9d05be06d903b056a366c02d80d51ca200e403780d91f6e030c0d9904d090e05bc828842922261b84129c1d30f3105be0d9904d090e036c81d82b51b36016c06a8e5100de03647db80c304a64a9490d80bd0083015c01c85a902de355413880870082115c76484cb0839094e06c8fb7033208562ba905283a70654794416f87f2337422b816f1d9106ce06d903b056a0354728806f01b23edc0578c6918d60f0c4e9913909b206cc27784ed20a63ca424486c7017a03740f085568367274c1e1913901b640ec15a80d51ca201bc06c8fb718d231ac0d98f2903a6120c82785692235074e26c83c3015e1b1c05e80dd09ea155a0d9cd9b01b23edc26c80db20760ad402d80d51ca201bc06180b320a612240cc91a11a16056c0af85271cd23df20cdc19b089611047bb92991f1d06ae34c90b08353255409040898a0a432a007cd3d00d90026351869d0d3e082422b8271001220c400781ff050216a41458d231d6618249158437227a1dfc8fd87331eda086438483e5090e011447a8f8a801f1a9432d86570c9e19642fa853508ea0aac23188ca8013195c42586a5041217d400482a908ea2fb2004c6a50d461a7432b864f041217d42d48e5f001e002415386090c6a4aa489e80db07ca1cdc0608c7d1eda085416387190b9a106c2d7836b10e500262d4820908ae09c49438089232215e403687331eda08543a08749036600241de8beb04a61c643cf85e104b502261048271250e46440368f6d042a086438a87411386064c06783e50012178424181d30e31003e2fa86a30b520824316843d0d3a115c0c8808900622dcc611912d250e06c40d489c30e66085410c87150e1e1d243a083e50eee10ec00780cf00ba4b5c37f40898bea1a8c2d48e5f03fe0824138820704de4a1c1f88191017e195c32c919107aa01b43a0821504321c5420081ab0362270c04480cf19ee107c745871887e31a740d4844700d909be05f86a50bea103415342098cce0e5c04981c71816243474e83f1190a02fc137820890571a7c45789c683ab176c04c88bb125627440ea47879c3a1aca37ec59d0dbf1ed436f46eb88c6446c22686f907ea3cec76b8bba8d23032c8d045358cce16ac3508662883b16a41fa433d82b22b4a164c2fb0d210ac65a18b2d07ba2c420cec5b90f290566158883e826f0ef422c8beb0dd6021208ec33d1ad9029e496897c800700cc34f8003023a1bf438c869d0cae193c34f8437227a1dfc22386350c52029c1f285cd083616bc532411d8d3a3da4275806c8007008434f803300061c6c08e82311ed2201c20d806d043202448d982430ba21c5c88185350839047601080030e362e3434e86570c9e00c40198719026e04744658159227a278c3bf85cd0e6610943a385250bb90476001871b023a1c6209bc69d1f7239ac5f7806d0f0e0b2408ec23d0431000e5c680210d3a1a7c0188033026e18647dc8eb31cd62fbc2de841b00da08544e387870e6e278c08e82c90e66086421291030e8e1c242bf80030e2904de09b8b8d0d3e1bf434e86570c9e00840188033086e44f44f1877f0b9a1ccc212882b0e8d04de010869d006200cc94e88071ed208b410a8219026e106c03680bf05a648b421b89e3138e11441f2877f0e66047422b8061090e440c0ce8f4d0e112e3634f83b1173a106a5bacd071541283634185d88deb0814090438985ba08745df8932844f0e7470541ed941a17442a686f50ca6148c34d836506aa12940e381c50e863af42e984a70946198432e81ed1a02123a0f6c3d70df2275c113885303da0b3c0f7820d07122d645ba8aeb1086051c5364b758d823ed45734b5997e628e25a0cae705ba265a506c0b9016e02bc25186590ca619a428f85d30d361874141836314192cf62ea8c42925f22dc4974b35a366412475a8dc4840f081c0ff80349647037c8f34b21828a240a58dc30707152c5e26e90b095872c6c5918607163d2aa6030807508fe47fa4facea913de07cc4cb474f8cb61a9419640bd817a1d3a4eac365065d26d61878812931732544b74967931602644b3498b8baa259e106829b00a60e540278ba4927b43242c748d5962e44ba36dcc91210a327a27ac4f509e6078214fc04f0db6070414f912281db058479d86f901d922fe2de842091532c2472242d581920b5244ac81b0efa31345e045c9a39a46e42728485231a03d2232c4dd217107ae23281ea89bb17247a184dd1e7916e62dc8895117e08dc45484e11a8d22fe6c684e11a8922560bf8245047e4222176c0bf05d919c656182dd132116e633884e11e3222546a442b1856216e2176c0b305d9219e7628ad0902b36c484784272115164e0f1838305a214020f6c0330b2607b440a885290bf0b9c06d82e4902f1a7c1d7806d086e106c73a877e90233f6c7ef84271af91a461c182c70a01197e0f184c904a9130e00e8b2083ab130c102865f03a919c645490028c1b235440b458d818206a4208435d80b601846e4434990ce403a100d04d090a414a0e9c05f03a505160a28ebd117e22e20c4c07d00f6062448a41fd90be24520a2c3550692) (q (ReplayFast.packedGroup 6 0x44dc3e386e70a1a12dc6cd803d002231ac7798e51012a021449540c380ba00e482880f520a6137c0d18119007a0a8403d8039126e2ef46cd83690a4e020c826801118d231ac3c182ad0186045c1c684e91ca23bcc06286e1188e413c1e581eb089d030e156804d00a639447f4806f1de603143708d0b0e7e12245fa80c320a9046601c813081eb00e42bc81308107020c79440859262465a041c03920a201ec825842509c22a5c01c8083002200f40428e51012a17dc2008c6918d613e4071c0172245021601c905100f6412c2128401007a3ca42708a9709f215a42b6857913723edc0428f7c81073ca4041904f08fe004401e892b1ca201ec82584590072414421284e112860ae43c78527226e1f1408d85111efa024407289b90756055a041c011007a24ac72884010072414479484e1010608042bc8fb7010a04647be408582820e8a041c011007a24ac728803920a201ec825842509c2250c3c886e904a501ee01c9051007a01ec82690c91ca205bc03d904d007241446cd84291b360f14231803d2192394403d904d1de61b9c3e28083096e39fa041c03920a23d24794407b810600e401e89d318ce01ec2638085091641642ef4085a23a015400889410b9e124a041c3c301d2039c020cc6918d644d201cc03d18d231ac02080830072412c02a84cb078601ec49c8e7f01ce153c2f9890f2262162c44040399b36020c728857f0aea3edc8298199010a413c1d380c5007202a47be807908b2066402d80110e561ca490d8c4720320ab416d80c1259640ea054c15f026d0216020851b0ef5020e008803d1b3631a46358095125617dc0418fe903b20a64122903a8107004401e892b0a9e02546348c6b0df50106826803d0afe15ec2ba8fb720a6020c82580552192132c728851b0a4a3ca427281a91cfe0fd48a08e7b17ca00b42d287cb083a3434437815700822592041c57f1f6e15d48298d9b01964134213803f00d606cc370403d807a412c0418e5102f63edc0b98f7d032606042a8815b002231a46358d9b007e032c0dc872d246601ac21583bf20a2124c23c81d8807b020c728817b1f6e05cc7be8193030201340ad801108ea03d46cd904d18d231ac06581b90e5a1cbc91980851fd200f412284292076414415281d8810b24fc23a8c6918d60a54145829f207640dc1008f088107038c7be8175038e3edc6cd80a9209601546348c6b0106414426581d908e616941fa408380f203140ad8011010a03d482684291de61b8c373921b0e5e06e4382819720a6412453f8187206e020c81d40f593a6319c4a080990925021601c80c518d231ac22b8473010a448c37890530e5e1c12071c1c71f6e366c01c80c50152412c02a815b00220e8c396872b2466478490d8ef3010a115c071905108524134249911d0b9e2502071c4cb0aea39fc82983c31e52413407180f4815302a40628d9a815302a48288f29008a056c008857f1f6e065460c87ff0e56486c0428457092620940aa903a81533ca405484d909c24134022815b02da0214378872f1832071c7db416d88b20632054c04502b605b43c786f101520214826845708b223bc827416d82b644dc397811b18323df40b68fb681530eec212804518d23b44209840f1de2414c2d680a9090e413c2bc90551f6e30643ff872d0e5609c48f0921b11f2046c042903b1efa115c13a8269206d06a623a8e5108c6413c23f83c10352105c2d680878bba176c31a80868353366c062803908ae01543c5921b0c620214138815b02be114c7be8895017901ee03d805512720f0c1fb91950352049489885d10b9e37cc173903a80f701541e183f7127201ec0149131206e465489785d1024a2e5c2bb809103f906363bd904e82fb18d405e41438852050a0b7d04f1b363ca421484e10287050c779415584e209d413c903712ce3fa2061c2cf206d028663b8cb8810f16a405e404389e213b45c9404182be3df2008c0c318d231ac06d80d501b240ec7288fb71b3601bc01c805b02de4154008824500d63fa40e980a1120e18a4021904d19a601042d4818d2436177c81b86eb055e413c23f92a4808705bc82a80db1b36035472880110c5200e4061806b0142241c45f85bd0a3a1772008c16f20aa366c06c8fb701aa394406d903b018602d437086e32466486c00881d3014241440be8ec9042a010c31485bd0c35010e6cd805b007201bc66982010996015475182d5209240dc0438fe90086055422b815b02be45046208f7c810f10742d48457053609c404342159b3602842ba9050814310ac214904b01424132008cccf04b6413c008821484b705bc82a880f04b5004606c8fb703a6030c06d903b01aa39446cd817d1d921b9c39786e100b602cc00882b3055e412481b81b702b6057c7be80e5187905f6373872f02f9096e82686e10aea414c0d9c5c91e5105be0d99051042a036c81d82b51b36016c06a8e5100de03647db80c3091206643cc872902de3b240bec163036d05be06c8fb703320354728806f1b36122406d903b056a06cc828816f2096016c29c923304a6334c05e80af18d231ac0298f2904de136427684f10d8e078406e80350796096c0be426f98d231ac89784210ef60f342e0825ba09e0c74449827122f1094e7798d9a836705bc82580db20760ad46cd805b01aa394401c806f01b23edc061842b2226) (ReplayFast.packedGroup 6 0x17b43338077018a006c00b800f2245006e24585d50132006c01580870b9e3dac1f285750ae6026c105814f1171026e33383bf172e026c45c40c5816e15c2043c087016e15c404380b9016e02bc00d802b091617b433385d50132038c2e78573045e07540c480c5029d038e01685ed0cce237c0718dae83ab242c4908607122901261628048836f173c01385ed1ad23a8424f812c810f18d404340c18bda1754333806d013206c469e8189080d021e2f685730aea122c01386670182021c0d8878702620c84530409b829e02440a281d6810f124424585d5018202642e781d5013611442b88087029e02442d0800f07fd021e2fd85ed12fe175406085710922122c2b980990b9e075404d82810aea11443338af1158606440db808705a21dd43c381d70baa173c1298321170e308439a823084a70a2c8d981eb85f22dba0ebc5d503ad06de2e785d50bda099c00781d716e1021e24585fb0baa03042e78af103222b0c2ba816b010d064614a817a82d715cc4bf85710aee17b42e7848b0baa12440ea82810cce0ebc3c382d71d1a0c7c73840c18baa03041b3802723d1031e13391792261021e043860c818317b42ea85730aea173c248848b08a2009c3338099018209c45388189017e06440d8856d0f0e10840b581d106a604b448982550b52133c0db8c1b06c235446908d731022276c40a80c709063a2a0dbcaf114ee06dc56941d198aa08bc49e8254836f2c841a98ac308123a9409685a901de133c5438813053a14147c882b082d71084418828902d506262b880170f0e266c6b840c18bda175404c85730aea173c248848b08a2199c06080bf0ae235a40a9818905a20b2c3c389ad11b5062604d818907321acc69e878683130c040db40c18bda124424585d5013215cc2ba85cf0cce030464981af0ada1e1c2108399135a07f4539816b829e07aa090ca91169e0a5c50e4027891615f409085cf0baa17b424886350c52009c1aa81451206111404881c5040a0a040c48d7b075e2cea013c1d10af215fc09085a90b9e17542f68667004e05ac007825318ba06348bc9131188618340918dfd09ae256c134c99f0ab620e2129c6670bda0744090802702d6003c892857f0baa071c0ebc6350b5216842e7866707320c7c18d8c430c1a10848988a81088a02441d78b3482d715e409085ed0cce01f4275844f07a62f64444853f00620e541408f00804f07443338a71004e05aa0e8c5d50242026448d402782420814275844f03ae309c013416b8cce17b400791250162005c2e784210cce29c409082050af215fc2d485d5038a235c59e860d0246135c12981ef057a05ac35f8a7b11520dc4509416b83de14243d1881922da1ebc35f850914162d5460681d124c22812090c5d5050a05ac1aa877d038e04840bd85cf15e207142f6848b0af215f413488d7052b2bfc10e8af71c2a0c62142c57d0afe17b40b582810b9e0a14133d131223a099a142c16b024215e4142829506be13e41d7833c852b05ac09088b90b9e2a8c14281cb038a0304306828b05a2021a145d0c3217e10a46e2428582d604840e281c70b9e17b41cd857d050246cc315835f17062da42378bc11d5e10442d5848b1b4e1852140c69f031909be2c485e50b61099e1e785aa84b719dc33e8b6282d717b42458269038e053c2be85790afe07140da866704b6099c70281cd0a7a29c424a816b158909a66b0844e84cf199c2f681c704b618b489281c5091615e42be814f0afe460c3a181530f0229c41bc8031226a13e430a425b8916053c2e781c7004e094e1298812804f15f42bc848b004e346429f425389162bfc57b857915e215fc2c4860715be385410a85e3164e1fe451b8dff08ee30e210acaf715be2b4c2958ab48403428480a82451ba107f61198c63135905b64b1896512c205b436141d383a608ec1bd826702a107ae0ce8ad283732c044d4895f01022c1c2f681b9124627fa0e9c16d1d4906e600e803114422402027c04d009e012a0dbc3a9011506ce333844283530d044e681f31429064e32683790d6506363358fb0830f01fc6754181820a2c141ca81c70aa238b4142417b828a28da0bac6c1142102960c58bb901aa02920b7d12d0d0105b64b2840912bd05560aa806502d9057e1aa812e826f057c0aa806506aa05b41998a39021a2fcc51c819f06aa31c42e985d519f62e7433c8d05026d05b682d82411bb1057e0aa83550a021df437280651511055e1c683a1059105560328155058e2a220aac355168a0ed2032c35500ca240c0aa9259100e0b1400f802b00663b1c1c9874a82ab05540f1835500ca240c0a0850117e237620aac1e306aa019448181410a0209245f890a480cb0d5403281570492091c0aa900680cb0194264415786aa36fc1218d9102ab01942224141875e26f43be413794ca2fdc7988cfb0812141421841199ba208fc85040f59dc23742074c1f512f5039e6ad8f71047e3dca062c02b041615dc04888b88107223452240118022020c7db40c386fe348a052c47905ca2ea204ac459014900460da801102550216293912c810715fc008812e80f711c42a683f48083149c88d403d819e06da008c0111e5100e632a8cb08023004407480e70062020c020904c802301ec825803920a200442158d9a80230464008857920a500460618f7d0072414426f840b0e26))))) (q (q (q (ReplayFast.packedGroup 6 0x154022823b0ac618d40e985810a060f5c24a814d0c2e12f43d987a7133e118455a405f8cba003c25884a5091624042f685ab00a2015461080270a8a199c25985d5008a006c5ec8a7104ca08ec0a880bf25963dfa024c00f094a011433385ed17b2151434e848b00be012437d86b880bf0c9425040498916003c00d80450baa017c2d484b119d2198434e86670956194c29b84a50966173c578804900d601e410388890c5218d40b68087012e029c04a8e7d1d0216bc72a40979db234d411f8eca810f021c04b8edb1d9a08fc69b4097814e02547368e57047e347204acb250102280a043cb3f07ba083a035c5450aea150202fc4a5096212cc32e88c9040e22240dc40498b521984013800f0a8a1a7433384ab0ca614dc25284b1096619742e7801b0baa2bc4022848b0b02158c0608207111206e45db816c80871984013800f0a8a1a7433384ab0ca614dc25284b1096619742e7801b0baa2bc4022848b0bda124402185810ad6158c3e480b900d6101c02485a91112127c04381b8809319742f685ab001e12c4252848b120201542e78c210462011425980490922151401380430b0215ac3e480b900d6101c00d85d518c6017a035c5ed040e308409d90c90b55010e24585cf001e12940248c63096233a425980450a8a199c2ba8541008629c440f81d08087003c24585cf094a01242f685d50cba318c258801b008a101c0218c21120208c402f80550b55017e88b899f23620472021c48b008a173c203801b0baa003c2a284a50aea142c25586610d3a199c32985370cba16a444482690371006e08a868f0cce17b40078bd90086006c37a801716421afc3478b090c71006e245814f0b42006c021800f0a8a009c048805f0a1616042818145029e1ae42e7868f0d3a18e41ff895a80bf122c007814f0d72006c2e780430ad2256a021c00f094a089400dc48b0b52053a007c0450086031c2ea805f001e34ec31c400f801e100400d8dfd0916010c0a78205008a173c063886080bf006c021800f018e175420086bf1bfa22a2022c5d50131010e2ea85cf001e010c245801b15e210040228b1f081237f45ae404595e210042c486071bfa0852021c5d5001e173c22f8401003637f201fc6770c0e09ba007c03f0b9e2ed406385d50916009c2f686670922108413391310062008404c8097001e010c098812d06460f62021c1d90086005c18d9178807f006c245803f08a218a4035403f8c5217542e7803f15e2031c00d848b004e13ac31a8095008a016c02f90af216642d403a88c5026602a4631904102fe090410e82bf0b52426c8ff86d523c2049c79e8b231db502a685a907b0bc202a202fc04500b6009c31a809509d6173c00d862300be3f747f08fe300ea04cc15a8245047e49c47d78fbb0fb220b46318fd31f821aec309405f89d600fc2ea801b0916017c70a90f480bf0114275848b0baa00fc2e781331c2a017c11f906480bf318c8468f090e5e0e9a022c0270c6a0254275803f0e6e031c2e785d50036122c2f686671af237ac6f68de71b7604cc15a8075118a02a42f08dad18c63a946d085a901c6017c6ee81d92342056c02240a9966e2dac5a683dd053a415c386850309f102560548d79019e36ea01fc01b004e025427586290c6a01ac01f80a9819a032c7e4406b80d6120424490f680d743d424190fa807f199c2458737029e13ac0bc8635012a016c2e7801b004e00fc0628fe120d242cc41690e5032e3a8c054403f8cce122c39b814f09d605e404a8027003616a4314863502d600fc03581331fc206547ae417980de01d40388e831f3e246c0e081790df501ae11f806b057e42d2099c0270332068c787406b80b61e6411f86e1048201ac84d86d5024e024476d8f3d066246aa062c0270916006c0a785a9012a13ac314863502d6016c2d081ef0e6e031c2e785d50bda199c0998c6318aa11144168745017e051404c891b0dae03141a1834706be198c2508781025a073c6c1819b03b20e6434882711fba38ec4498fc88267016c8328fbb208204cc835416b80b643ac87790a71fb243c4067813383320ad452680a98e520e9a04ac4eb0c6a36ec245814f1bce009c6bc80cf01c6006c6f585a91bba1cdc06385d50bda199c0ec8099008b066448d8d1d008a02540548d371aca014c192881a81c7009c6bc801b1bd606642d48ddd018e122c2c084910aa2213c68e8045012a02a469b8d6500a6206c1918130818f006c013809a818b39cc866835d1f9e4344840909b218a12040cc8c10818301dc4648bb71089026e2a68f80810f0bac0b6401b8aea1754060848b0362173c31080bf0036021c2ac86350ae6026c0a780910d7e16a462a8d9706a6133c584409b81362bc2060c01b0ae1026e57b8adf15a6328455a401b8916114400d809b0b9e175404380270bda199c24885750ae6026431a80c12246038c2d48c43018a307c31485d50bda2c840638cd5036e0d9a071c0870036026c24584510baa02642f686670c5212442b986350182448c2ba80e302662c841cc820106ce281c0db41338916173c2ea814f15e2021c3148635032208042f6857301c616ac00d848b08a2173c3338629092218d406091230ada15d4190816b170e2f94315823081c715d40fb40c5863e0c94099409b892217542b682e30132122c2f686670ae6062200dc48b08a2) (q (ReplayFast.packedGroup 6 0x1d41228d1e80770e5c0058ab1051a0a1c038806f0076389c7108093106208dc7114093872e002c558828d0c4a045201dc00b0cca3a7401d814b08a100ee01d80898a761e2201dc8af11b226aa005c07500de01cc34e843d00162f140b58bce801710f4642869d01264b0c0618e1c800301d40378073000210f492e9256800319940448c07072a041401d8e9911460524292809f08f20e540ad806f0016000204fcd7b04da0bf4196400b8dae11ac005403b81120e5401d85510cca0efc87c403b811204141ca8ba48017027c005806f00e63454733803b1cc10416082808990ca149408a806f00e60e440c281b1109a0224441887f110e14140bb85d111160f8466540898f12156403780730d9a1dc43b987bb0db2117444f88a3112e226c04486d28363319c1aa884d00e201cc3de887c82ef0e4443f888700e201bc453842108123a140bb8fa082d723640b541658c5a10f208ac27b156103fe2df846c81c70bec2c940e1828a1a4c31d8637194902e62a680b9002e002428982c3183e396c38e81bb069502e605c8c1f08c6002405c801703760d6205ccc9b183e13344e58c310012005c33487111d2102be1e189c88117005c1ac834b1c1d014620c85da803b4abc1554009803a0024057801709463b7428b8b671c32014420c808b0d46350c61184cf231211d464b408b9dba106434684a30cd2078463b8007080a134a028cedd0cd206f489886a31e6d0076028801d0a2e4584057868d002e128c3348b8b099e042c35686a30cea2cc407181e91605014600e8edd0a2e0024057801709461be479d816107860594581803522621ab4160805101160aac3a9812c803b145c25185f709761adc1f780170cea0024057868d0946132c27e8969078644c41fc801d1a86308c15182cd0362275a00ec4a30cd200743234009815e00243c6851703ed002628b86a30cae002434e869f0bea02bc0a28017094634fc267871d00da1c6c7ff834512d2350c0d88ced2312244c40180ff04c207fc5bc40af86060be432d80170fae02bc05c8e9b01c22f22014c4af060a0514476871b0b950076018801d005200bc34680fb1606088c8a084c3051604542578305005e051462981b285170074014802f051600245104223805e00a40188b03003a1a340f78223022b049c468868d1e1a12bc1828031003a00a401784c31ad2421c0fb8bd3110a0452111c223052906ce0d98b76852b23b434692531e19088e1828029006212bc00e814519ba199c38d81b304450a2e33383d10b46182a144cbe117c61aca142ca490ce62d8a141c4e51ead09be6f19063047e42b2134c1e309920a8a133cc8110f5045608a8d431722308a132c75103ca385c390425b89561e02129c5a717620832103c1f907c60c4c3b087630fca1bf2074c20701d2283a103c1f9040d08ee33f87db14a216d424a8c5a83830d5c0e041cd839a3cea117c9db108210ac214905c844b10a4808421596b6294c5a58b1d092e14141ab8972841f25b40788b4a841714141f0843082df19647fd8bc68007000c6114019820220841db801907da17cc0858bbd02dd081e0f989ba8403229475b8b7a83cf039c6af82371ab9075e0eb823d048235220ebcd4704923c9a0eac393040a0c9a0e9c1d31b72090481f41d3847a202a0e8c5c50889073e5068cb0839b00bc0148d010985070617988ac837316146d281f9194906de1358010833703c40fc831710c61b7c3b14191828a0d5c514418d83f23a520c4ccfb17a22a5a0bcc5511c5d031e32580c6807b065c01e416d86ae0e220b5c69d1055053e319885e829b111432f40c58ca2031209ec58b03cd04ee0a285648267051478240879d56021a090c1451cf104760a28bac822b0f2c5428822821f1984379404d809a13da071c4ad128d031e32c8282818b1924723405780ae114a060c525026102a61d780a78d3a000c08740998d822a8204bcc7917aa1e8204ac5630701021e2a986c880d71a646da405f87be07e44848da480930d946644045875e21e2021c1f9161900fe79989c8804f1534707401b8a9e380a007c00f0a8a009c00d85690279006e2ea801b0b9e2bc4021803f1b56305201fc5d50916006c00785ed0b9e2bc42a2869d167a0114031818d156a2bfc913858904b6181c01f85b1103a1fb43d78c0d15a501162ea85cf00362bc459e848b008a003c333896f0a8a2c8402f8a71156a096c024883907ba2b4c60685050f66216c090405f96422ad441c881307ba267c0f98ad30a0a20ea024cb4d08ce27cc79a8a8a80872cf400d85d50b9e2bc46d480430baa006c57f40438baa489c0078545008a199c245804314e2247a021c5cf00361754578825b0b12181c2d887f1105e1fb43fb916d0e9a003c2a284210086011433385ed17b2122c013840712ba10dc29e85590d7a01246a08ce080930da41c6912913ee2c8455a898b116607cc4c7843904fe24bc71d40438b9e006c2ea8af1008a003c24584ab094a010c0b6895e8087010c2ea85cf00362bc400784ab009217b432e85ab00be12c4252848b1202014402a8c2119d2198401385450d3a199c3298537096601145ec823b0ac618a431a81d300d6073469c837705ad01ae00784ab0b9e006c2ea8af10cc2009c2a2869d0cce194c29b80430cba12c4252848b009224042f685ab00a2017c5ec84b31842) (ReplayFast.packedGroup 6 0xe4c0a2806503c60d540a08501013a015c00f81db013e0cd44c08c0500e20e4c1ca896a813f01940ed80710726007c1ca8355028a050404e809f022625ac3fd411380e20e4c03181c8813f02740a2806503c641e41218ff4813b01c40328063028a0d5492c8807003e00ac01981131d8d019604e80631f720454038809d07660d540a283af0efa35dc02980fb0436215c1c682fb0d3e19ac032868311ce198c29b84ab013d04561aa8071013a05141d7877d136e0e3434f866b00c604542d380230d65045603185d8813b015c1ad809d0213018c616409d80c60d540e7806301a2210c0318355013a0424173409d80ae075c19b8335013904261c98049040a17d4092877d160a0cbc3b583f28187187c57e409d9b3a092481e407181a2018c42140659862018e0618063021a0d5417f406380ae0d6c0328aa3158a018c032813b001e015c1ad8ae913462bda031c0c300ca003c02b835b15d22a8c56283e106aa01c4031809d093204246bb80ef18e62bda084cac509322ba455183e115fe19ec53582f7113a2bda038c0c300ca003c02b835b15d22a8c5628115133e353c3ef87e70eda1c9402b806506b6267c0618aff001e0d540c0895900e229ac17d8d770efa20d4077810905362ad489d80811c9901c60388056822b015c1ad8aff072a0e4c1c68959133e29ac0fa8d4f101a1f7c569876d00e3475c09a813907720272032c9a70d0a174c21083550186269c34a8145001e1954342815f0212045403286ef0c9e194c02485d3023a1ac41c9838d064a03041d781c523a605f411884c90066122c1fc8b49031201c43cd411d818619ac007814506aa09ac3f18aa707ea18d40e9411580ca174c54e8585134e1a1454b80c300922a5424b869502be03bc3dc848b152501960078a9b00ae003c2e98ae3043a269c3428acb0186012455e81450812141429280650842419a082ce0d11ba2152061c05701a2003c1ad814506aa27bc4fb89e513f219942e98c670cf627c44f5821d0b0a10247068de10fda1fcc4ba87e10f5e1b742f8828f13ce21544f485230aa623ac21083af13c20bdc1ce8cad067e136c871405780ae05145124057828a015c08280c313b1041602b8105028a047435f89dc80af041402b86bf02f5044e1c982e680e302742b8855d07d1015e1aa8c67028a32c429280490d0601c45238a4102261414032805714ca0552038c35518ce051408a84091455015e1aa8cb10caa1bbc0248525028a0e343ce877d00e204dc4db8131084a27040ab81d3035a015c11a841c822b0d546338145022628aa038c3551962195419481090a4a33443358501070a04c449b8bd90b4e01c2089c0490a4a051408980650a0a28a2089c35519621a0c63384210a4a0d540898249048e09048208fed045e18d42d481ce8227012429281451bd23684282823d047236ec6c6811301b6055a089c3af17ee3752082c14506aa04140908aff18ce14940248a4b148a141409b812e820b051406889de8093148c024810d0ca6195426886b117b5034608e80c386ae05141aa8a390a4a32c463386530cda1a0c51580d1028a0d5c5188a25081228bc061820b0321030e0a283571462030c51740d18baa2fca061cbc707ae0e943ef87db146637ea04fc66b0d3e0bec3be81ad03ba299a04ec145145a2b846ab8a99013a0d5c4f6835b15be0d542e9809f15b2195434283270baa2b241c98ad7081237844ca409d86b62b7c1aa809d1961027e1ad89a715bd02761ab89ed15c20d6c56f814506aa19543428683088a2b6404f8ad703aa175454c821d15922b741738603013a28fc45f9046813f0d6c56f8a990d062b642c286850caa07bc1aa809f06ae2b244f684091c1a37843f689950fc20e4c2cd832907c2043455d409f828a28b204ec2dd1329024e10e804303f23332035c06b1b7d02261c98365036d01d613a82791fed01ce0ca919d1d5901c6146829a80df0adc1f08970809f32ac1ba403b809e027201cc3431839002e345866b1556044c01a400180021afc45e40018002219403a8877007221340378073126607cc376400180ea21dc01c884d116e01c4037807306ca22f400087230e3e1b643b691d710fa18143be4001807601c403789fb00ea21dc45b836519621a0c453821d0caa22f401c800100de1e7419583af0016111472980d1018101d675e88b68077000441b4039811222dc000807100ea01bc04988ff108e00ec4748a4f0fa61c9c541816910e203bc1c9836500722f6a01dc8b701260004423808911fe0594038807500de153404588f1093a14c40b387d3036a1c9c0b480ef0075024e0388075013e1ff43e880c3149e14cc45b800102ca226c049889e81870224450409f916e01d4039809f11562db42f589110ba6229a04fc8ab116e01d403985eb0da5024e2a6808a811322f445585e7011222c403188648113024c04486cd10f9024e2f3807500e61dcc3fa8a6f0bd6229c45b80930ba62412049c5d1116d02261c788b7000205942f388b10a8a455a01dc54d0a423a2473b90c9223616042b186888003000445b400b873a21f2000c66500e201d4039855100020e5c0058ab100761bec14880891f0e05cc005839713aa0452044c00b0aa23824881403b8cca002c74e803b1c4a1b5c04484510dad00ee037807500760e5c0058ab1051a392c1438e6f00de))) (q (ReplayFast.packedGroup 6 0x264436813d0cce19a4657910502a9004e334866700264414436401380a604a4037806110da004c0658099027a30d42138c3f0cce19942ed85c5185d032e3148099084e122c06581990922016c0798cf5056a1224093824502422fa462c815b02c6213c5e540f38cce199404c8669111e03cc244848119fe11a411f8c8281e708fc07982b5055e320c07b8c9881e7066402d86670cd604840ad80f310dd032e0cc80cb00b604f46538629196e12240b381090e5e055a0b3c13d196e435c15d8c65190e03de2e28c628027004c09e8ca30cce19ac1228c5701e7234c28d912e802704a461d8199027a328c02d8cd70c521214673801323c2300427281271a4a2f9a037c06110da04f465986670cca08fc2ed8c7f0b8a05a2029c09901ee01bc079806110da059c26c813d17f632740d18629198e0ad4244805b027a32740668109226e1aa435586a7048a349411f8c510512014c00840f781e603dc030813d0cce19a402b8c9d197a0f0c3d5824518a1059e02b8cc280df19ac33386650cd201ba079c06110da03cc0b3816999e2199c3348099084e122c1fa8ce282cf330c0a286670cca19a44e9809919c6122c048888e827710a404c412b88560262079c0f317f6018443686670cd204ac09d8099084e122c1fa8c0081e721b409584e5027603ca0b2c23f151e31ea09dc6650cd219ac245809917861b0c4b840f38cce191432686650cd232fc4e98cbd091603cc48b412b90da0184333866909160fd404c86450c9a199433589a5197a109c48b8cbf01e72a3c1a7809080c31aa432286650cd6192c5d78b8100c22eac27d84df01e62df42c08123134a2e62030cbaf0a362e040958ba309ca0182095c66910da1994245866707ea2e7c48b857f171202642818401025605941aa870b02761a4a0b2c0090277469c219412b9732026433386650cd219ac0da812b024a0adc1f0813b173d01865d1848500c204f45ca886d0cce1994334848b0afe0fd45c48b9f03320eec3148bb3002647f420b85ad0bb5057e2c2886282af06641d34155827a2e542158ca2828326cc096405380a646b209fc3e1013104f631a886c8277015449c409982762a7462180990baa2dd204cc5ad01322a6c2c281410016015c09e854f05022e745528a25027e38f45d0413d954a2a6c0a08057001616b45498a25043a05545eb87df0fd21d9c3ed873d044e38041258a59027e1ad416c838d027a15341fa87d50ae609ba0aac0570016310c0fa80891319050654d8c4313ca06e43f7413f81320a0452c40999a0e2a842f8898d153e02646838aa11886002c09d85d515362a945128097153904f600580e28277310c68385d3154102664f28aa50d5a1abc62186a102762a6c599809882772a9409d8a930bde026209dc30d0276310c4bb80570d822a8454f813d1a1e0bcc3f7413d953e161c22b85950d5a310c1eb87d51c1e147c54b85d3177a38f42958a9882772a943578c430d421ab48ab80988273083c10a412590ba003c55e8139158a04940fc813713d1049609c8ac5027628a400488190fc2003c55e812517ae2afa09dc139158a0cc40484139952a003c55e81250272015c75e8abf1452087404489e903f219fc13885850c4622640498043158e01a439c87690fda092c0708c8f056a0e7c30780ac8273003c55e8991027227a447e8ac5024a2afc63c87e90eca24cc75e8a288273003c47e8ac513222af40928abf158e015c0fa8c790fbe1fa43b387db0e7a2a540058a29043a089c7068de10936092c52e8ab9080210a416c838d05f620d42c9851907ea280209bc00b012104962e9883881c3015c8ad403d832e0acc01e872f021100260a280090cde190c349400998521afc0708adb001e2bac0a280090a9a326c60f89a101de0f5c74b8e1113f1038635f8c29001e2bac347800b102607e40704001800246aa090c0010d21047600091a0822b00040d240138002004a089c0010d8d043e000883c821b00045fe41098002088207dc00123fd03160009270815b00043ac402995fa0b744d0400b80161494177400b80162a8c60d800b86be03ec0a280290c1a15fc09580fb028a00a4306857b0e36002c3358325077e3af4005832501f60514014860d0cd61c6c0ec85a70bbd002e07d82f9064e1abc056800b234a16ac2e780c4815b1a1c658400b81f600a40a282f9064e0e4c056877912d62e0c5b483490d621a9435785db0bbe18d42b0898914ae0ecc11485bb001611f4122886f111e371a07dc0fb00631a2c34380310bb503ee1af82f90cd60d341a783b301f61a7c1c6877d11e6076c53c40fb869a0d7c17c834f05a20ecc3358145234604ac38d810d00aa209c07d88f3027a00d4331810f196200c600785dc805300a41e783cd004200c4016803305f219ac0a2835f0e36182c323842080530d7c09f82f90cd6051489791310e3600a40f583b3021246042a48d77161e014c32e888503b60d3a084c109226244bc0a2871b03d60ecc33582f90b8e08ac2e591b70b1a04c2084d12f05f22c2a04fc3e303f2015c103863f0c8216744608d2880e31114134406390922524268405780ae0d6c084814506aa0194038806304d602763418cb080c701c41c9835500ca051404e823100ae0d6c03181e30282140411682d3013e2bec57f91b314d6267c5ef8af6813f17440e7409d80e2) (q (ReplayFast.packedGroup 6 0xd8c02f848f104a174c752819d165210a40498a3a80bf0ab44e98d510132015c10b8c1703c60b44126824b00ce01a4214902d1e3e405c0d0805f0df203ec118405f88c611d48138e49090601d4081405b87ae0264216805b1e4500161198005045a0f1c00f81ed07f5016e2bc903109ca010a00ac9d3013207e42ca85df002a35ac7d784291f66148488240158b2a177c31a83d7031a206400a873903f2000402d857f0af2122c02f903080b7274c04c850300b610a42bc848b2056017e1fa8b131631016e2818057049a085c0ce848b165500f66b58fab1f5e1a642148fb2802b00240484001813207e41ef859f0fce1e5c000843500ae1fa439e824f049a085c16c845700e6058c2dc8042800307e404c845707be015c2ca803d00021a64807851f07e900062ca81f901320f7c2cf81090fd2015c01e80150e7a092c10b80690bbe18d4314900b1ffa0afc2438127025208044048f19032a017c0004015847e00f40fc809907be015c084806900b6165400a900f1fd61a642ed85df0b5a16fc31181270252409475f8fad1e3a0ad4243819501be044c062800109c6139c3ec82f3113a184200ac03d08ae16541fa80150a3e176a00ac59508ae0fd401e851f007a165422b83f5098a08fc0fc809907be167c3f4876500ae042403480150bbe18a418b830f00be0bc40568ff3056a121c00881291f4e3c540ca8000815b16ec2e1806e807b0264084842900d2016c0fc845707be167c3f3879700e6058c3d480570b2a03344128795200e404c37c80ff239640cc697901b090e061c2d681990bbe188c08a90310af23ecc0cb803d08c202b20ccc5ad013210a402d85d30dd640bc79181a1149a2aa439491fd08f640c42bc83a71f65061e2ca8186821302640fc845707be167c3f3879700e6058c3f4876500ae165480e9011085a1be441290031d4a04240c3c5db06c608c2084c5ad0a061be402b9011013201a402d82d91d4a16fc8e5902d202e03ec2ef8623022a40ac2bc9171062d03ee15a83f5096e1a3c2e986eb204e3c7c24181a101f604243e1872f0a1e137c81585790e023eba0b1c099080210844e98163085d01ce0fc809907be167c3f387970b2a01cc2008199002a10ba039c09903f20f7c22b859500e6069400b85df0c5e18d40c382aa8333115c04c8401034610bc0b188f707e9058e41285c503324002039c4d903f202641ef830d0b2a083402b81ad201e362c0668069024e04a475f8fad1e3a33ac0b18072835b16540fc830d041a026422b83df034a0fd40fc809907be167c3f387a91dba4584048805f127611844c141a580ae069440083f5201d069604c8699019a009c1fa41a38132015c2009131223a10bc1e7900f0bb6176431a8707200207940ccc23f1fd505f61128d86819b03346c5417b83da33ba066d01d0852408204bcd630a52377a04ac2451fdd022606689c88087015c0c0809515a205ec565804313d6002c2e98ad514562b340448993012e2b3a044c09515a2060402189eb001628ac2e98acd043a0222021c09515a205ec0be80428323274c80041858a3e452c557417b82f606068998ad282fb2b542e986bf15a5010e56581f900ae2b340be8ad320de0bcc5158009008620620becacd159607e402b817d00a2060402b80ef17760494078894d038e3af47de8a2b19f61d7452f417d959a2b2c0be81250a3e061407782e9092a40e422a8a2a830b2b2c0fc80570303286c566417d959a126481c8ebd145505ee2ea855e812b1b0456a40138026025201fc013007d03b600980ec82ef004c27a417380262352050c013014105ae009841482d3004c5ec41678026141a0b2c0130891056e00989448163004c058415780262c3a0aac0131c05054e00985368293004c3f1413d80263cca090c01318b904760098702821f004c53841058026087a07bc013143103ce0099174800b004c00240dd802607a2067c013077d033600988f28197004c0f0409d80261aca037c0130cc501860078c3080bb004c0a4405387be0262028c05100a627b456f8ebd145a356400785d315ae06e456c401b8026006a029c8e10092049404c805306ca01746338ac9020a027456c405d801628b2029cad7001e3562028c6bf15c1004e009805100a5004e030809900a610ac281801310da199c334857909160fd40aa805d225e2a3c019812d026231bc4e2823718ad0176030809900a610ac333866910da122c1fa8c01002615e461d81550c52339c15a80cd0a06191426c856904ba336c241823f021e0914637833103a2315a029cb8100c2026443686670cca19a40378b9f00a6122c321888e80a704f45ca886d00c2140c3148bb3056a0174009864509b215e4860856909162e2412e80cf032a2e9c24181131d4e047406e8053170901be43686670cd24412030c06f00c22eaa037c013027a01bc2ba8cae80df21b424580cd0026014402d886d0c8a15e42ba8165188a18a426c8d0318120ad40ca90c10ad2097467c84831d4e044c0908c2501ba014e0ad815280a3014404c86670cd20fd402980618aea004a028c48b10d9004e43686670cd2018404c801300a24414029cc4f085610a466b405180a6004c04c806110da199c334848b07ea0144215806f151e08fc637406f8c8a192c27d405182ca004c03786670cca0142037c6450c9613ec89740538026) (ReplayFast.packedGroup 6 0x373486381a1219d01360be80fe8097024c0d6403b82fa024c0534039a516060a013cc31007600e409280ab1026012c06f80270302125c33c800f197601343d68ee30b0e489a026c027030200f48a1404b824a01840268043092e032401c88130076003c65d805903f6040c49380b9098100ee41c800f027e32ea01cc0391072122c06b80270302018405580df244e19e40078cbb0be2012c101803b02c5012e33c8169007700f41b640398916016c055800f1976049406b80c912de0f8c04081f5004e060433c8497009e00ec1c682fb244e04342c3837501de1f7c0258d770da2355401c892907fa067c72a83391c35013e0fa808101be489c12b804e80b702ac007883919761544088839502120cc46fa80c901ae07d406f83e3244e0bdc02d41118bae067a084c69f16e20162053c0a700cd03fe607818c80db195c2e985d10d061bac03691c513861732033c44f03190186618806102d2043a030c111026a489c618810900c232ec1c7869f00ce1404128801b01ae161c64581130ffa3a4407f8dca80cf044409a80611976489c618806702ce040c00d802701fe20e406b8d2922aa443a0b3cc31071e1a7c7484111986204241c7838704a20e141788f2f00c232ec91385870d3e044c00d8e91022203fc06b843f0bd1056e0b381870ede02b2071c43f037900e61c6803901c501366188027822606e2004c027009a002208dc9c9099d03960d38f82809b003c02640a781ca113c607408b8762029a026cc31004f326c0c5815b009a1534013815501160ebc00140759b66345c09d8074809b01240c5820d01fa128c67e86850a2a12dc26c8c67183e153471f804d1bfe048c0f8818709fa0b9c7c192530f2a202407d87bf0f86473439689f501ce046c1d18e128317174425186850a2a153458a83eb1cb9056e22a806108aa00266188009197501f603e818c80b3056c6ba80588307065c2c0415b997630c4033815b0aaa044c45440598aa2019c1c880590296060c2fc818b0cc206342278021175231d20c5c14b0aa20e441c2913b14120b3400f8ba90316070c3c2405981ae016465d811303010166913843f1976019c02c81d111ca1f343ee81d50a06077c40941d5997607ec02988cc83a7024c0c68b65178d074603380c883071a7c1c88183013906f6034860114fa2ce20dcc00f197506de0b380ac83671af42f0827c83271a7c0be8193031906c62c380c903ea035c703896e835b05f4056407f80fe32ea0d2c0ef0347024c0be84d0813310b404c41a1884e02620ccc4250131065e2938570832b149c25a40518a8201420c6c54300a1061e2b480508297052c02841838a9601420bec54700a105a62a2805082cf12ac02841638d3a0142076c5a901d9052602b8566814b1abc05241458baa1be2070c67f01c100662908018826f015c16f4005878e0012052c6ad0149028602b86da800f001c050404d809a101a068c0d110c504be02b873a80271a7c009411580ae21aa07cc0571d3d019603280f880eb045403a8e6304e639b203ac07504ed04a62048098824f032c06641159fee392413a9002822730c4004c0090226489c46687e70f52049c028848b0229049e2458351086e044c0049227119a1f9c3d4845b01ad044e04c83d707c234b205cc59d0f6e18fc18a4009986207bc0fa80c9001201fe0fc8812801317c400b816900a202e441c849901320f849138c7301de1d3c196804b02920bf406b80091bae01fc36541098c6a04242f88121071e043c170801b06fa2472084c6350be20e3c0b4800f19761a7c748801b0ebe09440848112822b2ce406b4113a44e32243ef87eb0012295201bc037025d00260048e1482230024142410d80121d5a084c009122d040e00491b081ff00246a540fb8012143a06fc00914d5035e0048ab4819300244cf40ab80122bfa049c4a500a102460f182311c2e0092047c99905ba2bba00ac19d16ad0026004800f1851002641980c90156024400488190fc2005406f886e802b035c04980150be2023a06bc091001220643f080ab0222026200ac09301ae19640c1801481af024409b8015019203ec437810701ae005406480fb10de002440c87e11f960f5c64481f913e5035e055800910321f8406b40fb8156002440c87e101bf07bc06bc0530b3d03364d88210802b0244614868f1072002440c87e1002a07bc3e780ab819229d200ac00910321ebc04c80150156014200ac093019221bc1cb801481931a3c6ba40ab815623f2062cc7716a102b629e80508127024c05681fb22fd02b609b8804812704dc0488009103245b43f081450d1e166431f89b480e7296c55b406987ba0262033c551021e30c202dc8e306dd00f62828098802b17c40b34005898e15ba000c9d3013207e402b8015007a15fc02b81f90132274c00a803d07ae06343c9805b02fa16540fc8099002a015c4e9803d02460d8c34b8001081a274c38b800500bf06740214001802a0d8c02b81f90132274c01e81230b2a00041eb818d0f26016c0e687390e2e0ab403d805f00ce11cc2318475013a01cc03484291d4a3b0478f8fed204e4aa431a840301ae40b480b8ff709060cec297407380ae093c2178d2b1a8a363c68884e101be11fc064810d1d4e06846ad8d8902e20ddc78040678b2a07e404c800107ae063439c80150f26015c4e9803d00b6)))) (q (q (ReplayFast.packedGroup 6 0x9407f80ba81bb040c08240bb805e007c0068109022d011605c8033003e0fe405d80d501b60014350802b005e086c09380f701e60374065804504aa27d40bd40bb800a1ab435080b90236049c05a8033225e036c06a8e3909e605dc0b585f880eb049c0828103136d001600280258206007605c811b0175001607f80d901c600cc002912f026213cc004802f003e00340b18116800b038c05c812701b2007400280ff001a041200ec0e3024e0364059802f003e036c06a8025003a1ac400b83970726041400681170306024a012c0d501b6038c05c80b5136e03240128f31130207d403a810102f73a943ca813b0332362a03ac1e30bfe01d2012c9b70cc200ac017801f0436046c05a803317de05ec0f183831636009435885631c7105f60a8879502bb06640958dba82a336e4853813b2155038e015802f003e086c08d8127016a00cc4db8c2301e6038c30e817c823b06740c440e3801200cc00f802b005e086c09389b7184601bc18380cb01ba21e405c811b01b202cc05a80e311b6054408b8b4705ce061c20389f502ba028c6de81c881c700cc00f802b005e086c09389b7184601bc05c887905e2046c00484fb0ab205841aa811d0d62005c246815b10ba210c0e4885101c632a455640078b52001a0c6c0ff020e017a036cbf7027e3cc2013c06d004d06160c2802680d701ac013418b8356009a060c0c1004d061e4678026830307b4013417f9faa009a0bec853004d05ee473802682eb319c01341638f12009a0b0cc71004d055e34b8026828b1a1401341278d06009a08dc5d3004d044634c8026820b1a6c013410386c6009a080c0ff041903b62d4910c80f3009c2e88b4080c71534049811b034500ee01385230a9a0e3c2fa81010f4a018c00f81ff00f100d601d8035009b0134013854d0a3e176400486c50032016a026c0270076176428f854d009a044432990591bf10136013854d0a3e002404d810d0bb21a7c34b812309ae0fb407683db1eb208cc0ce8ad48077059c01385d1001203fc01d81a9041a00a417381451b0a04ec0958191200500ee34f8035071e00ea025c0270a9a13440f6812c8077009c2a68683001204441ac810300b500d6013816302fa024c02c8161006a00ec0b381a3099e32d407f80fd009a055c3418591024e04141f383c5009606340098913104a09520abc02702c200d401d817d009a0e3c0b191570bb1050e01980ae809b05f40498161006a00ec0b381a3099e03f402684631395035e06e815704a902be18382630e4100ee013852302fa024c02c806302fa024c26783eb20b232d40d185f503fe00ec03cc38f1cc900d6013817d012601640b180790baa00a417385230346133c65a80fd07d600d40a180270a46002402b80d7015d050e00489d281af035c6df8dbb1a92138456a40d7804e035c09d85a90d2e03cc3ca40d7804e16a434b80f302fd02be0138db50ba2427c086813b213501e601380ff02c2059c0be8093099e07340d1800902ea33644e486f9015e272c1e4804d135e01e402581630af2050c098407981ae01e20bac0ff041a06a40b3817d0126133c00489d3091600a4173814502d3361409d900282cf148c0134161804e024c67e4145841a06a401482e7200d044e2928026821b153400488c318c1017e4fc88591086009c08680090226108475e854d0a3e17540a28bc70af2024c0c180390c6a02fc064823300be083408789fc828b009c0868ebd0baa1be41188009022610842a6851f0af203040a2818314c2271431a805e828b009c004810d022615e40608ebd102e175479d851f0346024c4e489cb079201340a1c027012618bc34b819300dd044e0138ebd0012153428f85810842050c2678cb51cee048c0a285d50c6a1be41088112828b17641ed8f590b5208cc05e4143804e002440b84210ca61a6c09184d701da050c1ed8f5902ea08cc0ce4143804e18d40a281138462017a086c0270ba2009c2e9810c82233324013410d804e03a434180090a46153465883db0212058437c89d30b2208b430e85cc8213009c291854d00123a245e3812300b6024a081c12302f503fe0138365009103a675e802681bf0bd41798a2281af0f6c11640cf80fa0eba05cc5d1004d012601380b9001601f402b8c6719f601242928cb117ee1a0c01e8e750842433a064c0c9019e375409590e2819f06640d08dd88193437c6e9813b21b902e60138c6719621a0c292800b00fa0ebc02b80ab9b8a430c09d812b217e230c85e40a985ba0962053c0571b8a4034122909680fb009c292807c8103009c2e98c71084101fe6da812b213101f6013838d05f60d94193807d0b4e009c1c683650d3e01fc367407d804e0d9403e807f8afa04c203ec0270d3e0e341b280cf039d01e610682e71d4a1e540ce886701d2401472081431b0901860138093031a41643758d0880b73cfc0c1405980f201f2013cc31001e30c40138d7500b201842a685f100b6002c054820280b7015c4098d7501ae32ec029805900c2016c06f405980fe032465d8d7501ae009c0048043015619e44b78081014e07d402992270b0e23340d888c70fd210dc3aa804b04fa1564128825700b230ac06f40a79aea035c06488131642009c2908cbb00a607ec6ba922703620694109407f8aaa009a02dc07f028d016646687df0fd220a43aa81b2809f) (q (ReplayFast.packedGroup 6 0x74064406982ce000c2bc810d02b1019608d803715c603fc032803713e20bcc0a48aec80cb2fcc01b811b146100de01b80e90b5a28ca02cc0e9146900de07f80370c0e27ca01bc0592072044c02c82f3092a00dc092854d09a2133c07783d721a61fa43b28022806f009408980590b0a125c02180370b5e08ec3ef806521a500de2c2813f0b2e1f9c3f487970f6a1d9401b84b90131011e398804680cb002409f812480b3181c3018ae5001e2bd202bc05704cd014602b815e80230994008404f80ae066a006c00d0021013602b8d1a80931354008404780ae263a022c05716fd00de02b8874806b015c795402f80ae21ea014c0571d2d009e02b8146804b055c008402380ae0c4200fc057062d005e02b830e8017048c00840038022000c091802e8007036408d84930022036408d8127004a008c00f82e502aa002c08183af0006027400b81728017002c49880cf0005007e0088c330172044400f80270052002c03e80cf00da42940958db6805308344fa900702563612013c01f186602e407f820d13ea086408d80d9004a008c2bc80b92012400422684730986274c802809d036e14a47b981a702e23e0a00fc11b004a02e433881010022046c0888079027e15e42de80291866036401185c50172049c09181c502c6009c01a84d9083213ec12d80850022040c07f81bb040200dc23a8473013a0e641b48045008e14a400f8e4f17f23c92023c0e7048a079a022c6f7012a368a01bc04704de025c294823f20bd00d64e98867007a00d2013c15b0ef6031c0564025802215e408884f90022046c2bc80b9022203fc01280ed004e30cc02180370ce200f44fa9029206213947914037962e119426e8868804f00440128471004e11cc04e80b9221604440e6811b01b211341eb810301fe15e4093839702aa04f4780830b00a20ebc0ca806f0b0600dc0ac8042806f028c0158bf71e6203c406840258022048c08180ff0af202e408881c70a9e00940aa83af0192062403680a300562fdc078894a804b004408d8579022230cc01280790ce2219c09f803d21da0a0c87940358aba43ca013c01102221d1c013873303321cda018c00f108500be0c08e76803f03fc4fa401980220b9c0b38019003a007c0178024803f004400c81670a9a002408180ff130a007c1b985a507d602e477a8005102e048c04e81a307321b04026400582ce1534004805b0926024c02c80051bdd007e07f89f501fe261400c801f005f1b04014401f803a059c1738169200d007600489d30022059c08180090ef606ec0ab854d099e19840a9401b82ce153426884a90346039409640199dea006400880ff00be07240818a3512661d843d3895715663a1c0844019802203fc02f8103146a00647cd8ae68023044c00d80111866015c00e8161084205fc024801f006200d4094808f001e122c106802f0df208c40ce403180ae00c484f403582c2010a00fc1610086015c00e81610842434486784df1e8d006e2bc80c0802305fc02b801d003e05840248421005e00440078635020a194c245807b07ea1be406680bc802300740b08421005e007c00885d90b520414329803505da3d64601801b20b202ac5608cfb007a045201ac01d02c2108401785d90b5202f400fc01d006a05fc01b807702c208c470b84450842007c0a18057008a426c80882451b9101160b08e75014d00de16284c90236034a01ac17f003a0532017c037009d00460b0804902660044660802f02fe0414093863509920bb417384ff0bb2300c2108179218622d450b8a65006a04e2008c02f009204cc00e816102fe0414264864f0ca2004431a840d1eb2053c17385d9058e061c425801b052606140418065007a33ea017c01d005e2bca018c13b1b6900be022803100d2012409985d9120e02f42d4807f006e0f6c0148bb5021a2a340174045809204cc01880810c5201aa018c049026601140078081020a00c42458231088a1be401b80f8808b01a41698049026605fc118803300ea42848988175008a426a03ac06905a205fc1188033184600a40a685d90b1e05e4864406980d201240998011043a05fc51c406b8022046407a85af1ea101a60bf8232808b04a40228b6080cf1b0457940458bfa2d7a01bc0371b9204ac8624037833204ec6e3402f82c2012401b8422805727f44fc402586aa05440ae804500d50016248801f005600bc0028a43004a00cc033854d00120c1c34f80d90166060c049806f02ae0302002c0050bb1019e24880050bb2036c0128033000a44c406c80b3016a00bc015801f1486019c2c780d500d216ac35686af1c72156403a8b8f112204d40a580ef030603a40a287c1046612540be852d0f9a1ec43ca8ea50ce20664718407580ce007c015802f148601a42d580250d5e01f405a811700ea00cc00f8141061101a601285a7024201d4019801f0056009418381dd005e02cc4bc8e390d3e036458d856300d2032a03ac0e9136d01a60ab813080cf12345f24025804a00c406e40458342062a012c025016603640198045001215340c1848d012630dc0334045801e02cc05a83ad0066001489880db091a1dac5f280c917ee2604039806901520542012c00509221762002c48d00ea001405c811b006600ac00f8025015e17e2012c0b90066007c1fc8127000a0414356811b01b238e402280eb014a) (ReplayFast.packedGroup 5 0x260748015039200240038015002f28e40b68afc802b00240028013801e2baa004c0090026003c0748bf280270014004800b81d228ba004c037000a16b40038331043a00241ce800b132e083453189f502da02445738ff30c4e0482005c007006e003c0058b2f02da162457a400b801e0722004c6c101c21da48b68933132e003c4ce4005800a03a4003800b01e2002449a8013000e07e4004801507c6009c50f862f0241005600a8009144d005624580138012016400486c1147100360748a388017001c47d800703f21fa43b2801e8013001c09f858503f2011a003c031108627cc08d89f1123200044f78125027e32243ef87db0b0e323c07489d8800b0494000c0050916001477a811302360434003854d021e007407480ff0012004c0da800b0396071473b8e890036198437c8231002a18a402f820d001a000200ac0e9180626fc1c5400180020052009c00702261534002810f01fe0074106811b021a03a4004809b104a18a400b80630072060c05f812d035e07f44e48013035205ea00bc0050c52044c2a6801d104a001c08d80e9004a1a7c019802d0042129c6e18231178e03bc1eb808905e2063400381130a9a001408780ff003a083408d810d01d2002401187610fca005c00a8013841a003603289f5001900162a6801d01fe001c00c85d902aa000c00288d30226153400e85d901fe006406280070096041c1c7859100060554012869f0012016c04d81651226074c0098254803b001c34f800f003238bc01d40179912434c01489ce800f03a4003400d9b2a40b409d9032800f00fc2a68167002e16042ac80ff005600340778007099e3bd424a80930146011400e811b14da1b04534401d807e005c00481670a9a03fc006801d000e133c0498183017e103408580b7129e3bd424a80ef00560ebc0b78a65046604740f78253003e02743b083990fca163c79885d900a240e4646848b00a628f200bc00b007e005c0018167021a002473a854d09ae3bd400c85d92192053404385a91eb23a9200bc009007e000c532800f1e62161407f802b1cea33ec33e848b00e6014c2cb87df0fd21f6c3b285b1006e037c0fc8016807f0ebc01f8049000612dc2a68167021a15e400581a309ae0ba4020806100aa439c87485291f3101860d38b5280ab03ec3df91cd00aa04ec8728f4f1dee3b9a02acddb1a9a3bdc699404981fe0ebc0b3800d003a001c064403f875e059c034806b025a001e0b383af0a9a05bc01280ff007e131c02a813d0b02001c77a825f009100fe007848b007d012677a854d009203f400480ff02ce001400c837300c203140c18df105da035a035c167075e))) (q (ReplayFast.packedGroup 4 0xb7413f81bf1f510026000800b0012049409f800703f2167c3f487650d82369400640098002002c0928005000e04fc0048aef1566000c0fc804f013e009c3e7895701de29a43f4855100b20e443b2802f031e124c046899c8013002c0008125027e0014003811b01d200240088a310162015c4cc40118002049409f8005000e013c4a9400b800a2b8c08d811e801303a4045400581d200240058005002228bc10e85ad072e17642f880710e3202c2008c0e90012002c1048011011638ba008c5510017004c004800b000e005c0008037001e0094089821d066204942d680190022186483a803d00861b04000812512ae2bd401a858904761d6a00cc001001e087433f81250d82255c06180f10381005e0008013001e002c0038dcf15fa028457c401380020014003800b024a254407880350ec21fc43b187b5000204945758037043a19fc009400b800a002c00780e916b100560748934802716cc2db863d097e066426040098012001c009801501d2005c49a816d12ad005e0008007002a04940748013002e07cc078801f0ec21fc433b80370d8228d4179821d165e04bc2db863d0342013200ac1c9002700140078997000200240748005001e049400380130cee00dc5178951043a24cc59780f10ec21d8c31e87f10f6a013425f81990b6d) (q (ReplayFast.packedGroup 2 0x49408d813f009e255c02e802714d100360018009000a122c57740038002002c092813f000e002c004862303f2167c3f487650bb2000c006800103f204946d2801f01de03c45ee8014801b000431185d90006002c00381f90b3e1fa43b28755026e002422b812505ce083400f80f1001a261c02e8924801b) (ReplayFast.packedGroup 1 0xff000a000400780b915de000405c800500cd0006003800b0012000c006800103f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39196 : (runProg 6 (evenMask 217) (s39196,get4 s39196 0) p39196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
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
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h32 h64 h68 h75 h76 h84 h96 h100 h103 h104 h112 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s39196 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3821,Z7514,(R u1 Z4 1)⟩,⟨Z899,Z5363,Z899,Z899⟩,⟨Z1765,(R Z6202 u75 75),Z1765,Z1765⟩,⟨Z2828,Z6890,Z2828,Z2828⟩⟩,⟨⟨Z267,Z4382,Z7645,Z267⟩,⟨Z1103,(R Z5565 u127 127),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z6440,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),Z7015,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z476,(R Z4648 u127 127),Z7850,Z476⟩,⟨(R u121 Z1274 121),(R Z5661 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2241 u75 75),Z6672,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3390,(R Z7182 u75 75),Z3390,Z3390⟩⟩,⟨⟨Z695,(R (R Z5209 u32 32) u96 96),Z695,Z695⟩,⟨Z1490,(R (R Z5962 u68 68) u75 75),Z1490,Z1490⟩,⟨(R (R u112 Z2503 112) u128 128),(R Z6793 u68 68),(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3611,Z7325,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3864,Z7542,(R u65 Z23 65)⟩,⟨Z932,(R Z5427 u117 117),Z932,Z932⟩,⟨(R (R Z1816 u100 100) u103 103),Z6268,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6918,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4439 u32 32) u96 96),Z7696,(R u7 Z304 7)⟩,⟨Z1123,(R (R (R Z5595 u32 32) u96 96) u100 100),Z1123,Z1123⟩,⟨(R u57 Z2102 57),Z6500,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3197 126),Z7061,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z519,(R Z4732 u127 127),Z519,Z519⟩,⟨Z1326,(R (R Z5706 u100 100) u127 127),Z1326,Z1326⟩,⟨(R u112 (R u76 Z2281 76) 112),(R Z6727 u68 68),(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3454,(R Z7209 u75 75),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1574 u32 32),(R Z6000 u68 68),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u116 Z2590 116),(R Z6811 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3671,Z7379,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4111,Z7581,(R u1 Z40 1)⟩,⟨(R u20 Z978 20),Z5468,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1885,Z6324,Z1885,Z1885⟩,⟨(R u57 Z2947 57),Z6948,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4470 u100 100),Z7735,(R (R u71 Z333 71) u103 103)⟩,⟨(R u7 Z1149 7),(R (R (R Z5613 u32 32) u96 96) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6556,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7088,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z621,(R Z4975 u117 117),Z621,Z621⟩,⟨Z1368,(R Z5760 u127 127),Z1368,Z1368⟩,⟨Z2345,(R (R Z6748 u68 68) u75 75),Z2345,Z2345⟩,⟨Z3519,(R Z7244 u75 75),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z785 76),Z5287,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1672 1),Z6048,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2647 116),(R Z6836 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3726,Z7427,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4251 u127 127),Z7608,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1050,(R (R Z5513 u32 32) u96 96),Z1050,Z1050⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6400,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6974,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4575 u117 117),Z7773,(R u1 Z392 1)⟩,⟨Z1212,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1212,Z1212⟩,⟨Z2198,Z6616,Z2198,Z2198⟩,⟨Z3351,Z7130,Z3351,Z3351⟩⟩,⟨⟨Z657,Z5010,Z657,Z657⟩,⟨Z1424,(R Z5815 u127 127),Z1424,Z1424⟩,⟨(R Z2423 u48 48),(R Z6769 u68 68),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3568,(R Z7287 u75 75),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5327 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,Z6130,Z1726,Z1726⟩,⟨Z2735,(R Z6859 u68 68),Z2735,Z2735⟩,⟨Z3776,Z7471,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,Z7519,(R u1 Z11 1)⟩,⟨Z910,(R Z5378 u117 117),Z910,Z910⟩,⟨Z1773,(R Z6218 u75 75),Z1773,Z1773⟩,⟨Z2837,Z6894,Z2837,Z2837⟩⟩,⟨⟨Z271,Z4392,Z7661,Z271⟩,⟨Z1107,(R Z5580 u127 127),Z1107,Z1107⟩,⟨(R u7 Z1997 7),Z6452,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3058 121),Z7024,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4702,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1280 121),(R (R Z5671 u100 100) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,(R Z6713 u68 68),Z2250,Z2250⟩,⟨Z3422,(R Z7191 u75 75),Z3422,Z3422⟩⟩,⟨⟨Z701,(R Z5231 u117 117),Z701,Z701⟩,⟨Z1498,(R Z5970 u68 68),Z1498,Z1498⟩,⟨(R u57 Z2518 57),(R Z6797 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,Z7339,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,Z7548,(R u65 Z28 65)⟩,⟨Z958,(R (R Z5433 u32 32) u96 96),Z958,Z958⟩,⟨Z1827,Z6284,Z1827,Z1827⟩,⟨(R u116 (R u104 Z2910 104) 116),Z6924,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4454 u32 32) u96 96) u117 117),Z7706,(R u7 Z315 7)⟩,⟨Z1127,(R (R Z5599 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u121 Z2119 121),Z6508,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3205 126),Z7068,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z591 76),Z4929,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1337,Z5720,Z1337,Z1337⟩,⟨Z2310,(R Z6733 u68 68),Z2310,Z2310⟩,⟨Z3469,(R Z7217 u75 75),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z739 71),(R Z5256 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1590,(R Z6008 u68 68),Z1590,Z1590⟩,⟨(R u116 Z2602 116),(R Z6818 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3677,Z7400,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4191,Z7588,(R u1 Z44 1)⟩,⟨(R u20 Z987 20),Z5479,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1895,Z6348,Z1895,Z1895⟩,⟨(R u121 Z2951 121),Z6952,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4508 u100 100),Z7745,(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R (R Z5617 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2173,Z6568,Z2173,Z2173⟩,⟨Z3319,Z7097,Z3319,Z3319⟩⟩,⟨⟨Z631,(R (R Z4980 u32 32) u96 96),Z631,Z631⟩,⟨(R Z1388 u75 75),Z5781,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u126 Z2382 126),(R (R Z6753 u68 68) u75 75),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3525,(R Z7251 u75 75),Z3525,Z3525⟩⟩,⟨⟨(R u112 Z799 112),Z5298,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u65 Z1695 65),Z6068,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,(R Z6841 u68 68),Z2658,Z2658⟩,⟨Z3733,Z7437,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4284,Z7615,(R u20 Z160 20)⟩,⟨(R Z1072 u117 117),(R (R Z5518 u32 32) u96 96),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1954 104),Z6410,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6983,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4587 u127 127),Z7791,(R u65 Z422 65)⟩,⟨(R Z1231 u84 84),(R (R Z5641 u32 32) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2210,Z6628,Z2210,Z2210⟩,⟨Z3359,Z7139,Z3359,Z3359⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5046 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1447,(R Z5831 u127 127),Z1447,Z1447⟩,⟨(R u112 Z2428 112),(R Z6775 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3574,Z7299,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5342 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,Z6142,Z1744,Z1744⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6865 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3783,Z7491,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,Z7524,(R u1 Z15 1)⟩,⟨(R Z914 u84 84),Z5387,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1788,Z6240,Z1788,Z1788⟩,⟨Z2848,Z6900,Z2848,Z2848⟩⟩,⟨⟨Z290,(R Z4418 u127 127),Z7672,Z290⟩,⟨Z1112,(R Z5586 u127 127),Z1112,Z1112⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6470,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u64 Z3090 64),(R Z7042 u75 75),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z484,(R Z4711 u117 117),Z484,Z484⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5685 u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6717 u68 68),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3428,(R Z7196 u75 75),Z3428,Z3428⟩⟩,⟨⟨Z705,(R (R Z5237 u32 32) u96 96),Z705,Z705⟩,⟨(R u126 Z1536 126),(R Z5980 u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2547 121),(R Z6802 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,Z7356,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3899,Z7561,(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R (R Z5438 u32 32) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1842 u52 52),Z6300,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2917 116),Z6931,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4459 u32 32) u96 96),Z7714,(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z6520,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),Z7075,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 (R (R Z597 u68 68) u75 75) 76),(R (R Z4939 u32 32) u96 96),(R u76 (R (R Z597 u68 68) u75 75) 76),(R u76 (R (R Z597 u68 68) u75 75) 76)⟩,⟨Z1341,Z5741,Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6738 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3500,(R Z7223 u75 75),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z751 71),(R Z5267 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6020 u68 68),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2634 u52 52),(R Z6825 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3710,Z7405,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4214,Z7593,(R u65 Z68 65)⟩,⟨Z1023,(R Z5498 u127 127),Z1023,Z1023⟩,⟨(R (R Z1921 u103 103) u117 117),Z6362,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u121 Z2955 121),Z6961,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4539 u117 117),Z7751,(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R (R Z5622 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2185,Z6588,Z2185,Z2185⟩,⟨Z3323,Z7103,Z3323,Z3323⟩⟩,⟨⟨Z646,(R (R Z4985 u32 32) u96 96),Z646,Z646⟩,⟨(R Z1392 u75 75),(R Z5792 u117 117),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R (R Z6757 u68 68) u75 75),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3531,(R Z7259 u75 75),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z817 1),Z5305,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z6092,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2694 116),(R Z6847 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3739,Z7450,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4311 u127 127),Z7622,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R (R Z5528 u100 100) u117 117),Z1076,Z1076⟩,⟨(R u104 Z1961 104),Z6420,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z3020 57),Z6988,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z459,(R Z4619 u127 127),Z7802,Z459⟩,⟨Z1235,(R (R Z5645 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2223,Z6642,Z2223,Z2223⟩,⟨Z3376,Z7152,Z3376,Z3376⟩⟩,⟨⟨Z681,(R (R Z5053 u117 117) u127 127),Z681,Z681⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5858 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z6782 u68 68),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3593,Z7307,Z3593,Z3593⟩⟩,⟨⟨(R u20 Z866 20),(R (R Z5347 u32 32) u96 96),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1757,(R Z6176 u75 75),Z1757,Z1757⟩,⟨(R u126 Z2813 126),(R Z6878 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3789,Z7497,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,Z7533,(R u65 Z19 65)⟩,⟨(R u20 Z919 20),(R Z5413 u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1805,Z6256,Z1805,Z1805⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6906 u75 75),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z296,(R (R Z4429 u32 32) u96 96),Z7689,Z296⟩,⟨Z1116,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1116,Z1116⟩,⟨(R u57 Z2089 57),Z6490,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z3117 116),(R Z7050 u75 75),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z514 u12 12),Z4722,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1316,(R (R Z5697 u100 100) u127 127),Z1316,Z1316⟩,⟨(R u112 Z2274 112),(R Z6721 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3445,(R Z7204 u75 75),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5242 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1547 u96 96),(R Z5990 u68 68),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6807 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3661,Z7366,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4078,Z7572,(R u1 Z36 1)⟩,⟨(R u20 Z972 20),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1874,Z6316,Z1874,Z1874⟩,⟨(R u57 Z2940 57),Z6938,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4464 u32 32) u96 96),Z7727,(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R (R Z5608 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2140,Z6532,Z2140,Z2140⟩,⟨(R u64 Z3221 64),Z7083,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z609,(R Z4962 u117 117),Z609,Z609⟩,⟨Z1355,(R (R Z5749 u117 117) u127 127),Z1355,Z1355⟩,⟨Z2334,(R Z6742 u68 68),Z2334,Z2334⟩,⟨Z3509,(R Z7234 u75 75),Z3509,Z3509⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5277,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1659,Z6032,Z1659,Z1659⟩,⟨(R u116 Z2642 116),(R Z6831 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3716,Z7415,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,Z4231,Z7599,Z88⟩,⟨Z1044,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1044,Z1044⟩,⟨Z1931,Z6374,Z1931,Z1931⟩,⟨(R u121 Z2959 121),Z6965,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4554,Z7763,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1182,(R (R Z5627 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2189,Z6604,Z2189,Z2189⟩,⟨Z3333,Z7120,Z3333,Z3333⟩⟩,⟨⟨Z651,(R (R Z4989 u32 32) u96 96),Z651,Z651⟩,⟨Z1398,Z5809,Z1398,Z1398⟩,⟨Z2401,(R Z6764 u68 68),Z2401,Z2401⟩,⟨Z3550,(R Z7269 u75 75),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5314 u32 32) u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1713,Z6112,Z1713,Z1713⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z6852 u68 68),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3756,Z7461,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4369 u32 32) u96 96),Z7634,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R Z5550 u127 127),Z1088,Z1088⟩,⟨(R u104 Z1966 104),Z6428,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3030 57),Z7003,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4636 u117 117),Z7827,(R u76 Z467 76)⟩,⟨(R u121 Z1265 121),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2237 u75 75),Z6658,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3384,Z7167,Z3384,Z3384⟩⟩,⟨⟨Z687,Z5198,Z687,Z687⟩,⟨Z1479,(R Z5954 u68 68),Z1479,Z1479⟩,⟨(R u112 (R u104 Z2489 104) 112),(R Z6786 u68 68),(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,⟨Z3606,Z7314,Z3606,Z3606⟩⟩,⟨⟨(R u20 Z879 20),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1761 u100 100),(R Z6192 u75 75),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2821 u117 117),Z6886,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3805,Z7506,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,Z7515,(R u1 Z5 1)⟩,⟨Z907,Z5371,Z907,Z907⟩,⟨Z1766,(R Z6204 u75 75),Z1766,Z1766⟩,⟨Z2830,Z6891,Z2830,Z2830⟩⟩,⟨⟨Z268,Z4383,Z7646,Z268⟩,⟨Z1104,(R Z5577 u117 117),Z1104,Z1104⟩,⟨(R u7 Z1993 7),Z6446,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z7016,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4679 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1276 121),(R (R Z5662 u100 100) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,Z6698,Z2242,Z2242⟩,⟨Z3412,(R Z7184 u75 75),Z3412,Z3412⟩⟩,⟨⟨Z696,Z5220,Z696,Z696⟩,⟨Z1495,(R (R Z5964 u68 68) u75 75),Z1495,Z1495⟩,⟨Z2507,(R Z6794 u68 68),Z2507,Z2507⟩,⟨Z3613,Z7326,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,Z7543,(R u65 Z25 65)⟩,⟨Z943,(R Z5430 u127 127),Z943,Z943⟩,⟨(R Z1817 u103 103),Z6272,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2878,Z6919,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4447 u32 32) u96 96),Z7699,(R u7 Z305 7)⟩,⟨Z1124,(R (R (R Z5596 u32 32) u96 96) u100 100),Z1124,Z1124⟩,⟨(R u121 Z2112 121),Z6502,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3198 126),Z7062,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4923,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1328,(R (R Z5707 u100 100) u127 127),Z1328,Z1328⟩,⟨(R u76 Z2284 76),(R Z6728 u68 68),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3455,(R Z7211 u75 75),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z723 7),(R Z5247 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1577 u32 32),(R Z6002 u68 68),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2596,(R Z6812 u68 68),Z2596,Z2596⟩,⟨Z3672,Z7384,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4114,Z7582,(R u1 Z41 1)⟩,⟨(R u20 Z981 20),Z5471,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1888,Z6328,Z1888,Z1888⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6949,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z334,(R Z4490 u100 100),Z7737,Z334⟩,⟨(R u71 Z1158 71),(R (R Z5614 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6558,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7089,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z623,Z4976,Z623,Z623⟩,⟨Z1369,Z5766,Z1369,Z1369⟩,⟨Z2346,(R (R Z6749 u68 68) u75 75),Z2346,Z2346⟩,⟨Z3521,(R Z7245 u75 75),Z3521,Z3521⟩⟩,⟨⟨(R u112 Z788 112),(R Z5288 u117 117),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u65 Z1689 65),Z6052,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2648 116),(R Z6838 u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3727,Z7428,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4252 u127 127),Z7609,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R (R Z5515 u32 32) u96 96),Z1054,Z1054⟩,⟨(R u104 Z1951 104),Z6404,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2964 121),Z6975,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4579,Z7778,(R u1 Z398 1)⟩,⟨Z1224,(R (R Z5638 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2204,Z6618,Z2204,Z2204⟩,⟨Z3352,Z7133,Z3352,Z3352⟩⟩,⟨⟨Z663,Z5019,Z663,Z663⟩,⟨(R u76 Z1430 76),(R Z5816 u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2425 u48 48),(R Z6771 u68 68),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3569,Z7293,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z849 65),(R Z5339 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,Z6132,Z1729,Z1729⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6860 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3778,Z7473,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,Z7521,(R u1 Z12 1)⟩,⟨(R Z911 u84 84),(R Z5381 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1776,(R Z6224 u75 75),Z1776,Z1776⟩,⟨Z2839,Z6895,Z2839,Z2839⟩⟩,⟨⟨Z272,Z4399,Z7663,Z272⟩,⟨Z1108,(R Z5582 u117 117),Z1108,Z1108⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6460,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u121 Z3059 121),Z7031,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4704,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1282,(R (R Z5676 u100 100) u117 117),Z1282,Z1282⟩,⟨Z2256,(R (R Z6714 u68 68) u75 75),Z2256,Z2256⟩,⟨Z3424,(R Z7193 u75 75),Z3424,Z3424⟩⟩,⟨⟨Z702,(R Z5234 u127 127),Z702,Z702⟩,⟨Z1499,(R Z5972 u68 68),Z1499,Z1499⟩,⟨(R u121 Z2535 121),(R Z6798 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,Z7347,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,Z7549,(R u65 Z29 65)⟩,⟨Z961,(R (R Z5434 u32 32) u96 96),Z961,Z961⟩,⟨Z1833,Z6292,Z1833,Z1833⟩,⟨(R u116 Z2911 116),Z6925,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4455 u32 32) u96 96) u117 117),Z7708,(R u7 Z316 7)⟩,⟨Z1128,(R (R Z5600 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u121 Z2121 121),Z6510,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3206 126),Z7069,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 (R (R Z593 u68 68) u75 75) 76),Z4931,(R u76 (R (R Z593 u68 68) u75 75) 76),(R u76 (R (R Z593 u68 68) u75 75) 76)⟩,⟨Z1338,Z5723,Z1338,Z1338⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6734 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3470,(R Z7219 u75 75),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5257 u100 100) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1591,(R Z6014 u68 68),Z1591,Z1591⟩,⟨Z2611,(R Z6819 u68 68),Z2611,Z2611⟩,⟨Z3679,Z7401,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4202 u32 32) u96 96),Z7589,(R u1 Z45 1)⟩,⟨(R (R u20 Z992 20) u52 52),(R Z5480 u127 127),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1897,Z6352,Z1897,Z1897⟩,⟨(R u121 Z2952 121),Z6953,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4514,Z7747,(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R (R Z5619 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z6572,Z2177,Z2177⟩,⟨Z3320,Z7099,Z3320,Z3320⟩⟩,⟨⟨Z635,(R (R Z4981 u32 32) u96 96),Z635,Z635⟩,⟨Z1389,(R Z5782 u127 127),Z1389,Z1389⟩,⟨(R u126 Z2384 126),(R (R Z6754 u68 68) u75 75),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3527,(R Z7253 u75 75),Z3527,Z3527⟩⟩,⟨⟨(R u112 (R u76 Z802 76) 112),Z5301,(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨(R u65 Z1698 65),Z6074,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,(R Z6842 u68 68),Z2659,Z2659⟩,⟨Z3735,Z7438,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4291,Z7617,(R Z163 u12 12)⟩,⟨(R Z1073 u117 117),(R (R Z5519 u32 32) u96 96),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1956,Z6412,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6984,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4590,Z7797,(R u65 Z431 65)⟩,⟨(R Z1232 u96 96),(R (R (R Z5642 u32 32) u96 96) u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2213,Z6632,Z2213,Z2213⟩,⟨Z3372,Z7145,Z3372,Z3372⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5047 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1461,(R Z5833 u117 117),Z1461,Z1461⟩,⟨(R u112 Z2431 112),(R Z6779 u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3579,Z7300,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5343 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,Z6148,Z1746,Z1746⟩,⟨(R Z2745 u61 61),(R Z6866 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3784,Z7493,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,Z7527,(R u1 Z16 1)⟩,⟨Z915,(R Z5389 u127 127),Z915,Z915⟩,⟨Z1789,Z6244,Z1789,Z1789⟩,⟨Z2849,(R Z6903 u75 75),Z2849,Z2849⟩⟩,⟨⟨Z293,(R Z4420 u127 127),Z7674,Z293⟩,⟨Z1113,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1113,Z1113⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6472,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7045 u75 75),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z485,(R Z4715 u117 117),Z485,Z485⟩,⟨(R Z1312 u58 58),(R (R Z5686 u100 100) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u112 Z2269 112),(R Z6718 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3430,(R Z7198 u75 75),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5238 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1544 126),(R Z5984 u68 68),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2548 121),(R Z6803 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3653,Z7358,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3931,Z7563,(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5439 u32 32) u96 96) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1843 u40 40) u52 52),Z6304,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u104 Z2920 104),Z6932,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4461 u32 32) u96 96),Z7715,(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R (R Z5605 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z6522,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7078,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4942,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1346,(R Z5742 u127 127),Z1346,Z1346⟩,⟨(R Z2321 u61 61),(R Z6739 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3501,(R Z7224 u75 75),Z3501,Z3501⟩⟩,⟨⟨(R Z754 u75 75),(R Z5273 u117 117),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6026 u68 68),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2635 u52 52),(R Z6828 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3712,Z7407,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4218,Z7594,(R u65 Z69 65)⟩,⟨Z1025,(R Z5502 u127 127),Z1025,Z1025⟩,⟨(R Z1922 u117 117),Z6364,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2956 121),Z6962,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4543,Z7753,(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R (R Z5623 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2186,Z6592,Z2186,Z2186⟩,⟨Z3324,Z7104,Z3324,Z3324⟩⟩,⟨⟨Z647,(R (R Z4986 u32 32) u96 96),Z647,Z647⟩,⟨(R Z1393 u75 75),Z5794,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 Z2391 126),(R (R Z6758 u68 68) u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3533,(R Z7261 u75 75),Z3533,Z3533⟩⟩,⟨⟨(R u1 Z823 1),(R Z5308 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z6100,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2697 116),(R Z6848 u68 68),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3741,Z7454,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4316,Z7627,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z5531 u100 100) u127 127),Z1077,Z1077⟩,⟨(R u104 Z1962 104),Z6422,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3021 57),Z6994,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4630,Z7812,(R Z461 u12 12)⟩,⟨(R u57 Z1239 57),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2226,Z6644,Z2226,Z2226⟩,⟨Z3378,Z7154,Z3378,Z3378⟩⟩,⟨⟨Z683,(R Z5056 u127 127),Z683,Z683⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5859 u117 117) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u112 (R u104 Z2482 104) 112),(R Z6783 u68 68),(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3594,Z7309,Z3594,Z3594⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1758,(R Z6180 u75 75),Z1758,Z1758⟩,⟨(R u126 Z2815 126),(R Z6880 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3792,Z7500,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7535,(R u65 Z20 65)⟩,⟨(R u20 Z922 20),(R (R Z5414 u117 117) u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6260,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z6909 u75 75),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨Z297,(R (R Z4431 u32 32) u96 96),Z7690,Z297⟩,⟨Z1118,(R (R (R Z5592 u32 32) u96 96) u100 100),Z1118,Z1118⟩,⟨(R u57 Z2091 57),Z6492,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3120 u128 128),Z7054,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z515 u12 12),Z4723,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1319,(R Z5700 u100 100),Z1319,Z1319⟩,⟨(R u112 (R u76 Z2275 76) 112),(R Z6723 u68 68),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3446,(R Z7205 u75 75),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5243 u32 32) u96 96) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z5992 u68 68),Z1553,Z1553⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6808 u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3663,Z7367,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4082,Z7578,(R u1 Z37 1)⟩,⟨(R u20 Z973 20),Z5455,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1876,Z6318,Z1876,Z1876⟩,⟨(R u57 Z2941 57),Z6939,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4466 u32 32) u96 96) u127 127),Z7729,(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R (R Z5609 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z6536,Z2151,Z2151⟩,⟨Z3231,Z7084,Z3231,Z3231⟩⟩,⟨⟨Z615,Z4964,Z615,Z615⟩,⟨Z1358,(R Z5752 u127 127),Z1358,Z1358⟩,⟨Z2336,(R Z6744 u68 68),Z2336,Z2336⟩,⟨Z3512,(R Z7240 u75 75),Z3512,Z3512⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),Z5279,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R u1 Z1663 1),(R Z6036 u75 75),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2643 116),(R Z6832 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3719,Z7416,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4239 u117 117),Z7601,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R (R Z5510 u32 32) u96 96),Z1046,Z1046⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6378,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z6967,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4558,Z7765,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u20 Z1183 20),(R (R (R Z5628 u32 32) u96 96) u117 117),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2193,Z6606,Z2193,Z2193⟩,⟨Z3337,Z7121,Z3337,Z3337⟩⟩,⟨⟨Z652,(R (R (R Z4990 u32 32) u96 96) u127 127),Z652,Z652⟩,⟨(R u20 Z1403 20),(R Z5810 u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2412,(R Z6765 u68 68),Z2412,Z2412⟩,⟨Z3563,(R Z7274 u75 75),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z840 65),Z5319,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1714,Z6116,Z1714,Z1714⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6853 u68 68),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3757,Z7464,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4370 u32 32) u96 96),Z7636,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5558 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1969,Z6434,Z1969,Z1969⟩,⟨(R u57 Z3031 57),Z7005,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z469 76),Z4639,Z7831,(R u76 Z469 76)⟩,⟨(R u121 Z1268 121),(R (R Z5650 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2238 u75 75),Z6660,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3385,(R Z7173 u75 75),Z3385,Z3385⟩⟩,⟨⟨Z689,Z5199,Z689,Z689⟩,⟨Z1481,(R Z5956 u68 68),Z1481,Z1481⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z6787 u68 68),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3608,Z7316,Z3608,Z3608⟩⟩,⟨⟨Z882,(R Z5353 u100 100),Z882,Z882⟩,⟨(R Z1762 u100 100),(R Z6194 u75 75),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2825,Z6887,Z2825,Z2825⟩,⟨Z3806,Z7508,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,Z7516,(R u1 Z6 1)⟩,⟨Z908,(R Z5372 u127 127),Z908,Z908⟩,⟨Z1767,(R Z6208 u75 75),Z1767,Z1767⟩,⟨Z2833,Z6892,Z2833,Z2833⟩⟩,⟨⟨Z269,Z4386,Z7654,Z269⟩,⟨Z1105,Z5578,Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6448,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3047 121),Z7018,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z478 76),Z4683,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1277 121),(R (R Z5668 u100 100) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,Z6700,Z2244,Z2244⟩,⟨Z3413,(R Z7185 u75 75),Z3413,Z3413⟩⟩,⟨⟨Z699,(R Z5221 u127 127),Z699,Z699⟩,⟨Z1496,(R Z5966 u68 68),Z1496,Z1496⟩,⟨(R u57 Z2509 57),(R Z6795 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,Z7328,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,Z7545,(R u65 Z26 65)⟩,⟨Z954,(R (R (R Z5431 u32 32) u96 96) u100 100),Z954,Z954⟩,⟨Z1820,Z6278,Z1820,Z1820⟩,⟨(R u64 Z2887 64),Z6920,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4450 u32 32) u96 96),Z7701,(R u7 Z306 7)⟩,⟨Z1125,(R (R (R (R Z5597 u32 32) u96 96) u100 100) u127 127),Z1125,Z1125⟩,⟨(R u121 Z2115 121),Z6504,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3199 126),Z7064,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4924 u32 32) u96 96),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1331,Z5715,Z1331,Z1331⟩,⟨(R u112 (R u76 Z2287 76) 112),(R (R Z6731 u68 68) u75 75),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3456,(R Z7212 u75 75),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z725 7),(R Z5250 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1578 u32 32),(R Z6004 u68 68),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u116 Z2598 116),(R Z6814 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3674,Z7392,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4116,Z7584,(R u1 Z42 1)⟩,⟨(R u20 Z982 20),(R Z5472 u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1893,Z6334,Z1893,Z1893⟩,⟨(R u121 Z2949 121),Z6950,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4499 u100 100) u117 117),Z7741,(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R (R Z5615 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,Z6560,Z2164,Z2164⟩,⟨Z3317,Z7092,Z3317,Z3317⟩⟩,⟨⟨Z625,(R Z4978 u127 127),Z625,Z625⟩,⟨Z1372,Z5777,Z1372,Z1372⟩,⟨(R u126 (R u112 Z2377 112) 126),(R (R Z6750 u68 68) u75 75),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3522,(R Z7249 u75 75),Z3522,Z3522⟩⟩,⟨⟨(R u112 (R u76 Z791 76) 112),Z5290,(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨(R u65 Z1692 65),Z6056,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2649 116),(R Z6839 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3729,Z7430,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4263 u32 32) u96 96),Z7612,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1060,(R (R Z5516 u32 32) u96 96),Z1060,Z1060⟩,⟨(R u104 Z1952 104),Z6406,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6976,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4582,Z7779,(R u65 Z418 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5639 u32 32) u96 96) u117 117),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2207,Z6620,Z2207,Z2207⟩,⟨Z3353,Z7137,Z3353,Z3353⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5027,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u76 Z1436 76),(R Z5828 u117 117),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2426 u48 48),(R Z6772 u68 68),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3570,Z7294,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5340 u32 32) u96 96) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,Z6136,Z1735,Z1735⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6862 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3780,Z7475,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,Z7522,(R u1 Z13 1)⟩,⟨(R Z912 u84 84),Z5382,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1777,(R Z6232 u75 75),Z1777,Z1777⟩,⟨Z2840,Z6897,Z2840,Z2840⟩⟩,⟨⟨Z287,Z4411,Z7667,Z287⟩,⟨Z1109,(R (R Z5583 u117 117) u127 127),Z1109,Z1109⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6464,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u121 Z3060 121),Z7033,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4706 u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1288,(R (R Z5679 u100 100) u127 127),Z1288,Z1288⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6715 u68 68),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3425,(R Z7194 u75 75),Z3425,Z3425⟩⟩,⟨⟨Z703,(R (R (R Z5235 u32 32) u96 96) u100 100),Z703,Z703⟩,⟨(R u126 Z1533 126),(R Z5976 u68 68),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2541 121),(R Z6799 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,Z7349,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,Z7551,(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R (R Z5435 u32 32) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6296,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u104 Z2914 104),Z6926,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4456 u32 32) u96 96) u117 117),Z7709,(R u7 Z317 7)⟩,⟨Z1129,(R (R Z5602 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u121 Z2123 121),Z6512,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3207 126),Z7072,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 (R (R Z594 u68 68) u75 75) 76),Z4935,(R u76 (R (R Z594 u68 68) u75 75) 76),(R u76 (R (R Z594 u68 68) u75 75) 76)⟩,⟨Z1339,Z5730,Z1339,Z1339⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6735 u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3471,(R Z7220 u75 75),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z745 71),Z5262,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1600 u96 96),(R Z6016 u68 68),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2613,(R Z6822 u68 68),Z2613,Z2613⟩,⟨Z3707,Z7403,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4203 u32 32) u96 96),Z7590,(R u65 Z66 65)⟩,⟨(R (R u20 Z994 20) u52 52),(R Z5484 u117 117),(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨(R Z1919 u103 103),Z6356,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2953 121),Z6955,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4530,Z7748,(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R (R Z5620 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2180,Z6576,Z2180,Z2180⟩,⟨Z3321,Z7100,Z3321,Z3321⟩⟩,⟨⟨Z641,(R (R Z4982 u32 32) u96 96),Z641,Z641⟩,⟨(R Z1390 u75 75),(R Z5784 u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R (R Z6755 u68 68) u75 75),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3528,(R Z7254 u75 75),Z3528,Z3528⟩⟩,⟨⟨Z811,(R Z5302 u127 127),Z811,Z811⟩,⟨(R u65 Z1700 65),Z6076,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R Z6844 u68 68),Z2665,Z2665⟩,⟨Z3737,Z7440,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z194,(R Z4299 u117 117),Z7619,Z194⟩,⟨(R Z1074 u117 117),(R (R (R Z5520 u32 32) u96 96) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1957,Z6416,Z1957,Z1957⟩,⟨Z3018,Z6985,Z3018,Z3018⟩⟩,⟨⟨(R Z436 u75 75),Z4603,Z7799,(R Z436 u75 75)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5643 u32 32) u96 96) u117 117),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2217,Z6638,Z2217,Z2217⟩,⟨Z3373,Z7148,Z3373,Z3373⟩⟩,⟨⟨Z679,(R Z5050 u127 127),Z679,Z679⟩,⟨Z1464,(R (R Z5834 u117 117) u127 127),Z1464,Z1464⟩,⟨(R u112 Z2434 112),(R Z6780 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3589,Z7301,Z3589,Z3589⟩⟩,⟨⟨Z859,(R (R Z5344 u32 32) u96 96),Z859,Z859⟩,⟨Z1755,Z6168,Z1755,Z1755⟩,⟨(R u126 Z2809 126),(R Z6868 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3786,Z7494,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,Z7530,(R u1 Z17 1)⟩,⟨(R Z916 u84 84),(R Z5407 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1790,Z6248,Z1790,Z1790⟩,⟨Z2850,(R Z6904 u75 75),Z2850,Z2850⟩⟩,⟨⟨Z294,(R (R (R Z4422 u32 32) u96 96) u100 100),Z7682,Z294⟩,⟨Z1114,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1114,Z1114⟩,⟨Z2083,Z6480,Z2083,Z2083⟩,⟨(R u116 Z3105 116),(R Z7046 u75 75),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z486,(R Z4716 u117 117),Z486,Z486⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5694 u100 100) u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2271,(R Z6719 u68 68),Z2271,Z2271⟩,⟨Z3441,(R Z7202 u75 75),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5239 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1545 126),(R Z5986 u68 68),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2560,(R Z6805 u68 68),Z2560,Z2560⟩,⟨Z3656,Z7359,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3935,Z7567,(R u65 Z34 65)⟩,⟨Z969,(R (R Z5440 u32 32) u96 96),Z969,Z969⟩,⟨(R (R Z1844 u40 40) u52 52),Z6306,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u116 (R u104 Z2923 104) 116),Z6933,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4462 u32 32) u96 96),Z7717,(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R Z5606 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2131,Z6524,Z2131,Z2131⟩,⟨(R u64 Z3219 64),Z7079,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z599,(R (R Z4953 u32 32) u96 96),Z599,Z599⟩,⟨Z1347,Z5745,Z1347,Z1347⟩,⟨Z2325,(R Z6740 u68 68),Z2325,Z2325⟩,⟨Z3503,(R Z7227 u75 75),Z3503,Z3503⟩⟩,⟨⟨Z758,Z5275,Z758,Z758⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6028 u68 68),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2637 u52 52),(R Z6829 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3713,Z7412,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4224,Z7596,(R u65 Z70 65)⟩,⟨Z1028,(R Z5507 u127 127),Z1028,Z1028⟩,⟨(R (R Z1923 u103 103) u117 117),Z6368,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u121 Z2957 121),Z6963,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4546,Z7755,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1175 71),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2187,Z6600,Z2187,Z2187⟩,⟨Z3325,Z7107,Z3325,Z3325⟩⟩,⟨⟨Z649,(R (R (R Z4987 u32 32) u96 96) u117 117),Z649,Z649⟩,⟨Z1394,(R Z5795 u127 127),Z1394,Z1394⟩,⟨(R u126 Z2393 126),(R (R Z6760 u68 68) u75 75),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3534,(R Z7262 u75 75),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z825 1),Z5310,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,(R Z6104 u75 75),Z1706,Z1706⟩,⟨(R u116 Z2703 116),(R Z6849 u68 68),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3753,Z7455,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4318 u32 32) u96 96),Z7629,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R Z5538 u117 117),Z1079,Z1079⟩,⟨(R u104 Z1963 104),Z6424,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3022 57),Z6995,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4632,Z7820,(R Z462 u12 12)⟩,⟨(R u57 Z1242 57),(R (R (R Z5647 u32 32) u96 96) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2232,Z6650,Z2232,Z2232⟩,⟨Z3380,Z7155,Z3380,Z3380⟩⟩,⟨⟨Z684,(R (R Z5195 u32 32) u96 96),Z684,Z684⟩,⟨Z1475,(R Z5868 u127 127),Z1475,Z1475⟩,⟨(R u112 (R u104 Z2485 104) 112),(R Z6784 u68 68),(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3595,Z7312,Z3595,Z3595⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5349 u32 32) u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1759 u100 100),(R Z6184 u75 75),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2816 126),(R Z6884 u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3801,Z7503,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,Z7539,(R u65 Z21 65)⟩,⟨(R u20 Z926 20),(R Z5417 u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6264,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z6911 u75 75),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z298,(R (R Z4434 u32 32) u96 96),Z7691,Z298⟩,⟨Z1119,(R (R (R Z5593 u32 32) u96 96) u100 100),Z1119,Z1119⟩,⟨(R u57 Z2095 57),Z6494,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7055,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4726 u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1322,(R (R Z5701 u100 100) u127 127),Z1322,Z1322⟩,⟨(R u76 Z2278 76),(R Z6724 u68 68),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3447,(R Z7207 u75 75),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5244 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1566,(R Z5996 u68 68),Z1566,Z1566⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6809 u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3666,Z7371,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4086,Z7579,(R u1 Z38 1)⟩,⟨(R u20 Z975 20),(R Z5460 u117 117),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1877,Z6320,Z1877,Z1877⟩,⟨(R u57 Z2945 57),Z6940,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4467 u32 32) u96 96) u127 127),Z7733,(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R (R Z5611 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6538,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3237 u61 61),Z7086,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z618,(R (R Z4966 u32 32) u96 96),Z618,Z618⟩,⟨Z1363,(R Z5757 u117 117),Z1363,Z1363⟩,⟨Z2342,(R Z6745 u68 68),Z2342,Z2342⟩,⟨Z3515,(R Z7241 u75 75),Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z783 u12 12) u32 32) u48 48),Z5283,(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,⟨(R u1 Z1666 1),Z6040,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2645 116),(R Z6833 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3722,Z7417,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4243,Z7605,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R (R Z5511 u32 32) u96 96),Z1047,Z1047⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6380,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6968,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,Z4560,Z7769,Z387⟩,⟨(R u20 Z1195 20),(R (R Z5629 u32 32) u96 96),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2194,Z6608,Z2194,Z2194⟩,⟨Z3339,Z7122,Z3339,Z3339⟩⟩,⟨⟨Z653,(R Z4994 u100 100),Z653,Z653⟩,⟨(R u20 Z1409 20),(R Z5812 u117 117),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2413,(R Z6766 u68 68),Z2413,Z2413⟩,⟨Z3564,(R Z7275 u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z843 65),Z5325,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,Z6120,Z1723,Z1723⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z6856 u68 68),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3763,Z7468,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4371 u32 32) u96 96),Z7637,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5561,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1975,Z6436,Z1975,Z1975⟩,⟨(R u57 Z3032 57),Z7009,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4646 u127 127),Z7837,(R u76 Z470 76)⟩,⟨(R u121 Z1270 121),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2239 u75 75),Z6664,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3386,(R Z7175 u75 75),Z3386,Z3386⟩⟩,⟨⟨Z692,Z5206,Z692,Z692⟩,⟨Z1484,(R Z5958 u68 68),Z1484,Z1484⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z6789 u68 68),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3609,Z7322,Z3609,Z3609⟩⟩,⟨⟨Z895,(R Z5355 u100 100),Z895,Z895⟩,⟨Z1763,(R Z6196 u75 75),Z1763,Z1763⟩,⟨Z2826,Z6888,Z2826,Z2826⟩,⟨Z3808,Z7512,Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,Z7518,(R u1 Z7 1)⟩,⟨Z909,Z5376,Z909,Z909⟩,⟨Z1770,(R Z6212 u75 75),Z1770,Z1770⟩,⟨Z2836,Z6893,Z2836,Z2836⟩⟩,⟨⟨Z270,Z4387,Z7659,Z270⟩,⟨Z1106,Z5579,Z1106,Z1106⟩,⟨(R u7 Z1996 7),Z6450,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),Z7023,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4691 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1279 121),(R Z5670 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,Z6708,Z2245,Z2245⟩,⟨Z3415,(R Z7189 u75 75),Z3415,Z3415⟩⟩,⟨⟨Z700,(R (R Z5222 u32 32) u96 96),Z700,Z700⟩,⟨Z1497,(R Z5968 u68 68),Z1497,Z1497⟩,⟨(R u57 Z2512 57),(R Z6796 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,Z7337,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,Z7546,(R u65 Z27 65)⟩,⟨Z956,(R (R Z5432 u32 32) u96 96),Z956,Z956⟩,⟨Z1822,Z6280,Z1822,Z1822⟩,⟨(R u104 Z2907 104),Z6921,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4451 u32 32) u96 96),Z7705,(R u7 Z308 7)⟩,⟨Z1126,(R (R Z5598 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u121 Z2117 121),Z6506,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3204 126),Z7065,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4928,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1336,(R Z5716 u127 127),Z1336,Z1336⟩,⟨Z2295,(R Z6732 u68 68),Z2295,Z2295⟩,⟨Z3458,(R Z7216 u75 75),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z733 71),(R Z5252 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1579,(R Z6006 u68 68),Z1579,Z1579⟩,⟨(R u116 Z2599 116),(R Z6817 u68 68),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3675,Z7398,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4119 u127 127),Z7587,(R u1 Z43 1)⟩,⟨(R u20 Z984 20),Z5476,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1894,Z6340,Z1894,Z1894⟩,⟨(R u121 Z2950 121),Z6951,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4503 u100 100),Z7744,(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,Z6566,Z2171,Z2171⟩,⟨Z3318,Z7096,Z3318,Z3318⟩⟩,⟨⟨Z628,(R (R (R Z4979 u32 32) u96 96) u100 100),Z628,Z628⟩,⟨Z1376,(R Z5778 u127 127),Z1376,Z1376⟩,⟨(R u126 Z2380 126),(R (R Z6751 u68 68) u75 75),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3524,(R Z7250 u75 75),Z3524,Z3524⟩⟩,⟨⟨(R u112 (R u76 Z797 76) 112),(R Z5291 u127 127),(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨(R u65 Z1694 65),Z6060,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,(R Z6840 u68 68),Z2655,Z2655⟩,⟨Z3732,Z7436,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4264 u32 32) u96 96),Z7614,(R u20 Z157 20)⟩,⟨Z1070,(R (R (R Z5517 u32 32) u96 96) u117 117),Z1070,Z1070⟩,⟨(R u104 Z1953 104),Z6408,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6978,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4586 u127 127),Z7783,(R u65 Z421 65)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5640 u32 32) u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2209,Z6626,Z2209,Z2209⟩,⟨Z3355,Z7138,Z3355,Z3355⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5028 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5829,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2427,(R Z6773 u68 68),Z2427,Z2427⟩,⟨Z3572,Z7298,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5341 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,Z6138,Z1743,Z1743⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6863 u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3782,Z7490,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,Z7523,(R u1 Z14 1)⟩,⟨(R Z913 u84 84),Z5384,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1787,Z6236,Z1787,Z1787⟩,⟨Z2842,Z6898,Z2842,Z2842⟩⟩,⟨⟨Z288,Z4416,Z7669,Z288⟩,⟨Z1110,(R Z5585 u127 127),Z1110,Z1110⟩,⟨(R u104 Z2072 104),Z6468,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3071,(R Z7040 u75 75),Z3071,Z3071⟩⟩,⟨⟨Z483,(R Z4707 u127 127),Z483,Z483⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5683 u100 100) u117 117),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2265 u12 12) u48 48),(R Z6716 u68 68),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨Z3427,(R Z7195 u75 75),Z3427,Z3427⟩⟩,⟨⟨Z704,(R (R Z5236 u32 32) u96 96),Z704,Z704⟩,⟨(R u126 Z1535 126),(R Z5978 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2542 121),(R Z6800 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,Z7355,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,Z7553,(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R (R Z5437 u32 32) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1841 u40 40) u52 52),Z6298,(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z6928,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4458 u32 32) u96 96),Z7712,(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R (R Z5603 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),Z6518,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3208 126),Z7074,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 (R (R Z596 u68 68) u75 75) 76),(R Z4936 u127 127),(R u76 (R (R Z596 u68 68) u75 75) 76),(R u76 (R (R Z596 u68 68) u75 75) 76)⟩,⟨Z1340,(R Z5739 u117 117),Z1340,Z1340⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6737 u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3472,(R Z7221 u75 75),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z746 71),Z5263,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6018 u68 68),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2632,(R Z6823 u68 68),Z2632,Z2632⟩,⟨Z3708,Z7404,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4211,Z7591,(R u65 Z67 65)⟩,⟨(R (R u20 Z996 20) u52 52),(R Z5487 u127 127),(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨(R (R Z1920 u103 103) u117 117),Z6360,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u121 Z2954 121),Z6956,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4531,Z7750,(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2183,Z6580,Z2183,Z2183⟩,⟨Z3322,Z7101,Z3322,Z3322⟩⟩,⟨⟨Z644,(R (R Z4983 u32 32) u96 96),Z644,Z644⟩,⟨(R Z1391 u75 75),(R Z5788 u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R (R Z6756 u68 68) u75 75),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3530,(R Z7258 u75 75),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z814 1),(R Z5303 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),Z6080,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2693 116),(R Z6845 u68 68),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3738,Z7446,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4303,Z7620,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5524 u100 100),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1960,Z6418,Z1960,Z1960⟩,⟨(R u57 Z3019 57),Z6986,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z440,Z4614,Z7800,Z440⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5644 u32 32) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2220,Z6640,Z2220,Z2220⟩,⟨Z3375,Z7149,Z3375,Z3375⟩⟩,⟨⟨Z680,(R Z5052 u117 117),Z680,Z680⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5836 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2440,(R Z6781 u68 68),Z2440,Z2440⟩,⟨Z3591,Z7303,Z3591,Z3591⟩⟩,⟨⟨Z864,(R (R Z5346 u32 32) u96 96),Z864,Z864⟩,⟨Z1756,(R Z6172 u75 75),Z1756,Z1756⟩,⟨(R u126 Z2812 126),(R Z6870 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3787,Z7495,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,Z7532,(R u1 Z18 1)⟩,⟨Z917,(R Z5411 u127 127),Z917,Z917⟩,⟨Z1791,Z6252,Z1791,Z1791⟩,⟨Z2851,(R Z6905 u75 75),Z2851,Z2851⟩⟩,⟨⟨Z295,(R (R (R Z4423 u32 32) u96 96) u100 100),Z7688,Z295⟩,⟨Z1115,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1115,Z1115⟩,⟨(R u57 Z2086 57),Z6484,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3106 116),(R Z7047 u75 75),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z491,(R (R Z4719 u117 117) u127 127),Z491,Z491⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5696 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u76 Z2272 76),(R Z6720 u68 68),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3443,(R Z7203 u75 75),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5241 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1546 126),(R Z5988 u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6806 u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3658,Z7364,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4071 u32 32) u96 96),Z7568,Z35⟩,⟨(R u20 Z971 20),(R (R Z5441 u32 32) u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1871,Z6308,Z1871,Z1871⟩,⟨(R u57 Z2939 57),Z6935,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4463 u32 32) u96 96),Z7719,(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z6530,Z2136,Z2136⟩,⟨(R u64 Z3220 64),Z7082,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z606,Z4958,Z606,Z606⟩,⟨Z1349,(R Z5748 u117 117),Z1349,Z1349⟩,⟨Z2330,(R Z6741 u68 68),Z2330,Z2330⟩,⟨Z3505,(R Z7232 u75 75),Z3505,Z3505⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5276 u127 127),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R Z1605 u127 127),Z6030,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2638 u52 52),(R Z6830 u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3715,Z7413,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4230,Z7598,(R u65 Z71 65)⟩,⟨Z1032,(R Z5508 u127 127),Z1032,Z1032⟩,⟨Z1924,Z6370,Z1924,Z1924⟩,⟨(R u121 Z2958 121),Z6964,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4551 u127 127),Z7756,(R u71 Z368 71)⟩,⟨Z1177,(R (R Z5626 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2188,Z6602,Z2188,Z2188⟩,⟨Z3326,Z7112,Z3326,Z3326⟩⟩,⟨⟨Z650,(R (R Z4988 u32 32) u96 96),Z650,Z650⟩,⟨(R u20 Z1396 20),(R Z5806 u127 127),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u126 Z2394 126),(R (R Z6761 u68 68) u75 75),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3545,(R Z7268 u75 75),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z827 1),(R Z5312 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,Z6108,Z1712,Z1712⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6850 u68 68),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3754,Z7457,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4319 u32 32) u96 96),Z7633,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,Z5549,Z1082,Z1082⟩,⟨(R u104 Z1965 104),Z6426,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3029 57),Z6998,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4635 u117 117),Z7822,(R Z464 u12 12)⟩,⟨(R u57 Z1248 57),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2236,Z6652,Z2236,Z2236⟩,⟨Z3382,Z7160,Z3382,Z3382⟩⟩,⟨⟨Z686,(R Z5196 u100 100),Z686,Z686⟩,⟨Z1476,(R (R Z5871 u117 117) u127 127),Z1476,Z1476⟩,⟨(R u112 Z2487 112),(R Z6785 u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3596,Z7313,Z3596,Z3596⟩⟩,⟨⟨(R u20 Z878 20),(R (R Z5350 u32 32) u96 96),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1760 u100 100),(R Z6188 u75 75),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2818 126),Z6885,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3803,Z7505,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,Z7540,(R u65 Z22 65)⟩,⟨Z928,(R (R Z5418 u32 32) u96 96),Z928,Z928⟩,⟨(R Z1815 u100 100),Z6266,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6913 u75 75),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4435 u32 32) u96 96),Z7693,(R u7 Z302 7)⟩,⟨Z1121,(R (R (R (R Z5594 u32 32) u96 96) u100 100) u117 117),Z1121,Z1121⟩,⟨(R u57 Z2100 57),Z6496,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7060,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4727 u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1325,(R (R Z5703 u100 100) u117 117),Z1325,Z1325⟩,⟨(R u112 Z2280 112),(R Z6725 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3451,(R Z7208 u75 75),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5245 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1572,(R Z5998 u68 68),Z1572,Z1572⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6810 u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3668,Z7377,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4108 u117 117),Z7580,(R u1 Z39 1)⟩,⟨(R u20 Z976 20),(R Z5463 u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1879,Z6322,Z1879,Z1879⟩,⟨(R u57 Z2946 57),Z6942,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4468 u32 32) u96 96) u127 127),Z7734,(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R (R Z5612 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6542,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7087,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z620,Z4971,Z620,Z620⟩,⟨Z1367,Z5759,Z1367,Z1367⟩,⟨Z2344,(R Z6747 u68 68),Z2344,Z2344⟩,⟨Z3517,(R Z7242 u75 75),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z784 u12 12) u32 32) u48 48),(R Z5284 u127 127),(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z784 u12 12) u32 32) u48 48)⟩,⟨(R u1 Z1669 1),Z6044,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u116 Z2646 116),(R Z6835 u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3725,Z7419,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4248,Z7606,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R Z5512 u32 32) u96 96),Z1049,Z1049⟩,⟨(R (R Z1949 u46 46) u54 54),Z6392,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z6973,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4566,Z7772,(R u1 Z389 1)⟩,⟨(R Z1206 u32 32),(R (R Z5630 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2196,Z6614,Z2196,Z2196⟩,⟨Z3341,Z7124,Z3341,Z3341⟩⟩,⟨⟨Z654,(R Z5000 u100 100),Z654,Z654⟩,⟨(R u76 Z1423 76),(R (R Z5813 u117 117) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2415,(R Z6768 u68 68),Z2415,Z2415⟩,⟨Z3566,(R Z7279 u75 75),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z845 65),(R Z5326 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,Z6128,Z1724,Z1724⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z6857 u68 68),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z3775,Z7470,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z247,(R Z4375 u100 100),Z7639,Z247⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5562 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6438,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z7013,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z473,(R Z4647 u127 127),Z7839,Z473⟩,⟨(R u121 Z1271 121),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2240 u75 75),Z6670,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3388,(R Z7179 u75 75),Z3388,Z3388⟩⟩,⟨⟨Z693,(R Z5207 u127 127),Z693,Z693⟩,⟨Z1487,(R Z5960 u68 68),Z1487,Z1487⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z6790 u68 68),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3610,Z7324,Z3610,Z3610⟩⟩,⟨⟨Z897,(R Z5361 u100 100),Z897,Z897⟩,⟨(R Z1764 u100 100),(R Z6200 u75 75),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2827,Z6889,Z2827,Z2827⟩,⟨Z3809,Z7513,Z3809,Z3809⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39196 ok39196)
