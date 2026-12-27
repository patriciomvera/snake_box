import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s36128 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 1071964470836232214) (lf 57349)) (node (lf 12148121765) (lf 9150422813661565763608) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 8855464076158700388406) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 792723697592205320) (lf 15504007367) (lf 15504007367))) (node (node (lf 1155211) (lf 3506547) (lf 8191237162221244547104) (lf 1155211)) (node (lf 7449485359) (lf 128654940913716) (lf 7449485359) (lf 7449485359)) (node (lf 1679437) (lf 9150639008433912496192) (lf 1679437) (lf 1679437)) (node (lf 131407411994799) (lf 7305577262904345001996) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3422724115) (lf 13691347020) (lf 7453340383171314171946) (lf 3422724115)) (node (lf 99517816152213) (lf 136354743648356) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609906966672) (lf 8634112170965712289876) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1720444884563640414) (lf 828747003763834900) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214846491) (lf 1008922873824018516) (lf 2214846491) (lf 2214846491)) (node (lf 1482925) (lf 918833285130944564) (lf 1482925) (lf 1482925)) (node (lf 105785658228184424664121374) (lf 936856482484977732) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 8781541973183208931348) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335429) (lf 3375445) (lf 7453223280784909303834) (lf 1335429)) (node (lf 12282355879) (lf 1080947480969412632) (lf 12282355879) (lf 12282355879)) (node (lf 117111747289283) (lf 1080966172667084858) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892581) (lf 101166478606344) (lf 1892581) (lf 1892581))) (node (node (lf 139275) (lf 3506557) (lf 7305703376888051138596) (lf 139275)) (node (lf 16040583343) (lf 123157785346106) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 1026940568519524424) (lf 1695823) (lf 1695823)) (node (lf 16175194289) (lf 7453178237092054122508) (lf 16175194289) (lf 16175194289))) (node (node (lf 10182981044251920580612) (lf 16644137080) (lf 7453340386469849055280) (lf 10182981044251920580612)) (node (lf 135802505339063) (lf 9150404810258172526636) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698569875) (lf 8634103170363527299168) (lf 14698569875) (lf 14698569875)) (node (lf 3219847) (lf 6125057704176870785044) (lf 3219847) (lf 3219847))) (node (node (lf 999903581619609754) (lf 1117019160485757030) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 106115691372703) (lf 8855419039062914973748) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 1071933684510195720) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 765699900402040854) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 8781559990880253329434) (lf 4630585349)) (node (lf 58827831877675) (lf 8855419023669752184856) (lf 58827831877675) (lf 58827831877675)) (node (lf 12027628456416746422278) (lf 9150620990736868098106) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407411765419) (lf 122058139484168) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695889) (lf 10201653272) (lf 8781559996377811468324) (lf 1695889)) (node (lf 132503030833297) (lf 15435874376) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966972619) (lf 1144040757645852744) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 828759097855049740) (lf 1859795) (lf 1859795))) (node (node (lf 30238650343447) (lf 1008906381149601846) (lf 909835988728627270) (lf 30238650343447)) (node (lf 16711622839) (lf 8412634126500250615852) (lf 16711622839) (lf 16711622839)) (node (lf 2023623) (lf 9372026978707803340900) (lf 2023623) (lf 2023623)) (node (lf 3211529) (lf 8191102047635353419796) (lf 3211529) (lf 3211529))) (node (node (lf 864779649745617040) (lf 123155503644696) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 35738356162593) (lf 837769591081353270) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 87963077885960) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 999889283538255894) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3441003) (lf 7231916398394055458848) (lf 188423)) (node (lf 24741897609229) (lf 125355869110316) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979623499) (lf 8855392024062220468288) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833839) (lf 1071965570347876360) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2214731785) (lf 1116976279532273688) (lf 7305793449980110340134) (lf 2214731785)) (node (lf 12550856883) (lf 139652204838996) (lf 12550856883) (lf 12550856883)) (node (lf 62127843385361) (lf 8634103159368411021388) (lf 62127843385361) (lf 62127843385361)) (node (lf 2040055) (lf 720657306387398676) (lf 2040055) (lf 2040055))) (node (node (lf 101165808427156) (lf 1144019866924613643) (lf 8191264200311683235902) (lf 101165808427156)) (node (lf 12819325107) (lf 8634112148975479734316) (lf 12819325107) (lf 12819325107)) (node (lf 1558297154224275482) (lf 936830094205911060) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326223) (lf 891813891221798932) (lf 3326223) (lf 3326223))) (node (node (lf 12013854883) (lf 8412526029114077249560) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 1144014369366540342) (lf 1597507) (lf 1597507)) (node (lf 13134604253569890156580) (lf 909811792090447880) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3350935) (lf 936845484885409814) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548869) (lf 3195211) (lf 936859778536783894) (lf 548869)) (node (lf 15369412773) (lf 8043645190834743672856) (lf 15369412773) (lf 15369412773)) (node (lf 55531042021443) (lf 9371981917422762115126) (lf 55531042021443) (lf 55531042021443)) (node (lf 16577781959) (lf 909817289648668680) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 3424633) (lf 8191246169420499304480) (lf 1155085)) (node (lf 4228243495) (lf 102266795671606) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 1026932871938015304) (lf 44535388872717) (lf 44535388872717)) (node (lf 9372026984762366017710) (lf 8781316788803793485836) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5570224147) (lf 14630871130) (lf 7453376411968333201450) (lf 5570224147)) (node (lf 12148056213) (lf 136354877866086) (lf 12148056213) (lf 12148056213)) (node (lf 6107603027) (lf 8855491114249139077204) (lf 6107603027) (lf 6107603027)) (node (lf 140204310388959) (lf 8191048004439824875540) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2080595991) (lf 1117012563684425818) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244527) (lf 1026919677798449204) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202833862875) (lf 693631310173929480) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211553) (lf 8191291198819703324692) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597575) (lf 3490133) (lf 7453250302382673575962) (lf 1597575)) (node (lf 11879637157) (lf 8265060162915189489688) (lf 11879637157) (lf 11879637157)) (node (lf 117111747289221) (lf 9150503897146556252218) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712081637) (lf 855780690384781320) (lf 16712081637) (lf 16712081637))) (node (node (lf 253963) (lf 3408255) (lf 909828290805055524) (lf 253963)) (node (lf 62126769446957) (lf 12885491776) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449747535) (lf 1144034160575987784) (lf 7449747535) (lf 7449747535)) (node (lf 974965) (lf 828750301761896460) (lf 974965) (lf 974965))) (node (node (lf 117110136283283) (lf 954857688062918700) (lf 7453376415266868084784) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 9150422824656682041388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531287650685304852) (lf 9371981940512506298464) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3285391) (lf 7231862348601457147924) (lf 3285391) (lf 3285391))) (node (node (lf 53330676293663) (lf 1117024658043895920) (lf 53330676293663) (lf 53330676293663)) (node (lf 140200551866551) (lf 9150593965840568942644) (lf 140200551866551) (lf 140200551866551)) (node (lf 193520556818464) (lf 738671705165299720) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195179) (lf 882793492458504214) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3375461) (lf 7231862355198526914592) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 8855464059666025971736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893165251) (lf 918839882200711232) (lf 13893165251) (lf 13893165251)) (node (lf 129207784521898) (lf 909831583300042760) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1302663) (lf 819738704125280280) (lf 828759099599880230) (lf 1302663)) (node (lf 132504104607889) (lf 116561923440716) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040845519) (lf 1117024657037197384) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 891813890684928012) (lf 991349) (lf 991349))) (node (node (lf 10256632915856673923078) (lf 1144014370239397942) (lf 936859785516154954) (lf 10256632915856673923078)) (node (lf 12416622745) (lf 8412670155297269645356) (lf 12416622745) (lf 12416622745)) (node (lf 2040021) (lf 9372063008604333998182) (lf 2040021) (lf 2040021)) (node (lf 3326217) (lf 7231889370199221420052) (lf 3326217) (lf 3326217))) (node (node (lf 8265006124671624741008) (lf 131951596797976) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 175926222913568) (lf 8486340043499488362550) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 96760244649992) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 909818389160312854) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1630343) (lf 3309935) (lf 855785095008075808) (lf 1630343)) (node (lf 11879686315) (lf 136350985551916) (lf 11879686315) (lf 11879686315)) (node (lf 99740291233317385788735498) (lf 8486484164185122619456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361578709332567638062) (lf 999913472794427400) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5436088337) (lf 11543863340) (lf 7453376409769309945894) (lf 5436088337)) (node (lf 12550824083) (lf 131956025983066) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298487312) (lf 9150639015030982262860) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17114783927) (lf 792714901499068436) (lf 17114783927) (lf 17114783927))) (node (node (lf 10404224882845061103626) (lf 116557292929096) (lf 8191291225207982391364) (lf 10404224882845061103626)) (node (lf 12550824091) (lf 8486322028001467220020) (lf 12550824091) (lf 12550824091)) (node (lf 122610245001371) (lf 909815093511405600) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277077) (lf 1071957876316946452) (lf 3277077) (lf 3277077))) (node (node (lf 8338730055520019054755) (lf 9371756720948718764056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 8486457137089800208438) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 765699900402040840) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473729) (lf 111063023042582) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548875) (lf 3342667) (lf 6051252716781923729434) (lf 548875)) (node (lf 30239724199971) (lf 8855301930079440338968) (lf 30239724199971) (lf 30239724199971)) (node (lf 55530236715013) (lf 7822284280641524072506) (lf 55530236715013) (lf 55530236715013)) (node (lf 127008828350631) (lf 101166210138120) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9887797121270329483274) (lf 3539321) (lf 8191291205416773091360) (lf 9887797121270329483274)) (node (lf 11879702695) (lf 125356540198966) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082829) (lf 1117004865827602504) (lf 114912724082829) (lf 114912724082829)) (node (lf 9372022478413690945710) (lf 765688905285681164) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12013756563) (lf 15301959780) (lf 8781559999676346351658) (lf 12013756563)) (node (lf 30239992635415) (lf 139653681234026) (lf 30239992635415) (lf 30239992635415)) (node (lf 1745107) (lf 9372026969911710318676) (lf 1745107) (lf 1745107)) (node (lf 140204243271902) (lf 6493974571253223391252) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6375596055) (lf 1117015861950873696) (lf 6375596055) (lf 6375596055)) (node (lf 69823216705591) (lf 1144013269854912564) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862863) (lf 765688905285599240) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178789) (lf 765696601867108374) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3490139) (lf 909828290133966874) (lf 1335443)) (node (lf 1450151) (lf 8043735262827291246616) (lf 1450151) (lf 1450151)) (node (lf 954875284410613892) (lf 9371900854828492554298) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355549855972) (lf 936845484885409800) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 385055) (lf 3539327) (lf 7453340379872779288612) (lf 385055)) (node (lf 11216124835161333678124) (lf 126456722931776) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6375989319) (lf 1117015860944044104) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 7674566187574735667212) (lf 974899) (lf 974899))) (node (node (lf 117110136283269) (lf 1116987274648551468) (lf 909831590682116158) (lf 117110136283269)) (node (lf 1107989974220161190) (lf 9150449846254446313516) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14295916693) (lf 8634112179761805312100) (lf 14295916693) (lf 14295916693)) (node (lf 3350935) (lf 8191093040436098662420) (lf 3350935) (lf 3350935))) (node (node (lf 10625612834976808763408) (lf 98966247473176) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 140200551833759) (lf 9371972909123995729972) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321425) (lf 855765297221763080) (lf 15101321425) (lf 15101321425)) (node (lf 3457325) (lf 999887084514967574) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3506533) (lf 6494001599448057430048) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 98967589650476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120453701) (lf 1116998268757803072) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574827) (lf 891820483057057800) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695903) (lf 954846692946640920) (lf 855785095410728998) (lf 1695903)) (node (lf 3959857203) (lf 136353133035596) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434569) (lf 8486457149184428113996) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 1071957875780075532) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 1035930177937129530) (lf 1071978769453793374) (lf 13745439023113)) (node (lf 16711622809) (lf 8265123224305089069100) (lf 16711622809) (lf 16711622809)) (node (lf 2039961) (lf 81371712356360) (lf 2039961) (lf 2039961)) (node (lf 3260685) (lf 828759098391920660) (lf 3260685) (lf 3260685))) (node (node (lf 2885984291) (lf 8264916047727113371672) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389105) (lf 8043645207327418089526) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 111055640641544) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 101166478606358) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760533807327459983364) (lf 3441009) (lf 936849888300892192) (lf 79791760533807327459983364)) (node (lf 11611234445) (lf 105565196386356) (lf 11611234445) (lf 11611234445)) (node (lf 129206375243971) (lf 8486511185782886891584) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090831) (lf 5903624713299868942348) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14026940557) (lf 12080734260) (lf 828759099868315690) (lf 14026940557)) (node (lf 1387172460461703204) (lf 126458870415456) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 132506252353743) (lf 8855419056655101018196) (lf 132506252353743) (lf 132506252353743)) (node (lf 206716307161204) (lf 909808493555531796) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 120409073901723) (lf 125353386082376) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 8264979113515059462196) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410617757850) (lf 855777395541000234) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227927) (lf 7305793440084505690132) (lf 3227927) (lf 3227927))) (node (node (lf 29140078338053) (lf 7822239225953552613400) (lf 29140078338053) (lf 29140078338053)) (node (lf 13624713411) (lf 8634058111277509328950) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365639) (lf 882793492458504200) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178821) (lf 882809985133166614) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 7231844337501482516506) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 981868287690866712) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926090784102505085681668) (lf 954865381221662778) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805189808295) (lf 909818389160312840) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 918813498284261508) (lf 3391869) (lf 828755800930730020) (lf 918813498284261508)) (node (lf 12819226795) (lf 105565599039546) (lf 12819226795) (lf 12819226795)) (node (lf 936861435992506508) (lf 1053958868151468104) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 202317723713584) (lf 909804095509020684) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 46732801122323) (lf 16107266160) (lf 909828291610361904) (lf 46732801122323)) (node (lf 11437512784544503578646) (lf 810742495758942252) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794259) (lf 9150639022727563657306) (lf 1794259) (lf 1794259)) (node (lf 1148553160883421374) (lf 7453205263087864905748) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14966595743) (lf 1117018060974129252) (lf 14966595743) (lf 14966595743)) (node (lf 96114251522628260181950494) (lf 8412670159695316156468) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14967070879) (lf 891789696731021320) (lf 14967070879) (lf 14967070879)) (node (lf 3309861) (lf 936833390257324054) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3277151) (lf 7453367395972985421850) (lf 1089541)) (node (lf 1515685) (lf 9371900836136794882072) (lf 1515685) (lf 1515685)) (node (lf 1630279) (lf 9150593969139103825978) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098538) (lf 107764488110088) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187979) (lf 112159246352395) (lf 7674737337554715590692) (lf 1187979)) (node (lf 12953460911) (lf 13690830920) (lf 12953460911) (lf 12953460911)) (node (lf 14027448519) (lf 1117018059967332424) (lf 14027448519) (lf 14027448519)) (node (lf 13651122103079349665842) (lf 7305658327697637818380) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7822230218758660702340) (lf 1116991672963498036) (lf 909834889216999492) (lf 7822230218758660702340)) (node (lf 12953526455) (lf 1080958476085690412) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 8855491123045232099428) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 7231871355800711905300) (lf 3514795) (lf 3514795))) (node (node (lf 106113677910169) (lf 10201137176) (lf 106113677910169) (lf 106113677910169)) (node (lf 9371810785588751483038) (lf 9150666023434607001652) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123709957996704) (lf 936830091722391560) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309873) (lf 882795691481792534) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3424615) (lf 7453232291282698944544) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 11543314476) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1477224663142154308) (lf 8043735284817523802176) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 62129856897071) (lf 1071964470836232200) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1140957193) (lf 1035911486239457304) (lf 936849888703545382) (lf 1140957193)) (node (lf 12282405043) (lf 126458065109076) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 9371900864724097204300) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800679) (lf 7453376395475658784780) (lf 8523800679) (lf 8523800679))) (node (node (lf 101715631349909) (lf 1144016569262653498) (lf 8781532989073698357310) (lf 101715631349909)) (node (lf 32439015923739) (lf 8855446056262632734764) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 111058526748680) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 7674638249566820237332) (lf 3211535) (lf 3211535))) (node (node (lf 11476967587) (lf 7527082313574408159256) (lf 11476967587) (lf 11476967587)) (node (lf 12953526433) (lf 9371810780636921724982) (lf 12953526433) (lf 12953526433)) (node (lf 1876069) (lf 720660604922314760) (lf 1876069) (lf 1876069)) (node (lf 3211583) (lf 101166881308694) (lf 3211583) (lf 3211583)))) (node (node (node (lf 106507) (lf 3359091) (lf 7453340377673756033056) (lf 106507)) (node (lf 1433647) (lf 119858847760436) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 9150611986836148224064) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735759) (lf 6493920523659648335884) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 936845490254913676) (lf 12885426187) (lf 909828291207708714) (lf 936845490254913676)) (node (lf 12416622771) (lf 139653010145376) (lf 12416622771) (lf 12416622771)) (node (lf 132506252353681) (lf 8634103163766457532500) (lf 132506252353681) (lf 132506252353681)) (node (lf 2039993) (lf 6051225691885624573972) (lf 2039993) (lf 2039993))) (node (node (lf 981886983952621706) (lf 136348770959432) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1532085) (lf 8412580087702768582708) (lf 1532085) (lf 1532085)) (node (lf 69825498701915) (lf 111063023394890) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424537) (lf 8781532965983954173972) (lf 3424537) (lf 3424537))) (node (node (lf 10773348923200854310916) (lf 7084387477402337886232) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161600707) (lf 8634085132875273601078) (lf 14161600707) (lf 14161600707)) (node (lf 65427854647335) (lf 999887084514967560) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211591) (lf 891820483057057814) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3457353) (lf 909835981346619414) (lf 90117)) (node (lf 11611185285) (lf 9371783742546483036184) (lf 11611185285) (lf 11611185285)) (node (lf 42336097181763) (lf 9150611981338590085174) (lf 42336097181763) (lf 42336097181763)) (node (lf 16577847527) (lf 101166075904008) (lf 16577847527) (lf 16577847527))) (node (node (lf 1269899) (lf 3252619) (lf 8781532972581023940640) (lf 1269899)) (node (lf 3154468903) (lf 131953475846196) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921925) (lf 9150666030031676768320) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485263) (lf 7453151215494289850380) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5570207763) (lf 14228185172) (lf 7674701312056231444522) (lf 5570207763)) (node (lf 12416622757) (lf 139653278580836) (lf 12416622757) (lf 12416622757)) (node (lf 1080987069898670224) (lf 8855473099850629562452) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1720444884563640382) (lf 7305604288900155785236) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214846487) (lf 1080980467862077524) (lf 2214846487) (lf 2214846487)) (node (lf 105565599989932) (lf 954862082686779444) (lf 105565599989932) (lf 105565599989932)) (node (lf 12913288357932668928030) (lf 936859781019861066) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277083) (lf 7674755343157132083220) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597573) (lf 3391829) (lf 828753601236353050) (lf 1597573)) (node (lf 15503581351) (lf 1116976278525247512) (lf 15503581351) (lf 15503581351)) (node (lf 125907840311491) (lf 1144016568389795898) (lf 125907840311491) (lf 125907840311491)) (node (lf 16712081639) (lf 891806189405683720) (lf 16712081639) (lf 16712081639))) (node (node (lf 253969) (lf 3539325) (lf 7453277329477995986980) (lf 253969)) (node (lf 1450033) (lf 131953878499386) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 1035947767908483144) (lf 5436465227) (lf 5436465227)) (node (lf 132507191877809) (lf 6051252709085342334988) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182981059645083369476) (lf 17046790270) (lf 7305793455477668479024) (lf 10182981059645083369476)) (node (lf 105015642841255) (lf 9371765739143089799212) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 8855464099248444571744) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 6272631656766815633428) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 1117019160754192486) (lf 1318945) (lf 1318945)) (node (lf 140200686117047) (lf 9150566944242804670516) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332689952801) (lf 81365337014280) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 792721498568917014) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 6125057710773940551712) (lf 1409392645)) (node (lf 58827831894059) (lf 8412724187497681911832) (lf 58827831894059) (lf 58827831894059)) (node (lf 98531217785703672605851654) (lf 9371981919621785370682) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857656139978) (lf 130854232637448) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1302667) (lf 10200743947) (lf 8191291207615796346916) (lf 1302667)) (node (lf 12953460881) (lf 15704342600) (lf 12953460881) (lf 12953460881)) (node (lf 16040714443) (lf 1080992560946430024) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 7453277316283856453644) (lf 1859763) (lf 1859763))) (node (node (lf 84022336846697872777953286) (lf 1035927978913873974) (lf 936857586492899398) (lf 84022336846697872777953286)) (node (lf 136901614297241) (lf 9150503889449974857772) (lf 136901614297241) (lf 136901614297241)) (node (lf 14967005383) (lf 9372063007504822370404) (lf 14967005383) (lf 14967005383)) (node (lf 3227913) (lf 8781397857995132813332) (lf 3227913) (lf 3227913))) (node (node (lf 1008894837821472912) (lf 125354526933016) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 175926223028272) (lf 7822257256844736544822) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024067) (lf 90162369576968) (lf 6913024067) (lf 6913024067)) (node (lf 3522869) (lf 101166210138134) (lf 3522869) (lf 3522869)))) (node (node (node (lf 319495) (lf 3457387) (lf 7305703374689027883040) (lf 319495)) (node (lf 26941055082509) (lf 126455380754476) (lf 26941055082509) (lf 26941055082509)) (node (lf 99739700883462732043010058) (lf 9150539929242110165056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291535) (lf 936859778536783880) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288473609) (lf 1143997877296545816) (lf 7453367402570055188518) (lf 3288473609)) (node (lf 12282388643) (lf 123159932829786) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192721) (lf 9150611993433217990732) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130743) (lf 738671705165316116) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 1144019867797536832) (lf 8781587032269226901566) (lf 1269787)) (node (lf 12819325099) (lf 9150620983040286703660) (lf 12819325099) (lf 12819325099)) (node (lf 1558297154224209946) (lf 114357061681174) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178773) (lf 909828289731313684) (lf 3178773) (lf 3178773))) (node (node (lf 15235080355) (lf 8486313005409049673752) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 7822338321638029361206) (lf 4765294659) (lf 4765294659)) (node (lf 1603345245796859940) (lf 936833390257324040) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3375425) (lf 104465953177622) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548871) (lf 3244363) (lf 999910174259494934) (lf 548871)) (node (lf 15369281669) (lf 8265006119719660945432) (lf 15369281669) (lf 15369281669)) (node (lf 46734412161093) (lf 9150666024534118629430) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 936838887815544840) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652990688889487364) (lf 3449251) (lf 7674755349754201849888) (lf 9887652990688889487364)) (node (lf 7449468967) (lf 105565330604086) (lf 7449468967) (lf 7449468967)) (node (lf 1495239061920104516) (lf 1035940071326974024) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8855513644349823500462) (lf 720652908340887564) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 15033491552) (lf 7674737340853250474026) (lf 10403094675)) (node (lf 828761849185206420) (lf 139653412798566) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5704933443) (lf 9150639019429028773972) (lf 5704933443) (lf 5704933443)) (node (lf 140204310388927) (lf 6051252713483388846100) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228112411) (lf 1026943869403299936) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956091) (lf 1035926877187407924) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321423) (lf 720652908340805640) (lf 15101321423) (lf 15101321423)) (node (lf 3244321) (lf 8781587009179482718228) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204363) (lf 3539285) (lf 7453277323980437848090) (lf 1204363)) (node (lf 12416508069) (lf 8412634115505134338072) (lf 12416508069) (lf 12416508069)) (node (lf 125907840311429) (lf 8043735281518988918842) (lf 125907840311429) (lf 125907840311429)) (node (lf 1974501) (lf 882802288551657480) (lf 1974501) (lf 1974501))) (node (node (lf 385035) (lf 3441023) (lf 936849888569327652) (lf 385035)) (node (lf 62125695672337) (lf 116561118134336) (lf 62125695672337) (lf 62125695672337)) (node (lf 5302214727) (lf 1026943867054456904) (lf 5302214727) (lf 5302214727)) (node (lf 958563) (lf 7231844329804901122060) (lf 958563) (lf 958563))) (node (node (lf 99516071190661) (lf 1026915282100977708) (lf 7674737344151785357360) (lf 99516071190661)) (node (lf 1107989974287311026) (lf 864785691287486508) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 12544308434414017740820) (lf 9150639026026098540640) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293443) (lf 7305649324896429572116) (lf 3293443) (lf 3293443))) (node (node (lf 35736342700049) (lf 1117024658312331376) (lf 35736342700049) (lf 35736342700049)) (node (lf 140200551866543) (lf 8486529193584326639668) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401457250336) (lf 747678904554258440) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244331) (lf 891800691847462934) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3391845) (lf 7305649331493499338784) (lf 4630683653)) (node (lf 90068884532267570048622602) (lf 9150611964845915668504) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15503777987) (lf 954868679756546112) (lf 15503777987) (lf 15503777987)) (node (lf 1071985919098699946) (lf 936853181466918920) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433735) (lf 837753102634795032) (lf 7010555472807673069606) (lf 1433735)) (node (lf 8855301943827497320592) (lf 123158993305676) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1712209) (lf 1144046255204073544) (lf 1712209) (lf 1712209)) (node (lf 958565) (lf 909828289194442764) (lf 958565) (lf 958565))) (node (node (lf 10256632915856606773254) (lf 102263910105146) (lf 999910180299456586) (lf 10256632915856606773254)) (node (lf 16711622837) (lf 8855392013067104190508) (lf 16711622837) (lf 16711622837)) (node (lf 1745049) (lf 9150666053121420951658) (lf 1745049) (lf 1745049)) (node (lf 3178765) (lf 7305676346494193844244) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453030032) (lf 136349643374616) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12953575609) (lf 9150422830154240180278) (lf 12953575609) (lf 12953575609)) (node (lf 15369789603) (lf 12348211208) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 936839987327189014) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133852209157) (lf 3342703) (lf 882806692772347936) (lf 40133852209157)) (node (lf 97318390292621) (lf 139649520484396) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410416455883) (lf 8855419045659984740416) (lf 120410416455883) (lf 120410416455883)) (node (lf 110621361578709332299202606) (lf 1071971067906097160) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5436219409) (lf 12080021511) (lf 7674737338654227218470) (lf 5436219409)) (node (lf 6863008549520194945170) (lf 136354072559706) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901350691461298454544) (lf 9150666036628746534988) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023655) (lf 101165002047508) (lf 2023655) (lf 2023655))) (node (node (lf 10404368998033136959498) (lf 116553870278667) (lf 8191291226307494019142) (lf 10404368998033136959498)) (node (lf 12550758555) (lf 8855256909476329340980) (lf 12550758555) (lf 12550758555)) (node (lf 122060489244874) (lf 909817292534661156) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293461) (lf 7305766418486741418004) (lf 3293461) (lf 3293461))) (node (node (lf 1351717) (lf 6863008534118911098904) (lf 1351717) (lf 1351717)) (node (lf 5570617411) (lf 8855392018564662329398) (lf 5570617411) (lf 5570617411)) (node (lf 15369543845) (lf 792721498568917000) (lf 15369543845) (lf 15369543845)) (node (lf 3506497) (lf 114361557975062) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 6125039693076896153626) (lf 286739)) (node (lf 56628540137507) (lf 9371810764144247308312) (lf 56628540137507) (lf 56628540137507)) (node (lf 55531042086981) (lf 8412580091001303466042) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 855775192826560520) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112709673787525) (lf 3187075) (lf 828753601907441700) (lf 112709673787525)) (node (lf 12819243183) (lf 131953610063926) (lf 12819243183) (lf 12819243183)) (node (lf 112713566560397) (lf 981901273039798344) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 792710503452557324) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 15436144742) (lf 8781587021274110623786) (lf 14161240211)) (node (lf 34638307581975) (lf 136355548954736) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698586323) (lf 9372062998708729348180) (lf 14698586323) (lf 14698586323)) (node (lf 140204243271870) (lf 828750302298767380) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375858207) (lf 1117015862219309152) (lf 6375858207) (lf 6375858207)) (node (lf 96111964126363120197550110) (lf 8855355988668131672116) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202833862815) (lf 792710503452475400) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195173) (lf 101165404733462) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3162463) (lf 936849887898239002) (lf 1597587)) (node (lf 1515687) (lf 8412670144302153367576) (lf 1515687) (lf 1515687)) (node (lf 1026932878448541828) (lf 9150566947541339553850) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925227) (lf 999895880608120840) (lf 1925227) (lf 1925227))) (node (node (lf 647199) (lf 83571943604235) (lf 7674701308757696561188) (lf 647199)) (node (lf 11216124826914795126800) (lf 131954281152576) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449731143) (lf 1035953265466703944) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 828752500785184780) (lf 811091) (lf 811091))) (node (node (lf 810731505810817156) (lf 1116987274916986924) (lf 936853188446388286) (lf 810731505810817156)) (node (lf 12416639157) (lf 918828887084433452) (lf 12416639157) (lf 12416639157)) (node (lf 117112149942421) (lf 8855473108646722584676) (lf 117112149942421) (lf 117112149942421)) (node (lf 3416479) (lf 6272640663966070390804) (lf 3416479) (lf 3416479))) (node (node (lf 10625756950164884619280) (lf 100065759117336) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7084410014100092207262) (lf 8855473082258443518004) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321377) (lf 882786895388639240) (lf 15101321377) (lf 15101321377)) (node (lf 3178801) (lf 747687700647411734) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3539301) (lf 828753601639006240) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 100067101294636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 1144019866924679232) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929871) (lf 909834881834975240) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1695919) (lf 981868290710913048) (lf 882806693175001126) (lf 1695919)) (node (lf 3557187619) (lf 119860995244116) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192783) (lf 8634031101774372962380) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523817079) (lf 7231979437793722482700) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619768329) (lf 1080966174479351866) (lf 7305793463174249873470) (lf 18143619768329)) (node (lf 9150449853405433594008) (lf 8855419034664868462636) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 16711950549) (lf 87968782221320) (lf 16711950549) (lf 16711950549)) (node (lf 3293453) (lf 7231916391796985692180) (lf 3293453) (lf 3293453))) (node (node (lf 2886000675) (lf 8855211858086892765208) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389089) (lf 8412580088802280210486) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772442819) (lf 114354578178056) (lf 15772442819) (lf 15772442819)) (node (lf 3473723) (lf 882798990016725014) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205138888510980100) (lf 3457393) (lf 999900283084193824) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 12080185396) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314784459) (lf 9150593972437638709312) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090799) (lf 6051198665889813790732) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879587985) (lf 12214951990) (lf 7453277332776530870314) (lf 11879587985)) (node (lf 1387172460461703188) (lf 128657893703776) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 132506252353741) (lf 8412724220483030745172) (lf 132506252353741) (lf 132506252353741)) (node (lf 206716307161204) (lf 936830091722407956) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 120409073868947) (lf 126452897726536) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 9150422829054728552500) (lf 102816351084699) (lf 102816351084699)) (node (lf 999919527894007962) (lf 909820591069544490) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277079) (lf 7453367392674450538516) (lf 3277079) (lf 3277079))) (node (node (lf 55528894341157) (lf 8412535036313332006936) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 9371927874227233570870) (lf 14161584323) (lf 14161584323)) (node (lf 56631493189671) (lf 891800691847462920) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195205) (lf 891817184522125334) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 7305631313796454940698) (lf 1106053)) (node (lf 10847144912193109417990) (lf 1008889885857742872) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 97926681079912863791333380) (lf 981886979388538938) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 936839987327189000) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7453250307880231714852) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 12482838586) (lf 16040452267) (lf 16040452267)) (node (lf 114362968260748) (lf 1080980466318344264) (lf 114362968260748) (lf 114362968260748)) (node (lf 1657386792661942320) (lf 936825693675896844) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 46732801155093) (lf 16643981319) (lf 936849889374634032) (lf 46732801155093)) (node (lf 105015777091763) (lf 8855247897879028072492) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728707) (lf 9150666044325327929434) (lf 1728707) (lf 1728707)) (node (lf 3162371) (lf 7674566191972782178324) (lf 3162371) (lf 3162371))) (node (node (lf 12819095707) (lf 1117018061242564708) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405495) (lf 8855392017465150701620) (lf 106115691405495) (lf 106115691405495)) (node (lf 17114587343) (lf 909804095508938760) (lf 17114587343) (lf 17114587343)) (node (lf 3162407) (lf 999883785980035094) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3318163) (lf 7674737332057157451802) (lf 872488965)) (node (lf 1515697) (lf 8265123213309972791320) (lf 1515697) (lf 1515697)) (node (lf 43435608825923) (lf 8855464078357723643962) (lf 43435608825923) (lf 43435608825923)) (node (lf 1630361895557480490) (lf 108863999754248) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187975) (lf 123154362793995) (lf 8191246171619522560036) (lf 1187975)) (node (lf 16174686383) (lf 14227767368) (lf 16174686383) (lf 16174686383)) (node (lf 14966989007) (lf 1144039658134208584) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 7453232280287582666764) (lf 2023651) (lf 2023651))) (node (node (lf 954862087049461892) (lf 837769595577647158) (lf 936856486981271620) (lf 954862087049461892)) (node (lf 106115288719513) (lf 1116987273641525292) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728711) (lf 9150639028225121796196) (lf 1728711) (lf 1728711)) (node (lf 3547567) (lf 7305658332095684329492) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454623) (lf 112160387203096) (lf 123708011454623) (lf 123708011454623)) (node (lf 9371810785588483047582) (lf 9372026952319524274228) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1859683) (lf 999880487445102600) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 891802890870751254) (lf 3375413) (lf 3375413)))) (node (node (node (lf 882795696851353733) (lf 3457383) (lf 7674593220167616217120) (lf 882795696851353733)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 1477224663142137864) (lf 8265096213702441074752) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 69826572574799) (lf 909835981346619400) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2214731789) (lf 1053925884748972056) (lf 999900283486847014) (lf 2214731789)) (node (lf 12550840499) (lf 128657088397396) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418129) (lf 9150566957436944203852) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523800631) (lf 7674755338759085572108) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780629) (lf 1008911878707740736) (lf 7453376422963449479230) (lf 10805780629)) (node (lf 1414164371814629418) (lf 9150593961442522431532) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909905947) (lf 114357061681160) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244303) (lf 8781442893991406600212) (lf 3244303) (lf 3244303))) (node (node (lf 12013838499) (lf 7822230218754297856024) (lf 12013838499) (lf 12013838499)) (node (lf 12953460897) (lf 954863182198407222) (lf 12953460897) (lf 12953460897)) (node (lf 55531981545509) (lf 101165404733448) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244351) (lf 882802288551657494) (lf 3244351) (lf 3244351)))) (node (node (node (lf 221195) (lf 3391859) (lf 7305793446681575456800) (lf 221195)) (node (lf 3288719403) (lf 123157382692916) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478226456714) (lf 9371972915721065496640) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203907735727) (lf 828743704692031500) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1204243) (lf 1105992) (lf 936849888971980842) (lf 1204243)) (node (lf 101716973740181) (lf 126459138850916) (lf 101716973740181) (lf 101716973740181)) (node (lf 1080987069898670284) (lf 8855464092651374805076) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3113076) (lf 6125012668180596998164) (lf 3113076) (lf 3113076))) (node (node (lf 981886983751221386) (lf 1026932874287022156) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1532077) (lf 8486367063997741006900) (lf 1532077) (lf 1532077)) (node (lf 69825498701855) (lf 114361558278224) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490073) (lf 7453376399873705295892) (lf 3490073) (lf 3490073))) (node (node (lf 10773348927598900822020) (lf 837753098406936600) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15235342531) (lf 9150593966940080570422) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219142) (lf 1071944679626637320) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3227975) (lf 909834881834975254) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3490121) (lf 936857579513495574) (lf 155653)) (node (lf 15369347237) (lf 864774696171208728) (lf 15369347237) (lf 15369347237)) (node (lf 46734143692867) (lf 9371972910223507357750) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040911047) (lf 855774093314916360) (lf 16040911047) (lf 16040911047))) (node (node (lf 1400971) (lf 3375481) (lf 7453376406470775062560) (lf 1400971)) (node (lf 4228243499) (lf 136351522422836) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921869) (lf 9372062987713613070400) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485231) (lf 7674512144379207122956) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1812127763) (lf 14227767307) (lf 8781505956480817807402) (lf 1812127763)) (node (lf 12416622741) (lf 128658296356966) (lf 12416622741) (lf 12416622741)) (node (lf 1080987069898653840) (lf 9150621005030519259220) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1720444884563509310) (lf 7453178241490100633620) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 4228128799) (lf 1117009265149542484) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 981883680853655604) (lf 1564735) (lf 1564735)) (node (lf 12913288357382577569822) (lf 666609712007053320) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293467) (lf 8191264177221939052564) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204359) (lf 3424597) (lf 7453232287984164061210) (lf 1204359)) (node (lf 15503646887) (lf 1143997876692123672) (lf 15503646887) (lf 15503646887)) (node (lf 125908377182403) (lf 7822338323837052616762) (lf 125908377182403) (lf 125908377182403)) (node (lf 1974503) (lf 909820588183601160) (lf 1974503) (lf 1974503))) (node (node (lf 385041) (lf 3359103) (lf 882806693040783396) (lf 385041)) (node (lf 35737416622125) (lf 136351925076026) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465223) (lf 1053962166686400584) (lf 5436465223) (lf 5436465223)) (node (lf 16174948529) (lf 6125039685380314759180) (lf 16174948529) (lf 16174948529))) (node (node (lf 99516071190675) (lf 837764098019508268) (lf 7674728336952530599984) (lf 99516071190675)) (node (lf 135802505322663) (lf 837764093523214380) (lf 135802505322663) (lf 135802505322663)) (node (lf 46734814781461) (lf 9371972933313251541088) (lf 46734814781461) (lf 46734814781461)) (node (lf 3252619) (lf 6493992585651732906004) (lf 3252619) (lf 3252619))) (node (node (lf 35736342749209) (lf 1117021359509012586) (lf 35736342749209) (lf 35736342749209)) (node (lf 140200686117039) (lf 8412724202890844700724) (lf 140200686117039) (lf 140200686117039)) (node (lf 193520556818512) (lf 693635708220506120) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326247) (lf 101165807435798) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 6493992592248802672672) (lf 2483134469)) (node (lf 58827831861283) (lf 8855446045267516456984) (lf 58827831861283) (lf 58827831861283)) (node (lf 12027736546106405347334) (lf 9150666026733141884986) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130857656139946) (lf 882809985133166600) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1433739) (lf 10201686040) (lf 828755801064947750) (lf 1433739)) (node (lf 16174817457) (lf 16107044936) (lf 16174817457) (lf 16174817457)) (node (lf 14966972615) (lf 1117021358502264904) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 855785093665898508) (lf 1728691) (lf 1728691))) (node (node (lf 10256524826167014998022) (lf 1116992772206690358) (lf 999907981276201030) (lf 10256524826167014998022)) (node (lf 12953526453) (lf 8043735273822407524396) (lf 12953526453) (lf 12953526453)) (node (lf 135254830104774) (lf 9150639029324633423974) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260681) (lf 6494019607249497178132) (lf 3260681) (lf 3260681))) (node (node (lf 1008911880453079192) (lf 126454038577176) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 175926223028256) (lf 8043618185729653817398) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504023779) (lf 91262015422472) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 882796790993436694) (lf 3359031) (lf 3359031)))) (node (node (node (lf 581639) (lf 3162479) (lf 7453277327278972731424) (lf 581639)) (node (lf 1351106279510458380) (lf 128654404042796) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99740291179273090748661770) (lf 9371900858127027437632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291503) (lf 999910174259494920) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5435957257) (lf 11543830572) (lf 7674728331454972461094) (lf 5435957257)) (node (lf 12282388627) (lf 125358956118106) (lf 12282388627) (lf 12282388627)) (node (lf 101553310987325458780586000) (lf 9371972922318135263308) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783975) (lf 747678904554274836) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738740763) (lf 112159246352456) (lf 7674737355146901635140) (lf 50031738740763)) (node (lf 12819325083) (lf 9150666019036560490540) (lf 12819325083) (lf 12819325083)) (node (lf 1558295504352788506) (lf 909811794976522266) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195157) (lf 936849887495585812) (lf 3195157) (lf 3195157))) (node (node (lf 12013887651) (lf 8855247886883911794712) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 8412634131997808754742) (lf 5033730115) (lf 5033730115)) (node (lf 15369789637) (lf 738678302235164680) (lf 15369789637) (lf 15369789637)) (node (lf 3408193) (lf 107764488110102) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3260747) (lf 1071967769371164694) (lf 155659)) (node (lf 8412526040113556504708) (lf 8412580072309605793816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530505183301) (lf 9372062982216054931510) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 765703198936973320) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887797105876965343236) (lf 3473785) (lf 8191264183819008819232) (lf 9887797105876965343236)) (node (lf 7449600047) (lf 116560447045686) (lf 7449600047) (lf 7449600047)) (node (lf 1495239061920055308) (lf 1053954470104891464) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9372026984762365821102) (lf 738667307118805004) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12013707411) (lf 15033524320) (lf 7674755355251759988778) (lf 12013707411)) (node (lf 1499191) (lf 131957099724906) (lf 1499191) (lf 1499191)) (node (lf 5704933395) (lf 9371999948313946046548) (lf 5704933395) (lf 5704933395)) (node (lf 140204310257855) (lf 6125039689778361270292) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375596059) (lf 1035951068658057312) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956087) (lf 1080962874132201524) (lf 69823350956087) (lf 69823350956087)) (node (lf 17114603743) (lf 738667307118723080) (lf 17114603743) (lf 17114603743)) (node (lf 3277089) (lf 720660604922314774) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3359067) (lf 882806692369694746) (lf 1335435)) (node (lf 1368229) (lf 8855355973274968883224) (lf 1368229) (lf 1368229)) (node (lf 125908377182341) (lf 8412670162993851039802) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040037) (lf 891809487940616200) (lf 2040037) (lf 2040037))) (node (node (lf 647179) (lf 3473791) (lf 1071957877390688292) (lf 647179)) (node (lf 62126769446929) (lf 119859653066816) (lf 62126769446929) (lf 62126769446929)) (node (lf 6375989323) (lf 1053965465221333064) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 7305631306099873546252) (lf 974947) (lf 974947))) (node (node (lf 117108257235077) (lf 1035922481355735084) (lf 882809992917844030) (lf 117108257235077)) (node (lf 1107986675685277862) (lf 8043645201829859950636) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1531287650685190164) (lf 9150666047623862812768) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3318163) (lf 7453223277486374420500) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293657) (lf 1144050654123114616) (lf 53330676293657) (lf 53330676293657)) (node (lf 140200551866527) (lf 8855464075059188760628) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457250336) (lf 792714901499052040) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260715) (lf 909815090625380374) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630814725) (lf 3424613) (lf 7453223284083444187168) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 9371972893730832941080) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15503843527) (lf 1026926274868215872) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 999903577189629960) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 83571943997464) (lf 7305703377987562766374) (lf 1695879)) (node (lf 1466419) (lf 125358016593996) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 1144050653250650184) (lf 44535523156041) (lf 44535523156041)) (node (lf 958549) (lf 936849886958714892) (lf 958549) (lf 958549))) (node (node (lf 1253401) (lf 981886982677020730) (lf 999913478834339920) (lf 1253401)) (node (lf 12953526425) (lf 9150539918246993887276) (lf 12953526425) (lf 12953526425)) (node (lf 2040033) (lf 9372063010803357253738) (lf 2040033) (lf 2040033)) (node (lf 3195149) (lf 7453250299084138692628) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 139648178307096) (lf 1335331) (lf 1335331)) (node (lf 12953575601) (lf 864791188845625398) (lf 12953575601) (lf 12953575601)) (node (lf 15772475619) (lf 107756703105032) (lf 15772475619) (lf 15772475619)) (node (lf 3359035) (lf 999890383049900054) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 891813892027105312) (lf 40133852274697)) (node (lf 11611234469) (lf 100067638165556) (lf 11611234469) (lf 11611234469)) (node (lf 129206509478091) (lf 9150566950839874437184) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192090855) (lf 666609712141336588) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10805715085) (lf 12080701492) (lf 8781541983078813581350) (lf 10805715085)) (node (lf 1482805) (lf 139652607492186) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 9372062994310682837068) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781943) (lf 882786895388655636) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404369013426501148682) (lf 119855827861576) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 105015911276715) (lf 9150404814656219037748) (lf 105015911276715) (lf 105015911276715)) (node (lf 122060489244826) (lf 101166210785318) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162391) (lf 7453340371076686266388) (lf 3162391) (lf 3162391))) (node (node (lf 29140078338083) (lf 7084369463003828371480) (lf 29140078338083) (lf 29140078338083)) (node (lf 6644359235) (lf 9150539923744552026166) (lf 6644359235) (lf 6644359235)) (node (lf 125909249589412) (lf 101165807435784) (lf 125909249589412) (lf 125909249589412)) (node (lf 3522881) (lf 122058139484182) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 6272613645666841002010) (lf 548883)) (node (lf 56628540203047) (lf 918817891968155672) (lf 56628540203047) (lf 56628540203047)) (node (lf 55530505150469) (lf 8486367067296275890234) (lf 55530505150469) (lf 55530505150469)) (node (lf 135805726941351) (lf 882796790993436680) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552868493) (lf 3219847) (lf 7305658340891777351716) (lf 112711552868493)) (node (lf 16040468655) (lf 136351656640566) (lf 16040468655) (lf 16040468655)) (node (lf 114912724033677) (lf 1026937269984591944) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 101164465176588) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 945853788618653843) (lf 15704612970) (lf 882806693846089776) (lf 945853788618653843)) (node (lf 65424633159703) (lf 139654083887216) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916739) (lf 8855464095949909688410) (lf 14295916739) (lf 14295916739)) (node (lf 140204243140798) (lf 7231844334202947633172) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10805829787) (lf 1144037459715145824) (lf 10805829787) (lf 10805829787)) (node (lf 96114251527134608856825886) (lf 9150503893848021368884) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14967070927) (lf 101164465094664) (lf 14967070927) (lf 14967070927)) (node (lf 3227941) (lf 891797393312530454) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3211615) (lf 999900282681540634) (lf 1597603)) (node (lf 12416589989) (lf 8486457120597125791768) (lf 12416589989) (lf 12416589989)) (node (lf 1026937276495052932) (lf 8412724206189379584058) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076604459) (lf 1071953475719790600) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647215) (lf 100064618266635) (lf 7453367401470543560740) (lf 647215)) (node (lf 11216124835161333678096) (lf 136352327729216) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449862223) (lf 1053967664244621384) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 7453223273088327909388) (lf 811059) (lf 811059))) (node (node (lf 954846693886673028) (lf 1008905281637974068) (lf 1071961177267748926) (lf 954846693886673028)) (node (lf 101717107974297) (lf 954857684640268332) (lf 101717107974297) (lf 101717107974297)) (node (lf 14295802005) (lf 9150621013826612281444) (lf 14295802005) (lf 14295802005)) (node (lf 3449251) (lf 6494001592850987663380) (lf 3449251) (lf 3449251))) (node (node (lf 10625756967207516225552) (lf 102264782405656) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9371810785588751548590) (lf 9371981916323250487348) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 123710025113761) (lf 891794094777597960) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211569) (lf 765702099425329174) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3359079) (lf 7231871362397781671968) (lf 11074183301)) (node (lf 8633913991695816810634) (lf 102266124582956) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535120453641) (lf 7822338327135587500096) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574823) (lf 936856480001851400) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7600842271574581133446) (lf 1008889888475185176) (lf 891813892429758502) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 123159530176596) (lf 3959873587) (lf 3959873587)) (node (lf 53331750395977) (lf 8855392030659290234956) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 7453340366678639755276) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619751945) (lf 1116994971229945914) (lf 7453367415764194721854) (lf 18143619751945)) (node (lf 1531963) (lf 9150566939844758159404) (lf 1531963) (lf 1531963)) (node (lf 15101239449) (lf 12348989448) (lf 15101239449) (lf 15101239449)) (node (lf 3326221) (lf 7305703368091958116372) (lf 3326221) (lf 3326221))) (node (node (lf 3422871587) (lf 9150359763266782461976) (lf 3422871587) (lf 3422871587)) (node (lf 106115691323553) (lf 8486367065097252634678) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442787) (lf 122052099096584) (lf 15772442787) (lf 15772442787)) (node (lf 3506491) (lf 909820588183601174) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205143286557491204) (lf 3482023) (lf 1071957877122252832) (lf 9740205143286557491204)) (node (lf 11879686285) (lf 112162266251316) (lf 11879686285) (lf 11879686285)) (node (lf 129207314768067) (lf 8486529200181396406336) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203907735783) (lf 6124985642184786214924) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14027071633) (lf 12482723851) (lf 882806693443436586) (lf 14027071633)) (node (lf 11363716796102272647188) (lf 131956428636256) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709085556881) (lf 8855446078252865290324) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161204) (lf 999880487445118996) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 837756402512576650) (lf 131950455947336) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855786745484361882) (lf 864790089333997620) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826911) (lf 1071950177655177258) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 7674728321559367811092) (lf 3293463) (lf 3293463))) (node (node (lf 55528894275589) (lf 9150404799263056248856) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235326147) (lf 8412724203990356328502) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780423) (lf 909815090625380360) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342661) (lf 909831583300042774) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3293521) (lf 7453205266386399789082) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1026904284635660312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 1008908577555415098) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175128805) (lf 1071947978161569800) (lf 16175128805) (lf 16175128805))) (node (node (lf 918828891648401546) (lf 3441021) (lf 7674611236765148987428) (lf 918828891648401546)) (node (lf 12819226791) (lf 116560715481146) (lf 12819226791) (lf 12819226791)) (node (lf 112713499443340) (lf 1117009263874179144) (lf 112713499443340) (lf 112713499443340)) (node (lf 202317723467824) (lf 1071933684510277644) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 46732801122309) (lf 16644104312) (lf 1071957878195994672) (lf 46732801122309)) (node (lf 101717107957927) (lf 9150395803058917769260) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 9372063002007264231514) (lf 1728659) (lf 1728659)) (node (lf 3187075) (lf 8191075026037589147668) (lf 3187075) (lf 3187075))) (node (node (lf 14966579355) (lf 1053968765702455398) (lf 14966579355) (lf 14966579355)) (node (lf 140200686117051) (lf 9150539922645040398388) (lf 140200686117051) (lf 140200686117051)) (node (lf 17114587295) (lf 936825693675814920) (lf 17114587295) (lf 17114587295)) (node (lf 3211559) (lf 738678302235164694) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3342687) (lf 7674755346455666966554) (lf 1409359877)) (node (lf 101166882275492) (lf 8412697165899917639704) (lf 101166882275492) (lf 101166882275492)) (node (lf 56629748359235) (lf 9150611983537613340730) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411962059) (lf 111063023042568) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302673) (lf 126452897726475) (lf 7674755351953225105444) (lf 1302673)) (node (lf 11879686289) (lf 14630469704) (lf 11879686289) (lf 11879686289)) (node (lf 16040730831) (lf 1053968763756265544) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 828755799320117260) (lf 2023635) (lf 2023635))) (node (node (lf 954862087250813060) (lf 864791193341919286) (lf 999906881764573252) (lf 954862087250813060)) (node (lf 136902151184567) (lf 1144008871808401452) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827015) (lf 9371999957110039068772) (lf 1827015) (lf 1827015)) (node (lf 3383707) (lf 7453232284685629177876) (lf 3383707) (lf 3383707))) (node (node (lf 106113677861009) (lf 116558433779736) (lf 106113677861009) (lf 106113677861009)) (node (lf 9371806279240076607646) (lf 9372062981116543303732) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6913040483) (lf 1071938082556772360) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 909817289648668694) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3359083) (lf 828755800662294560) (lf 1105927)) (node (lf 26941055131685) (lf 119858310889516) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 8412670166292385923136) (lf 1663051) (lf 1663051)) (node (lf 69826572574767) (lf 936857579513495560) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3288473613) (lf 1080947480969019399) (lf 1071957877524906022) (lf 3288473613)) (node (lf 12148170915) (lf 131955623329876) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192777) (lf 9150593979034708475980) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 8191264172823892541452) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393365) (lf 1035933476472012864) (lf 7674737351848366751806) (lf 12416393365)) (node (lf 1414164371814629402) (lf 8855464070661142249516) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 666609718516678668) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 855785094202769428) (lf 3260687) (lf 3260687))) (node (node (lf 15235063971) (lf 8043591147639215128600) (lf 15235063971) (lf 15235063971)) (node (lf 106115288670369) (lf 1026920777310076982) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603345245797105732) (lf 882790193923571720) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3277119) (lf 891809487940616214) (lf 3277119) (lf 3277119)))) (node (node (node (lf 352267) (lf 3424627) (lf 7453367399271520305184) (lf 352267)) (node (lf 3288719399) (lf 125356405981236) (lf 3288719399) (lf 3288719399)) (node (lf 8634058123378647646346) (lf 9150620994035402981440) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203773485287) (lf 7010429357724455305228) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1543675923) (lf 1138760) (lf 1071957877793341482) (lf 1543675923)) (node (lf 12148170917) (lf 128658162139236) (lf 12148170917) (lf 12148170917)) (node (lf 1008921229322190992) (lf 9150611997831264501844) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2089087) (lf 6272586620770541846548) (lf 2089087) (lf 2089087))) (node (node (lf 8043618172539877081226) (lf 1117004866834595916) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581237) (lf 8855301945472603127860) (lf 1581237) (lf 1581237)) (node (lf 69825364451407) (lf 936853183950094398) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162395) (lf 7674737328758622568468) (lf 3162395) (lf 3162395))) (node (node (lf 12148056227) (lf 7822257240352062128152) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 9371954895824997842998) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219110) (lf 747687700647411720) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260743) (lf 936856480001851414) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 999907975236206614) (lf 286725)) (node (lf 12148056197) (lf 7822284261949826400280) (lf 12148056197) (lf 12148056197)) (node (lf 55530505150531) (lf 9150620988537844842550) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040911015) (lf 882795691481792520) (lf 16040911015) (lf 16040911015))) (node (node (lf 1663115) (lf 3408249) (lf 7674737335355692335136) (lf 1663115)) (node (lf 7449468971) (lf 139650057355316) (lf 7449468971) (lf 7449468971)) (node (lf 42336231399437) (lf 981896874993221704) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372026984762366017742) (lf 8191020978444014092300) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3422740499) (lf 14228217940) (lf 7453367404769078444074) (lf 3422740499)) (node (lf 101716973625493) (lf 131956831289446) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 9371981933915436531796) (lf 1728595) (lf 1728595)) (node (lf 1720444884026638398) (lf 7674539170375017906196) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 6375612447) (lf 1117012563415990362) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244535) (lf 1008905279020531764) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321435) (lf 76967290437640) (lf 15101321435) (lf 15101321435)) (node (lf 3178785) (lf 8781559987581718446100) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335431) (lf 3473749) (lf 828755800259641370) (lf 1335431)) (node (lf 8486322024707295297670) (lf 7822338305145354944536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 8412634134196832010298) (lf 125908377247941) (lf 125908377247941)) (node (lf 2040039) (lf 101166881308680) (lf 2040039) (lf 2040039))) (node (node (lf 647185) (lf 3383707) (lf 891813892295540772) (lf 647185)) (node (lf 62126769446959) (lf 139650460008506) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376005711) (lf 1117012562409111624) (lf 6376005711) (lf 6376005711)) (node (lf 132507124760752) (lf 6493974566855176880140) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117108257235091) (lf 94562832187399) (lf 8191237171017337569328) (lf 117108257235091)) (node (lf 855785096552530086) (lf 8264979109117012951084) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1531287650685304900) (lf 9150621011627589025888) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3260675) (lf 828752501322055700) (lf 3260675) (lf 3260675))) (node (node (lf 53328528793625) (lf 1117021359777448042) (lf 53328528793625) (lf 53328528793625)) (node (lf 140200686117023) (lf 8486511179185817124916) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457250336) (lf 720657306387382280) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162411) (lf 855771894291628054) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 828752502127362080) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 8486529178191163850776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12027736546106338197510) (lf 9372062984415078187066) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130857655943338) (lf 891817184522125320) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695883) (lf 774702707851493400) (lf 7453250308979743342630) (lf 1695883)) (node (lf 16174686353) (lf 16643981384) (lf 16174686353) (lf 16174686353)) (node (lf 16040714439) (lf 1144042956669141064) (lf 16040714439) (lf 16040714439)) (node (lf 135255098540210) (lf 882806691430170636) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10256632912558071889926) (lf 1116992772475125814) (lf 1071965575314260038) (lf 10256632912558071889926)) (node (lf 106115288703129) (lf 8265096202707324796972) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843413) (lf 9150666050922397696102) (lf 1843413) (lf 1843413)) (node (lf 3293449) (lf 828755799856988180) (lf 3293449) (lf 3293449))) (node (node (lf 1008911880453079184) (lf 128653061865496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1441187619047604256) (lf 8412553067204515938358) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772459235) (lf 93461307113480) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 891803990382395414) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1368199) (lf 3285391) (lf 7674638256163890004000) (lf 1368199)) (node (lf 97318390292645) (lf 131952938975276) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291233317385855918090) (lf 8265123235300205346880) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110620845065368920025317422) (lf 1071967769371164680) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288604689) (lf 11543085067) (lf 8191237165519779430438) (lf 3288604689)) (node (lf 12550824099) (lf 126458467762266) (lf 12550824099) (lf 12550824099)) (node (lf 101553901283135817486237712) (lf 9150621000632472748108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2089207) (lf 765693303332192276) (lf 2089207) (lf 2089207))) (node (node (lf 50031738707987) (lf 116553870278663) (lf 8191246189211708604484) (lf 50031738707987)) (node (lf 12550824107) (lf 9372062976718496792620) (lf 12550824107) (lf 12550824107)) (node (lf 122610245066955) (lf 855771897982861344) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 999900282278887444) (lf 3227925) (lf 3227925))) (node (node (lf 15235113123) (lf 9150395792063801491480) (lf 15235113123) (lf 15235113123)) (node (lf 5570601027) (lf 9150503894947532996662) (lf 5570601027) (lf 5570601027)) (node (lf 15369789605) (lf 747685501624123400) (lf 15369789605) (lf 15369789605)) (node (lf 3440961) (lf 108863999754262) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286731) (lf 3293515) (lf 999913472794427414) (lf 286731)) (node (lf 1368103) (lf 8486367048604578218008) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 864793387868880954) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 792724797103849480) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 3506553) (lf 8781559994178788212768) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 119858981978166) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082885) (lf 1080976068271767624) (lf 114912724082885) (lf 114912724082885)) (node (lf 9372026984762097385646) (lf 747674506507763724) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161191059) (lf 15301927012) (lf 8191264189316566958122) (lf 14161191059)) (node (lf 34638307680279) (lf 136355146301546) (lf 34638307680279) (lf 34638307680279)) (node (lf 6107586627) (lf 9150666041026793046100) (lf 6107586627) (lf 6107586627)) (node (lf 140203773386943) (lf 6272613642368306118676) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228112407) (lf 1080987064931844192) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956063) (lf 1116991671688036404) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321375) (lf 747674506507681800) (lf 15101321375) (lf 15101321375)) (node (lf 3326241) (lf 738675003700232214) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597579) (lf 3440987) (lf 891813891624452122) (lf 1597579)) (node (lf 12416589991) (lf 9150503878454858579992) (lf 12416589991) (lf 12416589991)) (node (lf 1026937276964839618) (lf 9150539925943575281722) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2040049) (lf 909823886718533640) (lf 2040049) (lf 2040049))) (node (node (lf 385031) (lf 3506559) (lf 7231979450987862016036) (lf 385031)) (node (lf 11215908654132681342992) (lf 125357211287616) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 1080987063388209224) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 7453205258689818394636) (lf 974931) (lf 974931))) (node (node (lf 117110136316053) (lf 1053936879865249836) (lf 891817192172601406) (lf 117110136316053)) (node (lf 1107989974287311014) (lf 8855301941074556616748) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14295916741) (lf 9372063005305799114848) (lf 14295916741) (lf 14295916741)) (node (lf 3326211) (lf 7674584206371291693076) (lf 3326211) (lf 3326211))) (node (node (lf 53330676293649) (lf 94568200896536) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200551833775) (lf 9150611980239078457396) (lf 140200551833775) (lf 140200551833775)) (node (lf 193520556703776) (lf 101165002031112) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309867) (lf 936836688792256534) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3457381) (lf 7674584212968361459744) (lf 10000375941)) (node (lf 129204361715875) (lf 9150638986443679940632) (lf 129204361715875) (lf 129204361715875)) (node (lf 1035941177349128326) (lf 1080969471201968192) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856929895) (lf 1071961172301299720) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433759) (lf 918817895927611416) (lf 7453277330577507614758) (lf 1433759)) (node (lf 3691421747) (lf 128656551526476) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412361) (lf 8412670172889455689804) (lf 53331750412361) (lf 53331750412361)) (node (lf 958517) (lf 999900281742016524) (lf 958517) (lf 958517))) (node (node (lf 18143619768341) (lf 1008908580441292858) (lf 1071971072872398928) (lf 18143619768341)) (node (lf 16711688377) (lf 9371900847131911159852) (lf 16711688377) (lf 16711688377)) (node (lf 1843353) (lf 9372063014101892137072) (lf 1843353) (lf 1843353)) (node (lf 3244301) (lf 7674611227969055965204) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 774702703623634968) (lf 2617548835) (lf 2617548835)) (node (lf 12953575585) (lf 7822284278442500816950) (lf 12953575585) (lf 12953575585)) (node (lf 15504007363) (lf 108856348950536) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 792726996127137814) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 909828290536620064) (lf 9739988966106397196292)) (node (lf 95119232770189) (lf 102266661453876) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221763) (lf 8412724209487914467392) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203907735787) (lf 5682263784414951669772) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11879456909) (lf 12080021515) (lf 7674755353052736733222) (lf 11879456909)) (node (lf 29140480991253) (lf 125359358771296) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595533) (lf 8486484175180238897236) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023607) (lf 891794094777614356) (lf 2023607) (lf 2023607))) (node (node (lf 85232590957989897410068490) (lf 123154362794056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 837768491569725492) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060489179290) (lf 909818392046288934) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211543) (lf 7674701299961603538964) (lf 3211543) (lf 3211543))) (node (node (lf 55528894275619) (lf 819738699897421848) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 9371900852629469298742) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 855771894291628040) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 130854232637462) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 828750302701420570) (lf 548899)) (node (lf 10846928735012479320070) (lf 954846689523990552) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042021381) (lf 9150449853951027707962) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143297191) (lf 891803990382395400) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 774698310208405636) (lf 3375485) (lf 7453232293481722200100) (lf 774698310208405636)) (node (lf 11745452199) (lf 139650191573046) (lf 11745452199) (lf 11745452199)) (node (lf 114362968260804) (lf 1035944469373550664) (lf 114362968260804) (lf 114362968260804)) (node (lf 202317723713616) (lf 891789696731103244) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1220629) (lf 16107044875) (lf 891813893100847152) (lf 1220629)) (node (lf 11437512784544503578662) (lf 139654620758136) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916691) (lf 9150612001129799385178) (lf 14295916691) (lf 14295916691)) (node (lf 140203706269886) (lf 7305631310497920057364) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12819112095) (lf 1080989263955099748) (lf 12819112095) (lf 12819112095)) (node (lf 96114251527134608588390430) (lf 8043735278220454035508) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 17114587355) (lf 882782497342062600) (lf 17114587355) (lf 17114587355)) (node (lf 3260709) (lf 909811792090447894) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3244383) (lf 7453340374375221149722) (lf 7158066364012550996100)) (node (lf 1450149) (lf 8855392002071987912728) (lf 1450149) (lf 1450149)) (node (lf 1026937276964839556) (lf 8486511182484352008250) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1630363545429098570) (lf 104465953177608) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81605370723245044590002182) (lf 9060286475) (lf 7453376408669798318116) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 139650862661696) (lf 11879702701) (lf 11879702701)) (node (lf 14027448523) (lf 1080989262411497544) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 828753600296828940) (lf 679987) (lf 679987))) (node (node (lf 954862087250813074) (lf 1116991672695062580) (lf 891820490707484740) (lf 954862087250813074)) (node (lf 136901614297269) (lf 981879282807144492) (lf 136901614297269) (lf 136901614297269)) (node (lf 117112082825364) (lf 9371981942711529554020) (lf 117112082825364) (lf 117112082825364)) (node (lf 3482023) (lf 828753600833699860) (lf 3482023) (lf 3482023))) (node (node (lf 87046201075363972919787536) (lf 105563317338136) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9371810785588751548574) (lf 9150639001836842729524) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15101206689) (lf 909808493555515400) (lf 15101206689) (lf 15101206689)) (node (lf 3244337) (lf 792723697592205334) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3408231) (lf 7305658338692754096160) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 105564659515436) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120437257) (lf 9150503900445091135552) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897103) (lf 999906875724562440) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187857) (lf 1026904286984699928) (lf 909828290939273254) (lf 1187857)) (node (lf 3691405331) (lf 125358553464916) (lf 3691405331) (lf 3691405331)) (node (lf 62127843418185) (lf 9150539935839179931724) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147447) (lf 7453367388276404027404) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261025489527668744) (lf 1116994971498381370) (lf 7674728344649111994430) (lf 1261025489527668744)) (node (lf 34638576050203) (lf 8412724198492798189612) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354475966616) (lf 108859503460360) (lf 136354475966616) (lf 136354475966616)) (node (lf 3162383) (lf 7453277320681902964756) (lf 3162383) (lf 3162383))) (node (node (lf 6644097059) (lf 810731500642664472) (lf 6644097059) (lf 6644097059)) (node (lf 12953526449) (lf 9150449851752004452406) (lf 12953526449) (lf 12953526449)) (node (lf 8634112179769926238370) (lf 130849265860616) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522875) (lf 936842186350477334) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205143287027277830) (lf 3506545) (lf 7305766425083811184672) (lf 9740205143287027277830)) (node (lf 11611185293) (lf 116560312827956) (lf 11611185293) (lf 11611185293)) (node (lf 8043708269824413548682) (lf 8855464081656258527296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192058031) (lf 6272559594774731063308) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14027202705) (lf 12483387450) (lf 891813892698193962) (lf 14027202705)) (node (lf 1387172460461588500) (lf 136354475212896) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 132505178579089) (lf 9150593983432754987092) (lf 132505178579089) (lf 132505178579089)) (node (lf 25233924212) (lf 1071938082556788756) (lf 25233924212) (lf 25233924212))) (node (node (lf 981871590588432522) (lf 136348502523976) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1581243) (lf 8043645206227906461748) (lf 1581243) (lf 1581243)) (node (lf 53332690034767) (lf 855780694075883568) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326231) (lf 8191237155624174780436) (lf 3326231) (lf 3326231))) (node (node (lf 10773132750418740527108) (lf 9371765728147973521432) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624729795) (lf 8486511180285328752694) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 936836688792256520) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 999903577189629974) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 7674566195271317061658) (lf 1204357)) (node (lf 12282290339) (lf 1035911484024619032) (lf 12282290339) (lf 12282290339)) (node (lf 97926681115943860034904068) (lf 1026922976333332538) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16711999717) (lf 792726996127137800) (lf 16711999717) (lf 16711999717))) (node (node (lf 918828891447050372) (lf 3473789) (lf 828759099465662500) (lf 918828891447050372)) (node (lf 16040452263) (lf 119859250413626) (lf 16040452263) (lf 16040452263)) (node (lf 114362968211596) (lf 1144030862041055304) (lf 114362968211596) (lf 114362968211596)) (node (lf 16175194321) (lf 6272586616372495335436) (lf 16175194321) (lf 16175194321))) (node (node (lf 10182836929063844724740) (lf 16643981323) (lf 7305766433879904206896) (lf 10182836929063844724740)) (node (lf 105015777091751) (lf 7084369473998944649260) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569923) (lf 8486529217773582450784) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 8781370836397368541204) (lf 3195139) (lf 3195139))) (node (node (lf 14966841503) (lf 1080990363466727526) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372719) (lf 9371900851529957670964) (lf 106115691372719) (lf 106115691372719)) (node (lf 9371954918371161129118) (lf 999876089398525960) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227943) (lf 747685501624123414) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 8191264180520473935898) (lf 2483101701)) (node (lf 1400875) (lf 8486484142194890063896) (lf 1400875) (lf 1400875)) (node (lf 56630151028807) (lf 9371972912422530613306) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962027) (lf 114361557975048) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433745) (lf 10200743943) (lf 8191264186018032074788) (lf 1433745)) (node (lf 106114751766673) (lf 15301640264) (lf 106114751766673) (lf 106114751766673)) (node (lf 13893198023) (lf 1117019159478976584) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 7453250294686092181516) (lf 2023603) (lf 2023603))) (node (node (lf 30238247673875) (lf 100064618414134) (lf 1071964475802632260) (lf 30238247673875)) (node (lf 12416639129) (lf 7822338316140471222316) (lf 12416639129) (lf 12416639129)) (node (lf 2023647) (lf 9150666049822886068324) (lf 2023647) (lf 2023647)) (node (lf 3178761) (lf 7674593213570546450452) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454609) (lf 119856968712216) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581121) (lf 7084387493895012302902) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 84664140349448) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 936838887815544854) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73735) (lf 3391851) (lf 7453250305681208459296) (lf 73735)) (node (lf 26941055131661) (lf 123156845821996) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829174317131) (lf 8486457142587358347328) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826438324327) (lf 999907975236206600) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957261) (lf 1080947482513244184) (lf 7453340380972290916390) (lf 5435957261)) (node (lf 12148170899) (lf 136353669906516) (lf 12148170899) (lf 12148170899)) (node (lf 53331750363153) (lf 8486529206778466173004) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114800375) (lf 8781559983183671934988) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416458905) (lf 1116998270033264704) (lf 7674755366246876266558) (lf 12416458905)) (node (lf 1414162721943142426) (lf 9150611975841031946284) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275530) (lf 891794097932124180) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293455) (lf 882806691967041556) (lf 3293455) (lf 3293455))) (node (node (lf 11476983971) (lf 8264952076524132401176) (lf 11476983971) (lf 11476983971)) (node (lf 869299194036617376) (lf 1080963973643829302) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1603345245797105700) (lf 891797393312530440) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3309887) (lf 909823886718533654) (lf 3309887) (lf 3309887)))) (node (node (node (lf 614411) (lf 3473779) (lf 7674728328156437577760) (lf 614411)) (node (lf 4228259887) (lf 126455917625396) (lf 4228259887) (lf 4228259887)) (node (lf 8634058124478159274122) (lf 9371981922920320254016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994831) (lf 7231790286609372577804) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812111379) (lf 13691314252) (lf 7231979454286396899370) (lf 1812111379)) (node (lf 12148170901) (lf 131956697071716) (lf 12148170901) (lf 12148170901)) (node (lf 1080978823360118928) (lf 9371972926716181774420) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 69826438225983) (lf 6493947549655459119124) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302559) (lf 1117004867103031372) (lf 1302559) (lf 1302559)) (node (lf 1581229) (lf 9150449850652492824628) (lf 1581229) (lf 1581229)) (node (lf 12913153249393756454942) (lf 1071961172771455038) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 8191246162823429537812) (lf 3195163) (lf 3195163))) (node (node (lf 15369281699) (lf 8412553050711841521688) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 8486529194683838267446) (lf 15235375299) (lf 15235375299)) (node (lf 16040911075) (lf 765702099425329160) (lf 16040911075) (lf 16040911075)) (node (lf 3293511) (lf 999906875724562454) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p36128 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140a3b0c761016d4b963b892dea5c71bfc1cc52e1816e1d5c449873f00e54b7e02f815302894b7631a8468a5b70d648c152138eae02da904d2090569226e909821890f7226c43d86b8a4e349c43d152cf80be4b3a96cc3570725489e91387aaa5af4a2c3db52d58e7e224c3b68144a5a70384968c05f00ed4b3e01f806ea59b054c070827d24494b2e02f9206a4ab0f0415a52458b4613aa912c05f248a20ec3d182170026001c912524580be1d1c3ba92548437491410d52c980be054c0a447dd90ce1f72963c105031201f41ab831302d24ad4962d2490f011c8600c80b70e421c7a961c83b0f5d4b06069850290031f8440052bf8fbe4af641d8784a4c7498c05b52bb8eb202da394c0b70e5205a295cd28d03614ade945874ea56b04140a1424786ae091a959c07d048d4ac61c583c2a55f22a43e7c89b0f9d4ab6924878aa557219c3d652a981164a9e3d7927190761d4a139c08101de09cc93852a591121f9a396c72d103d2b6e54089c702362b6a936c83b0e551bce37988998df6221c44d88988e731ce441451eb8d9e47aa444c88b11111d7e3af80b69047226c41151c585a20bca3d3c7a7238a0aba3f1c1d324da483a3e6c3c30fc61f32951c4f30d4d4a8616882f18d9e0bc294fc6c90da61bca8bad1750df54a76076923e8ecb1d9444a8740a53712f406a52998992167a902c0bd018648128f5c2d123d54a5e05b87210f514a5644987a6a527054c037529180fa02dc922920ea51f220c3cf528d8f164a2e4418742a4f3018c93c52898b4206d2943c153036149ee030927aa50b1ecc15a51eb85e247ac1ae5283914e1f32940c0f524ff16dc0e4527d81a20ef293dc0b70eb61c9639287710295493e3d4924f056549e601e806e8e9b22543a6520ba4160aca8c1c6b90df6460c43c5277a3ee1c128fdc6c923f549d68bd8848a4371ae490d8848a4e746cc2ef527180a2025a937c07d00c6074c92e926d849249ae3ce9269912a1ea2922d2450f3d499e031925ca4cb060405b808d24c71d5c449874aa483037413182b28e631944585472d816e1cc43b0471d8f361e8c38e872d0e7e1ffc92052618eb602da920d24100e5497e44187faa4bb074c10c525b8bee49661f48446a4af0414921525580de00140a1525381160abc928c74d249f22543da524d810e492e25b80d4a48f491c05b5243a48602da924c8830ee1491e3b8924591061d6a921c75d237a050a3dcc72d0f7149060048442a47f0204902523d91261db2915c061245548ee030803f01c2054c903c06f016e481c39f523990ce1e0a910d2210f3548de0c48142a46b224c3cd5233912a1dfa3fbc8930fed203605b875b0e4a1fec22047298efe1c8644a8758801705ac3bf87830e421ca43ac880d016e002c231523187aa0ee2917c78310ce2032916c787036505e60418178a4570414914c0b70eb6489e392877102891dce3b988670f4148960a1806f24471db4910c8930e7d487e0d8811f0f12487644a8764a437229c43c5211810a48428d6c0872359486639687a2a42f16fc31b91f5a3ea217290ac8a910bf226c42f52138f4602dc396875ea4230a6412a520f83a6085a906c2af241702dc904c7b3240f224c3ab5205809e025a901c0bd240302fc1de48738d321cde39b88728e7b1b4c39e8702a3ff1b648fed1f70e050ede265849682fb020c0be43b5876e033c1da47cb8cea1c4a39dc73b0f9547ae8f587cc83c307840f186c6914b47cc2d247398e72223a39ec8a50e7a221437851fba3ee46228fcc6d50de1462636987048e671ccc44c91888f7b226c3de473591121cd43f383c2a3db03d40e345ab8df616ac8f68898a3ef22948fac73d112f225c37d51f3a3ca21023f1c73d0fc547c636d8704a3df06b41e247c5914e1f12412c8250e6a227644e86faa3db226c42051eb914e1eea8d8c2f30f7f1bec8d887bea3d30f148f3c7e523cb1ccc44c86fa90fb21f435c51e389ee1a9a8f0c88b1049477e36f87128ef71ce43bd482d914e20b28eed1d90d8d476e44587bea3b300c401985d6a3af079c14d8252a3ab0a6412851d3884e125a8e8c473092d473e3808697114a229c43651cd8b4a1416444888b108513ee27d80c10a09472e36d838d062d472600f8033086109b60ec826d04a10c06180810d0265465e1fb9196a38f021c25f83f708fd471644987b2a387030406881c2a38301a4375844ea37f1ff48dec8670ee546ee03484bf2373113c30086090d8d46de06380cd006d46d636585e323671bec42691b1911622728d7c1db03ba1b1a8d6c4c108fd46ae37c815f0aad46a626480d4a34f056c2ab4833912620ca0e5c0bb0192071a0e2c1cb017a07128d2c5b5234712ec28151a1819e071a8cfc3db233b03cc165519b89ca46663fb8893102d465e04384bf08ed463604383f12319465625c919380d20fbc22751918972140a8c7c1990b6a12ec2cf518d891e12dc23b518b8df60f0c44c889b0fc945d644e87350f7e2264399888722e9462636486faa30f11848c2c55f0df620b48c1c8a7112d460614d8254a2ff077c128517d8d921bcc2ef88871097226c42547b18df61ec443a889e8acb11842b2517b914e22928bcc6c90deb1b5c37a51778a2a145c01b51758dea1ac4178517385521a728b8c2d5070e0d6a8b7c1df052e089a378c6c90de145b626b84dd19b9) (ReplayFast.packedGroup 6 0xaba3add2a904911c9603e818b06ae1e8c0b444038316018c18992b482db01849134077880605b486f9121206e44047248ff500c609f403d81d301c6062403b814d02a6054483c8f6d01da1dc203bc1050312038c0e9807b04fa018c3a18f6d0e4a01dc83c472581da48fc12d87248eb304140c4873f11261db496f4743820a062405bc0e300c64b5493c40778eb649bc12485ef0f561ea444188950e861d643da806f00ee02dc1598041087e2f123adc15301c609f4031808104b609748588051012e027c078848122be1d5c8b092e511061d6c05b84a50a7a456a3abd323094e168c3ab88930f0e205c0db82a909d11dc691f843b04b6458412487a9112a1d643da9323055e1dfc8af4725a44e09222bec07b177d05b6201816d219e431c70c90251f9201f41ab818b020a15f40b4465b8472425a2bec0e300be0d5c03e827f0f021e0c44188670e861eb4126824b000e096c2be929320b115f602f929d261e3cf210cc10503160d5c03e827f043205a21ccd27b029615f43ba87df0731086602f807d0f021e0c44188670ee21eb495a824b02a6054412d9059253a3cf20b6c40300c60a24392932f06263e5c7ef8dd11faa01ec0c580e306ae074c12687ab0f521ebc441889510761d0c3cf87590f121ed43ec8785043202dc2f784a102da15645f9900b17f23eb41e09255072a1a4c32d86fd201a1a3c06792890b3d2fe6071818b01da06645fc83bf038205340ac92791de12fe60cc8289072a1bf42d9859e97e7038c05b84a1264615f425a9009072a403407883c11f5a2c7e34f87e38b6e140a0b6c07b02d91c9614480630e4a378481590291f2e038c03e81d3031e4b349079225203a1e7c0a888831e0a1eac94e825b04911c96144806300f62c7c0c58289010243cc7ea8e25259a038c82f922501da43e40a681511e9a013c04c83d9038a16dc24b83050a6a04f221dc1990b66070a201c40308761c9486790c71c32409475d827f00fa0d5c071803b04be4aa4125477f877e16dc0e2472586264af47cb443b88061f8c201877f00f6062c21d90cf218e38647e48ebb04fe0d5c02f810504be1c94125443b831601ec0318289087643cc7ef835703a6041412687258e4a1eaa21dc28900c601ec21d8b1f86ae074c12687ab11061e7c907443b8512062c7ea8e251d7e4b34071905f244a43e40a683d9087606642d98b1f039110ee0c5828901c648940a88f4d029a43e4966905f0076018c03d910f08762fcc2db8715221a1b7c99183530eae0bb4183889321361e440e7826303ed2fce887828925e612842bb84a717f2443499a8bf181ea140a21dc0e303160a24966905f087616dc88684a725e52f4692487da88770a24979857d0aee2ff2201d0df224240dc8808e491fea3b54031827d00f6074c0718189020a00ec12f824924de1eac3d487af0bde220c44a883b0e461d0c3ac87b50ea6006403980b70566023c201843b178b13448aa915b232a457a3bfd3330efe1f8e812902b1d4240a4031828900f2097c3f1477fa6662fcc03d818b2662062c03d82890efe43cc7ef835703a604145dfc16f0f474aac126477f8512062c3bf83bf0f462f445f892cd07b2417a58fc0f5221a14f497984a522111e8e0c5807b1c4a37441ab92d9020a4afc0b7477f8512062c03d8bc50f462c7c0718bd117e20414966922520be05340cc85b3039203040b593370efe1bf444a87d9072d2c7e7128d9b06ae097c5df837b163d1e8e1448063031601ec1e08bf1020a1e8c7128ebf20be038c912803b033205342d981c901ea05ac88687810efe1df4441889511261d0c3ac874b00e602dc266808ca66f167c935c5190ae11e8e1448063031601ec1ab87a297e30a24031807b1faa3a641ab920f04be49ac1254bc5978a15bc5f886490d761c5299ac66f0e2d4cce999902506263e5a999c07b03164af4998d0cf218e3f2475d827f06ae041412f816f04964aae9558782a57b01ec14483131fbe37447ea8e9901c60d5c0e9803b04be4aa41264bf3a06244c49978bf321ad1f7e41d87de97a30a24031818b25b22f449074bf38512018c0c5807b21f23fa41ab81050f47483c0b792bd0f452f463cf88830fb52f16998856f17a22fcc1c58bc506ea1b0c324532fa65e435a998c56f17e14cbe1898fe890231f84408532d91261df2995c07901ba098c022808aa4db006493687a2a65303f40a78142a64f020c0ce931ea52f4a5c1265181810a4602904c0b70d2a4822992c06304314c8e07584a7016d1d763ae80b6a58f018c963532181ee12e406a531f81ee4c7625d80d4a4c7498c047531b95120e3454c42b98572035298cc2bb01a91da64338768a62f115498ac69509cd4c4e1e081b0a62301f493d530f82a201ba986c7f70e7d4c2e91987f8a61304140c4927aa60f4ab40db530587d24b7210dc21b016d4c0e141920ea5ff03dc97f53018ff2202644a8808a5ff021414780d488f7021c23d52fd80be02dc3ab88930e7e01cc003889a85830b0406a47fb816e1d5c3ad889311061cfc3fd80710012110297bc0b70eae1d6c44988830e7e1fec97b844088ff021c23f52fb80ce0a4406a52f988ae1392979c18b00f64bca97bc00900e54bd61899224a5e70414978c31324f5496e05b875b11061fec92d52ef8076023a976c2310d4d4bae94587aaa5d3205c27352e78d4a)) (q (ReplayFast.packedGroup 6 0x3aec12f803b01161d3c945806f02a63f22871c1b709a60ad284bd28b00dd35be0c0803d177d1ea66b78f3d1f92054c02780e70f52096c12e90970eb201bc968804121c64bcc87780f1092a026a979c45521d24bbe29a92e58bd64b7e1f78434a5bb013c09e8133012e027c01880f123a608323d4c15300be039c0c0827b00fa4b7400380410492438c3d5926925161ed495d92d105661284268869321de03c43d452dd81ce4b660a992d5820a4b3603792bf8e7e48f443e52bd83a200fc95cc24925d601ba6b7c05f01ce06046b7827b00fa055407f803d00de1cfc3a08745265a211c90e878d02d604840d98509256b15dc8c252a9808a0744953c08b254e09220b6c16d04914a269248144a1bf01f412e81d10f35196e03b90df21ae0e1475d92890cb54a4e911806ea513037412f81a31ade01f40e89279a3d21e6a1f9c3f507e61b1a86fd0d71c32038c03b819721be3cf4937c1590efd437e86f8fc8a4cb0f4c0769263832e07028ebc6e72243163438850df807a03fc0c48151099b01bc197c73f247a051210cc7950f5501de03b8219065e40ac879912103a60a141ab830d21bd0cbe10c8077099a0cbc8eb525d908a16928ebd05f061a497471247a381ba011413191d6899b01dc10c832f20521e8c75f91011c4a133487c525981ea13f2266c03b01ba062c03d827d00c649643ce92190e9a1d1c3af80730942023424084cd221a03d427e84ff0b6a443c25a869f2221205640a8880a4b309f41869258a46f1e848de814a865f08640e9827d0f4601dc186832f1d42097c12487ab251e4552197c1d304fa0cbc126824906ae097c76a47a3843201dc18687a3246d41e60a990368f47086403b907920521e8c712525d90ea3f5292cc217039e426e11c909a8f47038c13e87a2a4a716cc2db910f094e44323bfc04f0efd1e8e880818b061a092c7ea9225029a05447a687a305ca1bbc1985079843201dc186925324b2392483c88751fe91f6612692690fb149660e9827d061a45543ce9269049a0d5c6f0901d10ea3e5a92ac6ef0651494e0e9827d061a494c72491550f3a486493487470492096c94e8f6d0f0a05447fa5253861a03b40e9827d22aa1e74934824d04920d5c12d825d204249160288096a47703fc3925237a24240ac879828506ae074c86fc24d065f1eac193d28f042d092e19386bf065d086681290df218e433c1ab828504323aec12f80dd04964b0c3a98e19244f00ec0455213820a052a10cd0df218e433c03b830d1c32409410c8fc88eaf03ac3ab439983260e62907c18d2455002e03f800a8f3709ec3cd51d780f2494a8eac07924c5226e031889a8437018c10d51c581b649928dcc069237146ee07593168e3b019438e51a5830648ea8bfc3f723751c961428724848f01f4123516f81ca4be2453c4a72489228e13f9254914301fc96e489f80fe4c1244ac28925e5224e25692589117060c994488380d24c8243ec18325bd21d60c192cc90d701e49774869850649ba039c05f00e501be02f806e80eb017c03a407180be01c22f0c6cb0bc105a603d8168842f018c10b408f80f2023a124c07d049105ae03d816a82df01ec0b7444380ca110a045c0790115119603f846488830194220444780ca111a222c06508890876031821c829701840a5414580c205120a3c061028d05260308148828701840a1446380fe118a233c07f08cd023603c808c812301e4048486789b2122a17ac6cf05e90bce36782f285ef1b3c17b452d8d9a14b2295c6cd0a5514a63668528849b01f4126446980fe11a237bc6c90ded149e3668526849701f412545e38d96178a2eec6cb0bb9177e36585de90cb222c43e4859911621623e4c88b0f911de64458778909b222c426472391061c8a3cac8830f291d9e4418766908f224c909471b91261c6a403c89310c91fbe44988068fdb1fbc3f647d78fde1f5a3e1c7ef0f85211642388449063211c4184829908e20a240ac84710292016423880490c721d4431485b90ea216a409c8751025200e43a8802909f21d4427472f914e1cba42ec8a710b9215645388548fc31f84435483d8fc220f240fc7e1103d1fd63f087f4907720ec434479990761e6241cc86710711e36433878c8e3f225438f47f3912a1fca3c9c8950f251bee45186fa9103228437d487f913e1bea35cc8810d7121e643f86b88e5f21e435c40198e5e0062395c72b00311c9e39380188e471c8c00c471f8e3e006238dc71b00312efe070805f177d0e4e1ab818b050a0e4a8adc05f0302038c0aa803d177d45560319302a06f041403092368f5f06043d7500d8d9e47125fec08523ad2fe604291d486030154180426d810a09b25f9c0f5234911de0438476813f020404f409b8102026a23cc08708f111f6043847c844f019c1134259810a0962128c08504a1094e042825284ab021412a4bc5810a45fa12bc08504ad113e034844e8133020404c40978102025a04ec081013905de041817682eb020c0ba417b810605ea3d3c06722dd1e6e3d382488efb039c0c081d300f609f403180ff02aa00f493c873f11261c6c3be879b00321ebc0b5925d241e170c28783590dba460a5dfd2b900dd1ebe03d80ff02d11eb62e980368f53125427f47a3809e1e7e18281328f0b038c93c4783847240823bfc0ed0ee3020404b837f03811db613f80e70782) (ReplayFast.packedGroup 6 0x35c0e9806326864cfc999933d217a096c027818101ae02f405f806304f601f404f84810eae4b747de90bf10ea0c3417786fd0e1e491486050bda67a096c99990bd25bb0c1c96e501d806a10ca6b5c3e72039170e6b58edf00ee0e148f585c31bc242dc0ae8f048b8735ac76f816d02ba170a99ec18101ce074c031827b04924d043d590092492041443e45c3829a170a6c1cd830efa3e0a8f5c3e702be40726b5d2e91ad61e0e6f08f9702a64ccc3c150b783a609ec0aa803d0f0a4ccc39f8741246a4a5490e821724ce093436e91eb05aa0d743e8811f0f9203f418c4d6ba5d23b7c0b690b7009e014499e8d6aa16f060407381d300c642dc9a1c15320124d0c9a2c2391f794d0e13d807d04ba00fc124924f0f5649a494592bb09a201ca85bc1d300c608e4999818101ce09ec03e90bd1f7a4d0412d809b09021d643ab92d1217e115429e90b6a68309ec03e8249249e1eac934928b25761344968533f8b864cf60aa81531de14ba603b83e724f24072956d2ad0289423691e87629dbf196c812479b908e48b2395c84725d1195e150868e836b00c4106416d87ce196c03b816d017e02f40788e6301ce06040e9806304f601f432b875f108e486496187b90f0e085c126830d06aa0bbc1d983bf056a1a540da8e670b463b7a32bc4a7094a399429e8e5a85df0ef41bb83ba82db196c1f382ef0302195c0a68dd1020a013c99d81d304f605b232bc0770cb60f9c177804f01ce06040e9806304f601f499e872b1cc637440828657211a382232bc4a103a6018c13d807d04ba21a4124924f0bde1eac34986571cce0a84347870f1cca12c472d91951ca6113c02683e10e451cae04081d300c609ec03e872b0ebe4b0c124825d0f354cf63af92c304924cee12d80968e57128425384a50952399472d8e67033e01a439545778aee4ce60a292c502d54c8e0c087ab24924c8a922c4a90d2a1d7c8f3c83b0cd1437e2538e671dbf1c3c7324d69861a43bc6e842ef9ad20bba76ed0df076535a66db814f1ba135663df82f0907319242e385d504190bbe6ac8db701fe0bbc3cdc2391c110f9e32d81d300fa01dc1c2924501c60f9c6b483e7248a196c03b8839017e03d407181d304f61e6c8a48ecb04be00ec124924f0f564b0c945875300e6135c435479b832e038c0e9827b00fa0e141e993350e961cfc76e825f007621ac3cd924f00e6135c1e28d8323cd3b760cb81d300c601f476d8e9903120414955835507720ecc186915524321d7c25384a91dbe3b72913c0e304be489a99bc06f00763b2a99ac1d3246a4a54975c217049a0c3495cc355076520e61f3924501c6196c0e9827b00ee4bac41c814d02b23b2c12f803b257120e607181d304f61d6c765819703a6018c03e83d303923a642d081890b6e16cc76d8edd094e1d7c3ae9219258620e410b824d061a0d542c186fd07693b7e3878edea5d70f9c922865b266a05340af92eaa66b196c0e9924500ee1d6c1f392791d951d6e071827b00fa097c01d875aa5d7074c13d8ecb1ec6097c3c292eb0491170e11c8d6a87cf4914071865b00ee0f9c83793371f5a02fc05e80f103120414845933d1f5a062499a81d300c609ec03e82490f36493c93483bf0d2a4aec2e183baa66f0f9c32d9245266e4ce478c814d1f5a0624082933b267b0c3491b9154a66b097499a533b809e038c0e9807d012e096c3cd83bf07021be41a9533982a23eb299bc3e7248a41bc999933584724132955c16925560932847c35502d14236183827725b9170e253908f0e1e42321f3d24501c6196c0e9807d00ee065c07685c3029a4cd41f3929d04b607041df879a87cf038c1c28f6301fe35e41f39265a60642a2796d1af04191dfe94580728e87131c8c945c38b864c0c99990a92666056479687431f79170e0cb92652666074c031827b00fa35e43bf85c31ec54cce071827b04ba4af293cc197266535ae0e9806304f601f493c825d1e5a35ac2e1c0ff0f0a00f439f8741246a4a5438d921d042e499c12685c3023e048436e83592542142c39787baa4f3038c0e9827b257a092479687ab25161e12922c65b00ee491493c80dd1b3549e60e9807d070a366c6ac9278a48b37d492280771c7a4cd60768197029a4cce1e981c0a6530ed41d986e721bf0a8438843e783a6018c13d807d04ba437c024886904921eac3ca928f0e4607e40fb82170b860b3c36e83c50fca212c43d83e70bb9491692280dd2652366a998c3e308854ca69228df50cb601dc981819703a64ca46db926f1c794ca613d8e0904ba09243d59249014603fc991c1451ba14c863738710a48b196c92293209ad335a4757927984be49e2990c1d304f6366c12f82490f5649246e89317831204140a2530f8086022a922c65b00ee49146fa81d300fa065c076929d04b61e6c1df81c102b238f2922d2451be9493e13d924f04910bbe0e9827b04ba21a41778248a48b491432d5305902e1392981c05101da4bce13b8096a48b36dc07692f304b609749228e08a5f31c3c99b52f381fe074c13d82490f5649246e881890289486e38782a107750bbe0e9827b0f564a3c10b86dd0f2a1d9c961806300fa0bba877d1550ee640da395c2a101a90bbe024872b03ee07e409085c305de10242ee850b243541662f584349f9320b42af47a986aa0efc1d9465b8cb641640738e190f52))) (q (q (ReplayFast.packedGroup 6 0x1dc6b4832f0a1e15dc750803b0506074c037873f252a42322bbc50f206203bc149828307a208d481092cf0aee1cfc0bf93348aef0a4c141807d00c64af4967825b0e7e0b2c4239335207a067c81f450f8a1e3eb42bb823b0a1e05fc149828307aa3ad22bbc23b0a1e15dc9328fac8aef06040bf829305064b3c39f933507aa41ba287c50f1dae15da32dc4a7108d15de2bb838505463b2c837865b1af2462a76bc50f0aee0a4c14183d5032e3ad699a873f266d15de0e982831dae09341aa829307a2426c11a81d305063b5c12490a900fa018c75a873f0e8a211c99a878d033e41347de8577217d42a601f82611d324b647574eb5a59e01bc01d8eb4a1370f441498283032e4cd41d982350e7e0c3496790ef1f79143e84d828321521cfc0e992950492096c12683550e8a1e3491a9155061a08ec83790cf1ec635e428750cf852606c41df9205076515de0d981050aed42a6967823b046e42a284dc29305060f540cb9245259e08ec932432f865e3fec03b508d84920984810823520613fee11d90309dbf1b9c2c687149db34adc046432f9ad23b0c19780769daf0a0c03e80630f5649a4945928f257601bc96892670942010401d843f0bde3b5c8c98ed88a1f0a0c0e9807d00c603fc01e806f0e7e1d14996871b0f1a05ac0d9850f1ff50cbe1978edf1fe90cbe141908d244a0c4c8988105065e08d48584d699d8601dc84d8d691bc141063418710a07b12d425390410d4640f26b4cd69017a03cc07b8df51cc637440c082930506074c03e8063020a4aac1aa90cf07660ee41869037237a1d7425490dea19f0f4471e4e6587a20eca6b4cdd11c7a0f44082818905260a0c0e9807d214637d495583552646092412d82cb1ad20ecc0cf8e65241e12d42538e670d46398a860d23d245942de33786469f5b06040c48faca16b0a0c0e9807d00c649843af928f25864baa851c19707aa0a4c14181d303120414955835507660c34877509b9bc23b0c72492c71ba142360c581891fe94196240808ca0bf16f42f0503981b200ec037502b81a613f2814c3bf07ba4cbc1c95025833e0eca7fdc05f256a211a76fcedf0e7e01bc00280070e493b7e1ab8285265a4a5476f801304993d3637c85569dbf0d5c0c581689d87435c75fc23b00ed360e149819f263d195e0cf865684330744124821903f135ce0d9878d0e4d35ae2e68648977f0f8c22040918ce2035203bc09100ee44623bec1b3011a1d343c44077812201dc87c475987e610d232dc03b177d02de26480b68caf0a848d444cd8b8e19221f3c7670e9d01de26681d304fa01dc12f80910cb638f203bc0912062024476583e7099a024403b8e3d0cae054c7f446578cae3fa23abd28d0365195e32b804f2666060407390a90eae02fc05e80f122921d6403792d10082115489c92ef22811d66073807d04fa018c87147578cae013c0c080e70eae360c12d809b092a1d646b591388eaf0604073807d04fa018c8a4933d04b6026c24087590eae4b448a584550a7a450232bcd790efa3d8a05bc70f0cad024605b8091219e43cc0e982831d8638bc32d82611dbd1d6e846811e8cb700ec06c92a6812302dc266827d0cb6039c04890291d42074c12f82490f564a2c7cb8de10076054c037409181221d6c75f8d7302a63f526b9c03b1ae606040738bbf00de1cfc99686fb0fae3f54082887522e205a23eac2d106b51d6e13e81d30faa00ec3ad47d59d32054c99982391d6902460488e248ea7122404640919e9a37443ea8039029a074c073827d029e366c6db825f2552011c1248e091ca64b0c18385350ea604e404880331fbf12042184f4d9ba2074c13e81051b36097c99182488fab074c13e8d9b0eb7039c12f92a68cb7133405b865b20523a840e9875b1bc1196e266827d00c602dc03b83e71d7e417c06e8e250cb63f540a683d3032e01ec0c481511e9a4a0475f803b221a1f54423873f00e6115c22a91072212015c1f78535093610c23eac1970942494c25484a722224be4887465b9c4a00ec06e806f0e821d34045826321351336812865b218d02de03b80b7205638bc3ea9065099a054c7ef44cd81c206047ef8105099a00fc76fc239214535960a291bd0e4d1f561e9819701da1e0e0af81c082db12e427e40b780ee05b486390291c4a038c05b8f4d1faa0624082878320be426c0a9832f865e4b3a3c1c19724dd170e3ea88310abd02de81480ff1faa06240a880b682db170c0788edf03a609ec03b83850f06039c0b68d651bc242dc782804f1f2e054c43a81830622360c12d809b092a40e4020806f0e7e4a548ad824c82db170c078878301ce3b7c0b6933f1ff6054c37c90b504ba4d1285ac1d304f60924434924f0f5617bc34987950c62176411c8fbd007e07e27fdc04f030203c49998d8304b6026c24a93452666039c86082392169360e07380f103a6018c13d807d0492493c3d592690d264a2c92492bb00de1284002804109fe125443e8ffa9ad701040374783a3d64ba22e1c5c301da35ac6c18782a2b70d7485ed283112d360e2e180ed1ad63b7c03b816d217a05746c150e38e7e1d143a38847266a1e343dc83bf21c5430602092d49b0705348ad8d83029a035c13d807d1de2041486084a7241d456e05e80bf04f6456c3c283bf248b4cd439f50c19f0a4afc06b92d108aa14f47bd50bd8302) (ReplayFast.packedGroup 6 0x220444e882922614ee62848528a203021c04193b8a18f2314478811b120d3f56120846122023f5418990c6a783142408d93bf8a524ef617993bb8f8620aa9dcc5130ae14ede2ff86c6a76b21fc39b86968fa7218c3e9496390fe213c2ee487390e621fa4a4c8630c7124f64b18949071624f24b1c3870722258a9d9c5c50d8d4ec68fa8638a75f021c04290b6a75b16fc2ef43198dae0c629ccc6d705aa0c6239dc7c327310c6618c86f10e7622429d5c50309354ea616891b0a74f021c041926aa74b0e2c8fd53a3870e47a29d0c64d0c8d4e7e284915fa2be22729cec8250a4d1a6e34d91e510dd4e6e33786a6a7332244378494d8af225329cbc05301354e5636791e4a3ff197c8ff53938482225c941835aa72307940f386c6a71f21042d4538d80fa09ec3af446989560fa4223930108d14e2e03181cf0e354e2625783e9270f17dc2235385a1f211fa9c1c07f095a211a9c0c289032649829bfc0dd01ce362a9bec1cf03ed4dee3198252a6f31b64381537781e64dd60cb80d4a6e703cc9b8c19901a94dbe7b284571ebd4db6147826726d707641285369832e4d429b3d06d222e44bc0cb829307aa0eca4bdc5bf0bc125969b38965081e25ea9b3c413081625c29b2c6c926c722648bc53618552462a86fd0df22f13b5676a84408ecb047c3b28070a6bf131c388535d81ea03b4742535b84fa0a047a151218a7a0fec388860d089d0d861e9830d0d7e057c1b09120a6b300ec242808ca6af185c1135121832e0ecc89080bf03914d560c4810502d14d4e11c8e00a6a30a4c1d9534fa12e1d3a9a6d2b701154d2e06c803b0b6a419427e53498472382a9a3c085053203529a2c11106de05f42cb83b4a68703f40828e6ea6831c7c3a0533f807a01ba914c06124514cf602c8036a2430ecc1da82a122414cde2c683b4a66b0f941f19128849309ec0e8825d04914cce92882b2a5ab12fc96a532f9dea14f477752478306491c0a4532383360dc414c83b2a63b0dc45fc52f98a8e10c23f3d1db0fcd4bbe120865122094bae2de85dea5d317f442a8848a5bb16a496cc845115d04f60858174826f04f400f81368a0303c428052d587ee113a430c5dd109a2182963c6cd104a14b295ec2f50d6a178221bc6cf10fd10be2178023086d4ad643f87370d394aae029849307e210c2954c7c305e14a9e36185eca52f15e42d4527f9046212c2ee86b30a4d49be289853684cb01e403e8264a4db109c29b526584120c2a931c6ef0a89494e167838d0631493e43f88630c75491616c830aa477109c2f6522d8dde0caa910c5750ad9483e36992058d921bca8f5c5c70c8546a6239856aa2c321042d2482f905e457e8f08528a2b70a641dc514b910e1bc2898c8890a521abc3785119835a16ba888c6ad0bb9442688482f2a21f10042ee510d8b96172401b51098d621bc2883c5130ad543e628c856ca1e716342dc50e38cf6035286fd2a5078909961548264a19f0a8434550bf8dce1c52858c401092d428e367889705a24a0c1af509b83b2094a846c82f11121bc2837c4bb09f2035281fc6e70e3140a603187ff24be4864930800f2649408603f84af108d3fee04080ed01a93fd62fe885b10f13e5e02980988887110c98680729edb066407a931c9e0b018444991bf02953b6e91e874a9daf17343214ed5a61a01c2761cec31bea03647574ec381c2036c6cd45958b2a3a8628c856a9d331b9c3894d698d420b2a3ecc18f0626050a3d6c5190b0e15aa392c0df008e1224047457d82ea05e4089856a814309740e8924e80ef01dc0509020846b49b499240a1814201dc761823501ae35a407080e501b23b5c3d6857d0e4a3eb47654725a0de15f62be8ea11f5a3c140a88f968afb0f740e9857d1f5a3a640a681050b6e07240cb87251da915f60e9814d0b6e07240cb857d1de248ec7fa47ad9db640240a88fad1f050e6601d808c846b08d403b80a1073235a2351c6a30a051eae2ea87ac87333b5c0a9823b1fd108d603b8ffb00ee03cc76180a1029a1eac931807701423b0c3d582350476426c0bf819922620a0c0e9806300fa0d5c997914b07323fa23d5c28303a60f543ec423580ee02847618d69211a03cc0a6823507aa498a11ac14d214608d489881d30e4a04147f442358506074c031807d215205fc0cc87ab22be4584253875f2586092412d929d1daa08d413090b08f570a0c0e9806306ae40fc12687ab251e3db481450a981e60702851c28303a61f661ee87d922610e660828398a13703cc0a6927ea11b08ec837cfe902a23d8a814d009094e402a7b6c31322a915f608281510e4a3db21ccc3990af91f661ab87d920510fe61fd83f90d8d413603e8285207e1d8400b8801088140fe03e828506ae4a5a81ed2690499028603b80a1204308ec87c4fbda4424c92050c07701423fea197c31301fa45543b9814281430cbc6b480d900ee028411d8eca814302841978d6901c201dc76b8fad84ea4a7275fd32f226102861978d691d8601dc05080e11d7e3b5e11d906e9d7f08ec8518fe89af30fcc21840a1865e35a407280a1014a3b0c03b8d7904763d8c07f803d2262074c0318357049a1eac945928f0e4601d493383e1087a17bc8a08eb58972113a6bcc1d322be48ec7c14d6980ee08ec71e45778cf21c42197c32f1d7e43e2287c1cf259e488410b432f9d86)) (q (ReplayFast.packedGroup 6 0xc4c92148ed9f221bda472c37d06fe247447688e511fe1bdc2138887121e212c49fc1f30bc5233606480bb029a0724a1343e7811a0f9c090486580f201fc45c8d95092638f2271d2290a9622ca269c28b04fa390c3508e26888750d471d4417802e001c2214337808201c420d87f30e8104fe2d3813f0aa20cda204c5bd0bb90cde317942d119904fe012801b029a1be409f83370a9204e416bd421284d069e03481a708aa115c7b841a780d236d42288db2827f152437c8029003650c431681a7086a04fc4b789810812262a09fc0290036169c31684350df201743138417116e24fc4b4897112e618bc10a821312ea138c2698dcb1c72050409f82d6882f13743178983132e10262078e3885af105c2048720834f169c07294310c5a1be4014801b086a50dc45b896f127e25a44b886270c5e25cc4ba86dd042a084c2de84d3271e1b3402e8041081201cc39f88470e36069c16b850d10ca16a2a1cc141027e1c829c7cfe524fe054c9c7543780d250d622a8457226d50c637c9431029a032405d80671f86054c0e19052a8671cfc3fb8440a863019c708542f823614b2a16c8d509ba237a4b6d2cf0e7e085442343378dc60cdc4b646f58dea4baaa15d2d70565473e36c8655239d509ea13942b1b5e053c6e5542ba84e37b2a14c025003604d2a13d42702a6055477554279e2605447d25237a46e0872a12cdd3029e36e2a11c1511fd5502e0a990728b4f169c0a6940b2843032405d81c2a817169c37c80cd0176502ca07540d82a2054c78e525d9baa37e40a78dba907f39047f681511ecd169e92e85a70aa2235447186d90b4a20fc8bd87010caa18bc46f5151a28a17dc8a8525d8aa2236430f8549281922be382925d115d507e1c691f1283b0f0ca0dc7ed1161169e37c85a6a83303f4914541782a60554779497d92fa2302a0ad3bb2019504e03383a928230b8419845a78a92169aa04c0691fce38ec0a9906c8b4f15442d3496d80ce259616c832c8b4f033406480bb0052006c313862f0c5a140c21a940d281e068c0e49409019a02ec281806900ce35ec7f5914321b238fc89d896508a625a44b7893f12e625b42d386dd062217cc284886590ca210aa07cfeb1c7e054c838540d919a235446b916111a1259671f806922860334065913b08a625a4313862d12e625942fb91d10d16453aa05c62f0a0545867c79160a7ab033405d93d4a813019c1d1824a80131d143fe8455088200240385407a4460522a02c27d2051500e13e889a8e3b1c74992540184b24ffe1bd8252a7fb073c9fdc28b26491dfe272877f10354fe68db844ea7ef131c22753f58b9a192a9f9c70f0d214fc624993ef87e211da9f6c0f307aa16cc0e353eb8dd21c4a9f4c28101ba4982407c4650cce20ec40753e78aba05ba971c193051a4b8a909c18924254f9603081910ebd4ce628d83ff0d8d3f56141821c872b1bf43878e4b07820e522cac18f029511ae235859490d30624082814f26710aae2fb807f0c6a074c44d932510d21e9415587e10ccd26960df84f50b71261e261863d07fe11e22e1c5cd0d621abc76b864508ba08fc2e1835a91b721743dd48cb94fa270c08d8ad69193019c46988cb1192236c4678fd5118d25f6476811b12052556443884b0bb92516065802704a6019c4988945134a25f44c38fd512a94f8e33a93e18dca1c429efc51127bb1bbc36352bd881e4af429586b30d6e17846f482f2a57b209c415884f0f864af29edc6b505e94f6620793d38b7e17729e4c6ef25514efe35786b1277d4e9e37483a30e294aa628c856b25aa15127dec40d0bb93e3e207927e90cf11cc24e48618b7e218431b4815902a219a77cc64f0b8218da75ec38d078935ae029809e92a7021c0428d6a929744fc7218453228d24ee36793c8924b3844869845321a9248e86290d70c6a437248cc84d10e124362df85df0deb4aa4429407780ee1bd44ab9365127524267de80728deb01dc37a854d0c5e24944a9894f018e02e44a5850309ba02040428ecd21f6097c130911b046e42aa03bc0770a9a241e9ca892080ef4e5403b892092031b742e091828f971b943e548fd870a1c4a479c6cd05aa0e449c948e984c63af203bc54900ee031c05c890d11d23e3c27e48e9920e1b3445288fd010e0204017801d09ba135448c89010c5210d424c4077a74e23cc491890927a6021c041808500ee030c05c802b003a15742a48551038604d447488c506fa3be2491c6e11212152447482d50aea243448385790d9a248c38a838527254f5e26b8696a7ab1a7c28153d3818a00b43138226a7a313644524f8f810e0204017801d1f1e031c05c8087010218a49d553cfa3e616a29e6c39125dd4f2e20985dc8d731ae44148526a72b1b2480ad1e52023221c37b4fa18de23e469ca88868deb1bd41bf88e89f1f10d424e473b8e760bca77ec5df1bd3213c3e048f7859e0bca37ac6f511ed245625789118cd620ec3af46f587b20d341a2834f12421b24043808511e623c437a8241122a133448881f327911bd647886c91bd240343e188910de937a646280851dfa3e840a88de89dfb053c0aa8dc69df3021c04280831df2133448a82411f223bf40a790149df323c412d801d005a020c106891103e63be4808814f1f1d4f263df92a0a78f021c04084f309354f1604380830b1215ba9e1c6c92263) (q (ReplayFast.packedGroup 6 0x174071827d24160acc3da874d10d63bc673881831cd924be06480bb00ce01740128f351dca3cf473a80e326b612ac01d892f04b60dfc8ea8175038e06240c19012925f019c7a18f3d0196009c12886471e66097c31a892e9dcf032405d806700ba0dec1bb81c71d863c3479a8ee51e7a39d4070818326b601fc255803b23aa471412f8efb06d63cca761c05d1d863bdc7ad8f1f1f0e3a24071827d02a6060c03f84ab0076481a761c05d09663b9c7618f191de23d5c7418153030601e401d94009dcf17dc14584b301960174013807f07d2203c319863504a63b9c73b8f451e1e00ec06c815303065006037928b27d125c618d80cd019602ec0348067004e25c47b28f611e6e140c27e84530d2612047af848f27aa3d8c7b484ab07d20a2c2fb880f0c6618d4a008f4692e325c4a21c15b284125c609f8971029a50242298557288314d4a1fcfe5287b054c8355405a80a111a4b8c31b027e25c4a1dc8e1239b473437b5437890201a4033805d08a6010486a8fe720da0a2c070818300de1cfc3a090210e9a4504248808d1d9150c68a1933f88a644ea4b8c31b00ce00a4012801b004e152c844845312e2453486c8feb20e244ec29f853901c2060c21a90590bb2179485586c7007e4b3c0e7873f0e8248f43c9887d029207ec082830d06260bb481982eb06de44ca4b8c453019a02ec27e933f12e14166014801b20b125c606680bb0a06114c014801b12e2033405d850300ce01748698fe520d64f5435280e1030644fc88a806f09660a2c2fb928b24c24fb6a028011088d4cfe05d801b007600fc99f8ec725e6429299fc029003610d424a85eb1d65422606680bb00d2450c7f3906d09fa0384467902f020a21f48de874500de00ec0208ec9092a44da467c0c9004a006c09e837902750c6e09f806900ce00a4012801b004e137c399831b1c7643547f39145286a233c7b085350aae469c21a814d0a7e14e483685d90bca17ac0c186c7214e00fc96781cf0e7e1d0491e879310fa05240fd8105061a0c4c176902f05d60dbc89748cf863601a43998e3b228a3f9c03390d509aa137c26e80c9022e054407e90890e7e1d043a3923d0e9a1ee43ec912f267e3b24a1888cf27da0582467c73300d20c6c71d8fe702a2045c467543180d2019c86a80bb0036445c9a2c27d26760aca99fc0691c764cbe01e808ca4db43dc12f9116a11301a471d803d1fce054403750778076406e9a7808c9e0718ac219431b90d2115c399813f00d20c6c0a68f0328423e447fc8f4b82a641ea781c31b029a21a43998f03284225ba781c15502a64cba4b7c0691f56054478b431b90d2115c39984cf09be13740348029003625bc467854b063610d4781431b8636115c0348f03834e3fe40af803d01fa4b3483d431b80d2019c0af831b1f8e415c79d803d11bf03f4966431b82be17ac2f285d900d200940138347265e3eac8038fbb007a14fc29c81cf259e1b1c39f87410e8e4cb43c987b903f60bb446f8ff306360bac1aa836f0f5e3e5246fc069114608ec7ee43478bb201a41a388df04b63c0c034873f0e8248f43c98145000a004c07e81f91e55237e03488df0e7e3c0e967933f1e55237e034805d004e48f40a28149001a03f40828313108e3c0c7b58283263a3d2a1a3c15f019201a401280270162063c0c4818320ee412c80d90890a7e14e428786c7061a0dbc9a2834705d5233e22b84d509ba04fc47088cf0dee221c442884b22f6237c46b85572313144493648df91be102446c91890c9a19d447186d30e01462603480670dd6186c870c5bb0bb93986239864292df21a422b8733099e137c26e813f02ba238446f86f7110e2214447882322f621142d488b3022e132c034806700ba14b4468853522ce3fe4870890f22a646244b788e2921f0c4c144924690d31ccc0348e5f2862133c26f890f029a05740af8db51be601a46e7818301fa019c70b80cd01960324914828b05060a2413e8e611c46391c716870f07a2167c1dc855906e221a46ef543180d201fc03d8e5b1bbe355e2b48972921f01a439980c90176243c0e18df2921f1ccc0348dcf030604fc2ab80671c2e133c26f890f133236d407e814f09c60a2c13e8e610d4238b2487c13f00d21ccc6ab84dd202a26a2399c4dd121e1ccaa09c3d303911cce09f89a90dee1ccc4434e078c6208ec11c85ef1c56381c9c7c1cf28051cce39989a89f23057429a85569cb3057c0e449838da61bca487c45108aa133c26a84df09ba04fc06680c9004a243c71c8e5713063e442cf8e5902ee377272cc6fd1b9a019c70a805d00f6062444a8e450e1e396414585f712213e46012801b0a2614dc3cfc15d0f3d2666012801b0f3d260e22884551b9a155c8d5814d02ba14fc6f881a7030603f40a2876f0eea4924404883b0f16260c2ac88691bba15a4729899787d2118a4c1cdcd0306019c70a80cd019200942cf86fd130637740be9413036224741df8e452436396414585f70cd5260e03d889524563914145870f1cb125d60c4922a92e703240128176871314242938821105a4a0c2b087af03620e241ad490f8052006c48789718c5610d249bc0cb019224da4b7c70f04761a9a49bc3cb0775247602e8313051222d4923490f88a213544874913926224dc0f98998921f04fc48e88ff0dee109c443890f10961894204891292d3) (ReplayFast.packedGroup 6 0x140c77b9430868f07b41a38e59027e01a48d38557029a057471d9435211139660f685ad0a96235477b9421281136ee37794108bf307b40348f18868f16b40f683470a6a04fc014801b086a22ec034806700ba3e448d38e3b281243547f3906d01ca060c82c90a7259e1cfc3158621247a263c4c6814909a225b21a3c1ed0052006c2fc8435019a02ec09f83471aa318ac28145f98a6a07b21a3c0691f22450a0f6cd5103da01a46da8eef0b5a0d1c46a815328423c5a1a3c5ad03da01a42fc8f7d1ec235442a5814d00d236d407281a71dde019c79d80290036416421a85e5068e1344315898e9aa307b40348db50bf23df422b80e5034e3dfc77785ad0b663c5c0c181531aa2155482c8f2b1b631d5c9674d5180d236d47778f7f0b663c5c0a98f610df223842a388d10b1a238c94f8887104614b22fcc06903da3dfc2d885ad03da132c06680bb0a0618ac312898b131a04fc4c886d50de2223440184590802103c4c083458a2214da0f6c1ed08a611542d683451aa217e47c44d51819a02ec033850327aa203c7b48f370bee18944c645f988aa032405d80671de63d9479f85f911aa054c78d81c907a60ce47b78313128117e6773834d047639647ac434583da114c22a834487d7188421a434580ce0174014801b0a8e0d147c48f411dea3ddc2a785b725f2416478e940d091e3cc407092cf11661eb47c2803f039e1d044b983e91e12041438f43458a8e161c2d88ef31eea41642d98f2f12e63c6c78380e1282e04140f8d2bf259d07b60f6854d027d07b62d68dbb03da153c4c888bb029a019c6d58da31aa236bc06580c900ba00a400d83ed03e236e40d384a50a9646ac21a85390a7e369c2f286c7030603a4487924724560c446d8830d1b4a36f4387836f077907c60a68f3302be369a0f6c0671b56368c6d785390a7e07b42c685870b6616c46d38db9030603a425283ed12e6369403d8105112a49ec6d8830d126d07b60338dab1b4635446d780c900ba22ec46a89911e3e36e425283ed1e7a3d0c188875f1b7a1ee490c83eb0bf210f4378888f0ef6055c11d8dad047236a40f681cf12b6085c1e0830d243636c20f6c8bb00ba0efc19c8345055e250449a81ed03e250e21f5c8bb07d626327a1c0c9017603a40758da71b5a0f740e44f3d9b46032405d818f030636c4a098da687d736bc1f680671b56368c6a8805d06220fac6de82cd276d0fb60338dab04fa075e11d8dac83ab075c0ea872e87d7498492f8447002a0fb41f5927b062a3cf2188c5f70516498492f8447002a0fb41f5927b062a0c4479ec6f10e5e2212489c4010b7617942ee898a8b5b168418d8913027e16b46dc8daf1e3e057c6d3814d1b721684799cda30306033405d850300ce36ac0348db500ba1a949ea8dad1b7a4d6c07384b30bee3ca42238011002a48a2794c7fd24be46f4930800d02893c7e06680bb09fa140c0338dab1b4601a46da805d0aae1444a1085371b4e123c24a81831b6e361403f84ab01b61a949ea8dad1b7a4d6c92d45ad8b42244c03485ad1e333bdc71d4931804a006c1be81328b5b16b449889988b5b24c409f831b122616b406680bb00ce38fc7088dcb0a06060c2ab853527aa1a9471c8e431c4e0f8c25985f701ce5012498c13f0636244c06680bb00ce057471f8e110a064f544988e428ef31bdc47045ad8b5a210c3bc815711121bdc470815d02b637b2787c0671c223e4470a4e6b83d6019c11e49318bee18944984d5b8dee116c402888e8fbb08ec71840ad9ba6060c0338e1b039e356c07380ad072b09f402e92bb0ebe500c38f92190bf217cc0838109042e1cbca1c88850de22382056c0671c3609f46e98183019a032402e8025015a12cc21f84ab1cd64c94731879d0f421c7c3ee81051bc615a42cf817d06aa0e5277dc07b238925c60ae80c90176070c83f4913922625c477bc15d1331357e14492f4934318942814931a39a2682489c31b122601a46af88a4925f1244740491392e20c6c229880f1eea24bc49889131dcf08e479749139d863e2409f8e5906fe47341a289129cb3019c79f827d01c6073c77980c91cb23c6ca0b818310ea4b3c97a830d0e7e3dbc91a921b264a17dc7c54e59819202ec72c493180ce3cfc09f80c90176176421385eb1e5e00fc0e7893104b607e43ca87930f6e1d0411d8f5901c609f4157806f077e06b40a681c91e3524c605d801b01363a1449882631d8708ec7ac4931a39a24c2497c453101e3dd40338f3f1de604fc014801b004e155c8d5843520b2053478d85d91e5e03840c1803f259e073c39f8741247a1e4c11d814910fa07e47ac8313020a096c12e8f6f1e0e4c747a7480f819a02ec27e84810a061a9434993d500ce24bc79c8f791ea612cc761880f1ee612441bb8e7f00f2072c77b826304723ca2407c0671e7217dc14584b3019a02ec27e84810a061a4c065802707d2203c319863527fe3d22761c0671e723de42fb828b0966120434980cb004e3b0c7b983e9101e18cc31a82591e913b0e0338f390d4a3d4c0718f790516120434980cb004e124473f80791df609447a4825f24ce49c4435492f89021a94349848f092a3b9c4978f0f1d063e1c03c84b31d853c3e773807f09563b0e77d8ec31dff057ca104efb819202ec02e802504b60dfc0ba81c71dee3c4473c8f5b1dfe00ec14591c49def))))) (q (q (q (ReplayFast.packedGroup 6 0xa400d843511ca250c34984e10c6217bc11c90291b52111c0e780111135250e1f68da30322033402e89431b4e03a4274881710664e0c423857f1b6e01e42ac93f11b09250e0af854728412396014801b086a0c440fd84550df2120420080ad019202ec2d085a31b4e057c47281c883f70c4405680691aa2250c7be81fb0b42168c77f8f1683f701a46da895d0df23bbc0c884a701ca019c79d805d0052006c4ce895124c21d849458795251e207c0fd8433090213a434986310bde08e499281cf1e5507ee2ec85eb1e5600fc0e792cf03f6469410b814d05da3c5c186831306a60f4c7b5499d8ab201a46da895d1dde064425380e500ba267479ec761107a15fa798c1cf042d267605d8069003601e403f8e811ef6124c04c495d80ce01a479d827d04763d524a8c0cd00d201e403f8e8127e23dea4a1c981062124b6496895d12a226744a18f1f848245c2784c6550bf51ce639c86f69cd701a46aac6c10d7615126a8c311015a35444c080690b6e00a400d8db51dde3c5c0a98d55086215544604d5580d236d4777815301c206442d08481092a3a0401d877c9aa301a418880ad0aea033405d84fd091e26047778f7b032212b46a8852f0ad6152c0348eef1b6a15d4a108f170a8a054c37388d311aa15e44714d5180d2033405d84fd1302125474086f900d236d403c8eef00ce3cec06680bb0a0601742ab814d1e1e1a947aa4311819a02ec034802900360c446aa8431086a120424a8e6b1d9235440348e3b01b216dca0490769cd70c446aa8f091b5e3c7c06680bb0a0641643528e6b1c053c2678483110052006c6aa84351e3e033405d8d509e3f153ca144f09862200a400d8d55086212542478481015a033405d806700ba3bac79b8f631cf6064401d80d920b23c9c0f68f510d4a140c2db8161284e1eb44b988d31cb315747804d55862202b403485351ec23bac25881911aaa3c4c2db854b284135560338f371dd636bc06680bb00ba068c0a9816111663c3c2a392e71ea10c4603483110a6a233e6d78f6108aa3d92188c0ad00ce017478484b106223d9471f8feb21b2064482c8e592156503c838803f01c201bc39f87f7247a052443e800d002a25b42234311815a3c242ba84551b5e39646f680e90b4616e472c8ded1b960644014801b086212044328d5500ce3844258805d2852233c0a685511bb6243c4c881050622051439e8777107a160a784c0ad00d23d848a18e5920da168c7844e5982b63962784c0691c765024784906c9e3b1b1435f85449e331ce42934f0f81c609f4783c84724521cfc002806e9e070c4439e4ef5804a006c1c081329cd317dc9fe4e0b83a6226a6d8cde90bc5266614192669317098c9a7886a82b305644cc477b86f605d22fcc7930f6916b605d80cd09fe00a400d8f02860f02ec00d809883db09f40e7826303d909a605d801b012d07b68ea808f087e1d3c947932482af032c013825b04a2055c6c6825d1b21055e12f82631bfd02b605681ed02ae09a42d88ef71c8109a60ab81ed060e09a47348e4108a2057472c8e5684d307b40568157060e032c05d80670b6616b422885f9029a05742aa8e111b9637b44678ddb020a1dec1458283051209f47218e211c6e389c13483cd1ad11dee2288e390052006c218848110ca03a46e58183094a48a22fcc9991cb238e22d6c15703da02b40f88e3e860f055c2fc41f182ba3b3a0abc0ad03da16b40ab854708a6115c200806903e216c44c5914483e301a4012801b286245ac802815d0b6604e4843830701c2054c0c18db12171055e05681ed0b5a01a40ab877b0b6216cc70580e11dea05742aa8f07119e3c247f59033020a41640f890aa9e13038403484551fce060c82c8db1214d3c1ea1a913a9deb07b40568ecf8a8e50a2705c06913422604838845520d9268683d845520fd1dee3bd89a108aa381c7058e598a6a50a2705c15d02b641ca703d1690b6e42024d0c06922ce45144c0c53513151dee0ab8069004a006c070877b22ce4514803853502ba060c09c83071b6242ea3bdc15708aa1dec2a38980931f08ec8934981930244f44c5c15d285126060708029003610c424084952852057483b8ece8ef703848b4900f0a6a060c82c8db12185055e012801b029a055c1a3c5350269055e034815708aa459c7fc85b31e95055e0ab91691ffa16cc0a9907e82af16c42db8fff02a64202056c1ed0b5a04fc4c88347015a263436a86f1110e208c3bd84531dee055c2ab88d5284251020abc54b02ad1dee0f6802500361e7c2d6813f132202b44c686d50de2221c411834703da019c70885f71c864f5471f84511c7214d40abc52d130102b61a385ad027e264445d81ed019a02ec034806700ba00a400d8e59015a10047c885351e1e39046e591a70aae10d43758ded029a18742f28503131e186c71f84e10c9a12944878e370e7a1c3c4ca40ad83da0d1c72c80cd017602b471c8451134238fa056c5ad03da0d1c72c813f132222ec0ae88d5015a3c3c6e684111caa1294312898f09c21bdc447877b02ae060c3108e068823033405d89a0815b04fc0f6815d00d21bac2ab85310a8a16b446a83471cb2264431286f7111e1dec0ab86211322263c37b888d0e6e033405d850307c6114445d898b082208e434e80ad1c153966014801b1cb214d41f54e5988aa033405d80690c4a) (ReplayFast.packedGroup 6 0x17bc2fb86fd118e390a0f8c1fb00d20fb40f88db492533bd413443ed815a01ac0fd83ed05f524766e684511ba5069e0d38db8918f1a7c34743ed87da07c46d143ed847215d40d185b90962061c2d080bb0036231c11d8099092224740f8818700ba36a41f68dad1b6e039c03f89432415247605d801b2675231e463823b03e236b2463c0e704fa1e7c0268ef71b650136064805d004a0f8c463837b070226040ba8da91b0a36940e7804d00f24c24a1c922a918f39ac2a385ed1252103c495479f82ae0de44c08da904c6361217dc1fb00ce38440f88daa83f702b42ba806900ce07ec17d84570f3e435479d8fc721d6057448e85b720ae054c0ae806700d23bd411c82690476231c84a8eb904c643323cfc2fb008207ec0568069126224bc2d085b70f3e03840c3895d11ca3f9a4c0c025003604ec2aa813292e30384472495d81c216840348ef711ca3bba3cfc069004a006c78b879f20d924be0fd80ad0aea24bc4ae80691dfe251478b495d83f601a47b0944320d924be0668931017613f417d804103f602b403481a3125e50249ea9437228d24be0c380e1019a02ec27e806900ba25c4777815312ba4f547c084b500de1cfc9c188471ef601e449749718aea25160ae891c92630bec22b81fb015a15d406580c900d2450c7be900502ba1be411d912b128a155c29885450dde1b9c49894210776421c8ae8951862621d24a2c1590b7123960a987578eae01ba396c73f00dd1046131808e85f707ec03580ad00d244dc7b882fb08221cb40ac907a8e5b01a489b9165094e3dc40ae8ff902a62392208c06922ca05747fc94211342168c0a988d485f701a403581fb226e3dc40ae80ad0aea247403581fb00d23fe42db907b02a6132c89b8f7102ba116437c880311c2223437b41fb85f607ec0a6845508a601ac4a882fb03f6114c03585b708223bb40a98f1488230bec0fd814d1d9d0bee0fd814d08aa114c03580ad0aea25140a68fe5284250f20fdc1fb08aa114c05684b100d6033405d806900ce0174208819105f650c4869872d0a064f54352894b222a17dc07193ed1e1d1cb6258854f11c90bee035845308aa0bec0ae854f0e590bee056806b08a611540fd857505f6251427989519d9e3dd24a2c91d0e5924b611d9124923b01a437c880f8aae14c42a289310dde0c141a9472d901e3dd217dc0ad00d6114c22a81fb082212c406680bb11ca140c7ba806b08a602b42ba8e6b05f61cb2472c1910b4215342a388e111a21bdc44388230a56143428488c9828a22f62bf883d0eed0bee03486eb0a8a14c437c82fb0e722382208c0cd01763f947fe8eed02ba1044767850285f70574012801b0272234417d8e6b0dd614ac28386c6882305740338fc509e61a7c80085f708222362183c5b720d507ee22a845300d602b406680bb00d20c1c0fd815d0a9e13f4a1843078962033405d806700ba3d7c7ba8eed1e72203c27f81910b6e1a941838f151ea639fc0a980791e1d07ee056857508aa114c258806b00d2019c0fd913b1ffa360487286f903223b3c2ab85310a8a1bbc373897100ba03840a988b311c2247478188e28e5b1be43188311847217b20fdc0cd01763b3c27e406b8052006c03584310a96006c014806b086617ac18886f9086214d429781fb015a15d406680cb017601a42a3854509fa1bac37786e711920d4c1eb862b0d1e22f46dc8dad1b7a1cb434a899e917b12c403384551de63cfc7978f591f1606440e780e304fa17dc45e889a919302b42ba80690052006c03584310a5e151437386ef0dd61b4406680bb0a6a151c27e84330bca0c4437c81fb019603240128027284224dc1be838106f209440ba862b21f21a3c23b86451192251437888870f9e24b43968455282e3c6a396c0671b5617dc6de406b8622260403544e1830e06446e041d780ce386c0748de680d702b40fd831103ae13842d084b108021be40358db912a2116c24a84f30b6e200c6c28da7111a036c37b89a91286151c82c8da880d70c4437c80ad03f6075c27088e5032212c4033823b0e5a267424a84931e7e35847ac8f8300fe0fa4035499d80ce01747428e751cf2123c2db8e831ce201fc0a98f0e8e5b12c424088e5032208ec033805d00f20364396848f0b6e08e46a88f351e223c944ce8153259e25b4a034d5181b200ec03c806700ba35440a98f0f00de3c843a082630e9a023a6a8c06700ba3c340f68f0a933b01747888f571e4a054c449930d259d1cb63968f5891cb120477984950b6e39b4770818711ca08ec77448e59b46036401d80671dca01740f682391dc513860eb80ad03f612c4188840100ce138437c880f1de63cfc6b0819111ca3a142498f8307d208ec7ac807f00d709f4071805d1e1e49840a6806b24be0e542238013042649ea472c401101e1204761872d81b200ec0338f3f00ba07b477344e1896236e46d18951091e12540c88db71b0a033405d850300ce36ac02e93d50d4a36f46d6938924be4fa20ebc0ad03f612c4188845511ca109c0eb85a10b4646ac6d341d792a217ac6d483ed1b460644240805d09c21cb407581d68e5b1cb427444e189c2250a4a8c07900fe36142498db69287019c6d581cf07da368c0c8805d0ec220f42c1889b0dfa1a4c06680cb0bde19543478dbc91cb07ec22a831107da1be40568da30322019c6d584810962)) (q (ReplayFast.packedGroup 6 0x4dec87a406d809a033406480bb00d2019c056815d00da43547f38151063650d48a185b70a064f5434986a5228e445c14080e30f0a1d1c3dc82b5077e071a18dc04d00d201b47f380ad02a2057401e894522860394396806d015a01340348fe702a203f401e815d128a450c072831b0b6645140c884a7078e0e140d1923d265a050c18688b526ce0d540d39355205d22d6034806721aa017401382a304fa211c03e807900f643dc764902f047a09bc98e431b80da02b402680691fce054407e831b228a06440a280ad00da01a4026803d02ba3f9c0a889452286039407e876f237a48743a28121259e148c82c90a6878f01a47f3806721aa0174125912f05120c4c45a9242863701b403480ad009a00f40ae8fe702a225148a1806721aa15d409f831b132225741e383850626092c4a043c780d2445c0d1912f07aa256c1e392a50ded2576056804d00d201b47f38151007a05744a291430aea0c6c46a8067054608f42a59058928b01a47f380cd017601742db88c109fa140c9ea8ec9091e1a948a3807901b245040379117050212bc39f8741108e1d340c8934b2289250e014801b126b239421848c18176006c24a809880db0134056815d047601a40af86f9047223040a8806d1fba3eec49a87711d2d24d6034806702a23f1c0af803d0f47098c0e7827d0f4624c41df874f0f2a4a3c9be821705da0c341a94771819202ec00d87709263098c04548c182ba057c46043c985520f22497c15f117316dca104783819202ec3c1415d80d2057483688b90476418a494c18f1abd22e6026806902ba41b405680691f5603f408b896f00ce415c3c2873f0e821e4c90e874d01c600f409085231252421c497907b081610140468ead0472412c9c5807f11721244842492f80d200a400d8431090212540468eac9253019c034905701c602ec014801b0996115c4d09059086210d482584810bb2073c04681f926763ab218cc0fd063123962918120901f1684407477b81fa0554201c0e1007a4b321a8c0fd257d0c6695f878482bb02b40268155063205742dc85a101c200f4034835100de1d143c681b3030606047ca43518b0e25ca18cc15d12521dec056804d02aa038401e80cb019201a4033805d00de1cfc91e932d063243ac802903b11164d546b78403061a0d541df83b322b90c66056804d02aa038401e806f0e7e4cb4034880f11aa0d341a4833f06a2256c49a894113220b3c4728f950632060407f838702d12396070803d03062392495c0cb01920d941d9492982ba02b40268155022e01a48a18161101e23523bdc04d0ef6060c056815501c200f4064806900ce0094485880f21d605d41b583652216457414192f49217060c4b8477b80d240141f2c80f121507ee06480bb004a006c3bd809682bb0324034802503f6060c0c081851f2a05747f943d787ba4adc3c241fb87ae033405d81fb09fa1204056804d02aa038401e806900de1cfc3a0923d0e9a0f741f28e9687af033405d81fb0a0613f4056804d02aa038401e801b092a1244037873f0e8e1ee497983d687cb03f443e43d78d4a1a4c070803d00d2019c02e869f07ae0f9487490ed050240821f2c0e10176006c9a243d780d244a403f806900ce43347ee9123214203f499a938a83f702b4026815501c200f40fd90970f1507ee2d080ad009a055407081b2815b01a402680cb0176006c71d81fb1be60f944948e5d015a036c0738d991c5a0f5c13a809909e60b2a056c5a100d2373c0a780ac925316840348dcf029e03a405643e580d2373c0268e3b03f637cc0c180fd029e0514924878b0eea1ee43b783e51cba03a40d9880f8b460c6a1f2c0691be6033405d84fd0a061a4c1f280430096366424a8e5087cb12043a680691b9e03f40338e1700ba0f746cc84951ca212444078e5b1c460f943d7480f8176006c04b825b00ce01a470b826b1c5a09f407382b28f5f01f40e9871e8f13010c1eec0db011907ee0348dcf01fa057c03380691c2e373c06480bb004a10ec0e081c31cbe0f741e985b7032238b47238e5d04fa03ac18984a7112a49ec6ef88b51b7605d20d3c0c9004a05761b28174815b01a46e7818301fa019c70b80cb019201740d9878b0f124924919888b0fb20c3472383cb07660d541b287af1bbd01ae3608536809b02b403581fb009a05740d385750df23bfc4a28da71e660534155c3450aad069e066804d0176057428184fd03f601ac056806900ce017471d8e111b9638e4258819107c64f5435284d31296389c2fb84471002231c6ca84911c7a09a415582711c4105760fd806b00d2057471d8e3908a238fa0aec06b03f6069c0ae86f9015a15d4034804d101d1e7e03487559be237dc2288df285f7114470d41f19b3a11446cb41599c561144718415780f2017413e80dd02ae4832026c1fb00d602b403482fb03e21d540268df302b236d2026c04d1b6605646f8404d925616dc026823b1bd5013649585b71b82369c0ae84e1096215d413e823912521e7c9bf804c925711440d381591bed231e03c827d01ba1d823aac1f103f601ac0348e3b1c7237b422885b71c7d07c617d85a103f601ac0568069030e07c46d78e3b1c7212c422883e31c7e0fb43aa8d9504d20e044c047558eaa033405d805d00f2036c023876109a6419427f43ed80d238ec25880cd0196200441e84470b06) (q (ReplayFast.packedGroup 6 0x7c603d807f0176006c0fd8099092237820acc31500da056403c807b03e207ec6f184511bb90566036831505f602b40af879f0306053402680fd0ed6056402e8e5507c6012c38f81cf26911dae3b7814482b301b418a840302b202b40af879f01ce060c0a6804d101e1cce0d9818301fa4ab2386c30d264516b619f83b289a714e43634403847602b217dc06705f6385218ac0ad02be0534036804d08a6134c18a8403118216b411d90608b5b019c460905501fa033405d805d01c61e1413e873f247a0c6c84085b109fa4f54248908320fa07ec81081892031100e18a84d300da114c026803d015a057c0a680670806415475282390e5a036482184810476262c8284403815a08ec18a84d3015a057c036804d0b5a100c06c80e31d4d100e396848f0902057c0a6870d08051cb606680bb0052006c27e85550861100e01e80fd1d4e100c11c90448e1b00f407e87850e7e1c34757823900fe0fa49c58ea28e1b1e143a0874d265d16b618a806d08a6013401e80ad02be053407e8eab080608e48244315809a053418a45a7830603f4860831b131d138e03c807f1d75134e036804d015a057c0a6831502bb114c22a803d01fa01a403389a120b6057475882390806413a0aec15d0472413a0aec06720b600f402e81cf02ba124c11d908b20ce01fc1f493410f09100e0e7807901b24b3c39f923d246a4e2c0a2843d01624c921f6c04d062b03f420142d78dee142478c41cb84fa055e0739228815b013408b80ad284e053403681571b96115445c942282af0134056815102ae013408b80ad284e05340368e3908a222e471f4157815a013408b9427029a032405d81c105ae0efc056804d02a2053408b9427117238fc0e5806d094a019c70885b31c821dc40c88d9507b60ddc0ab8e2685af02b40a6804d022e0b5a0e5c0ad009a045c82c81cb0a8e23320e5c5eb0036009c1bf837d041902b6036804d015a372c07e81cb1c7e11442528e39062a06442718e270b4e1cb4240870d015a01346e580fd039638fc03684a508a238e418a819109c6389c2d6876f243a1d341f680671c22032c05d805d0e66416470181cf0e3e0fa471e849307b6365406f808f2452096c26982ca8e67372c07e88e48e5b02b40268dcb01fa072c71f806d08a238e42d6876f243a00a400d84310866148c2f58e0300920482386c5ad0ede4874056806d039638fc2288e39009a372c07e800310ca12044a144e39b96019c7088029003609f4075922909c63f7c432431587da02b403681cb1c7e114471c80671c2201a472085b30e6604fc4c883151282092c1c291fb132a1c3c3868e43065a17dc361861b13190c5609f89911c82372c0338e1100d20c4c18a8e3723f61bc44ca88870e1e1c344258e430bee2634489861a8b5b0fb4056806d039638fc2288e39009a372c07e80671c2201a43ec8e37063639042d98733027e26448fd89950e1e1c3472185f7131a186c3618913065a213c4a0888d062a1bc21f6c0ad039638fc0268dcb01fa37b40c180e9101e4a241f645a7809208dc70143ed9b96060c3c581b2839702b46e580671c2201b402681170b4e38e41f181cb0eee46f440085ad02c237b445981830e5a16842d883ed1c811cb66e5818300da019c70880cd017601a402e850327aa134c352894b1c4e12cc073875c8b5b01b471c83e300ce384403485b727aa252c2599386839702b42d680671c22372c02680fd0fb2072c71b45ad815a01346e580fd1bda060c0a241cb8b6e0f3c0e545a7809a02b46e580fd00ce384403688c11b2a010c2d68481091e38f425583e90e5a1dbc3ec85a71c6e06240d38dda8e5b01e40338e110196017401388090e9a1c7c3d78465039e38843198e0304a6096c133808f01ba389a2d3c0ad009a0d446e54307808601e407e818307ba036c3a7874b24921c8c4238211028509d60c183dd04274a243a740ad815a038c06c806d08aa114c109911b222a23047604213815a038406c806d08a6033405d82130d4a13fc2818275092a0c1a13ac5b71d51084e05680d900da115405d801b1d9a09d404b415d817600a400d84330136250c2ec825b0ed61e640fc40ad809a00f40378741015a0574109804d00da11547f580fd243a1d3401e8029003624d42408493011a3b32109c04d00da11547f580fd00ce43643a0921d0e7e00f48a4807f07d24e2c85588e520b10576056815d0e821d3439f8807009a00f403680cd019602ec03380271182084c7e18e950b6e13f428193d50902123c34986a51fde023c7f48fd9096617dc14086670c6a096c31982531fa1084e39f923d009a00f403680cd0176019c07e85b709fa123c0a28147015202cc0c482132062069c75f421389021cfc3f787f70e82019c02e83e908c6111c38f8559042625cc811415d82ba013439f923d00da11548388feb078f060c1a8c0fd02890576026811702c21d043a6806d08aa00f406680bb06a213f446a8481092a0f1c0ae85750b4e50ea1e3cfa507ba3a521a8c7450f1a16842d8815d1f4a3fb40c381b282bb013439f923d01fa0574839831b832205120aec351009902b639f923d00da1154229804d22763f9407e80ad0b6e21f483540ad80da114c03390d308aa44ec3a387b90e7e201c91a80cd019602ec03480270a064f5434986a51296445425985f705020acc933866704b6) (ReplayFast.packedGroup 6 0x846284852683af16bc46a41cb81fa045c06680bb00ce01740a88de71bee230411d8d8b1bd6010c9bf812309fa12040eb412380ce379c13e807900ba16842d8925d032212c4463927b107a0c3418985831bde1bf449b409b815a0134181897c8033013400c814f101e03a40c18732803301b422a8121009a03f4056811703960064a108d8b0df208ec2ab8deb0a4603ac04d8481092646246fa807f07d222d4036845500ce379c13e80eb015a1be46a984a50242013407e8049039e4e2c0f68395102e1a4c0c8886909d1026e0338de704fa02ec014801b0866026c2ec85eb04b6379402481cf03f21e443cb8795246a1da43db821702460abc18682ed077e0d4a00cc1cb00da0484056804d02b200a400d92f908aa006402488b4803311546c584931bea0fa403f848100ce379c37c823b1bd609f407584a5099603f402e821123a617ac6f281cf00321c7ca1c879d042d084603f80671bce08ec6f5827d01d616840f6869309d2206411c886483db019c6f3805d0c6217bc11c82111bc9072e026806d015a048406f804308aa019c0e581ed090250846f3823b047237ac6f2827d0426098c20886932665084e22a80671bce037c02e942d03af075c45a41ed839600a4026806d015a048402180fd003610cc2ec807908aa019ca108de70bd608ec6f28deb039e09f413181f90f2248d49c5843d2649072e02680ad0242151c0e541d7839e09f420881ed0e9e050419341cb899600a400d84351e9a17940ac85b90a7214fc36382f912f9056606480bb07b20702090c06d009a02b418a815903960484265815f00ce084c0eb8de7101e019c0af8de70306053439942138a9e01b402680ad062a05640e58121094a057c0a680fd00ba152c2a88019030603a4407814511762644924890f24521e2c13e81b70e6a1bda00cc029003610c424084a501fa0334065805d1bea01fc1f49059047637946f58049039e03ac13e8019245220044088191031e4e2422384651bf237bc6fd85ef0c664fca108c1cf046904860af814d01fa019c02e80290036084c03c804305a6398c70d8df709560fa40c180db04ea12042188523024250643b1923d0e36084444542d3842610040af814d0e5a120411d82d2860f47cc2d742d3808601e407e806700ba0c1c6f38e0f1c32060c06d83dd09560fa41f3874f0e961d443b392490e464cb43f788470f1a047c18d82d308c609ec1c443078086022413a8deb1bea4dfc20181911bf216c418387f927124f546fd440380860c8607e876b060f1d340464275808603f413a421382be053407e8067042623046cd8d8b1b1e01fc255823b060e364a109c15f1bee1f7473184ab00fe019c70d814d01fa0c1a0e5c1590052006c0e5854b0861072e20181590926072c18a80ad02be084c03c8d9d1b16203c2a788ba84270564249848103960c54056815f00da01341098df71bd6362c25280eb064206440c48df91aae3762190c04300ce379c13e805d23aa098c45a421382b2124c24081cb062a053402680fd00da019c1098d9d1b1e364c252830784fa055a17dc56902ed084e0c1814d009a03f410941cb891e1cb20acc315015a057c0a6804d01fa01b406680bb080605640f885ad05f6060c0e584fd090212441838d970427084c3c44307819a02ec27e84910902060c07e83e300960c1c259876b0e9a0f749ea8da0860f033405d84fd0922060c03383071b1e364c13e80e728310c1e06680bb09fa12040c1806700ba036c18394191c1e0a049ea8e1c839705340af81f105f603f42d085b10aaa0c841f1804b0ee2060c24084910396029c258877d1b3d072e033805d0396383c1838d928397060c07e806701ce1df46c781cb1b3d0c860c180671c2a38ac72b827d01ce12c491442fb8f5e03f405d80670036379c6f5827d05f616c46fc8191096248a49bf849101310bee1e580cd0196032405d84fd27aa12446fd84b305f625cc1b2892b0ad20ee419087108f5f03f43d783e3100e02cc05384b309624ab446688e5262637ec45c8df891cb38d445c8e32919b393c72688b98b624f523d7c0fd1be238ac722818301ce0f0495681b08b5b01b418a815903e2100c056815f029a013407e806700ba16b43d784ab07d2201c70a8df11c56391413e818301ce25a2403c0fd00ce017402588071bce37bc3ec876f0e3e073c45ac2391bc9201e02580fd00ce01744038e291c1e1f643b7871f039e4d4a403c04b01fa019c4038e1304fe055a403c0e7030603f402e827d24c2490c3918313039e08e470247af80ce01746fa8e191c5e39240c180e704fa0f0418992ad036e490c2d084b327aa399a2d6c06d062a05640f88403015a057c0a6804d01fa032c033805d004e16b46fa8e191ca638bc0c183e30096039c3b592330e9a1c7c3d781cf1c4a3824403931d04a237841aa9354900f096c137808b1b351e661b1826c8b5b02b4036831502b2100c02680cb019212ac1e58799100e16b2432c06700ba202438f84650c66219445a81d303a237f245ac0671c1a073c6ff48658196009c1388252900f02ec00d837b012d1e660f8815f029a03f406680bb00ce127427e85550f323854715827d1be2055e0c181568f3312743b8c903081623fa17dc0671bce37ac6ec937f04fa0624a0c41cb8322072a0f8c07b00f201f4064802503e236246c8836b02e9)))) (q (q (ReplayFast.packedGroup 6 0x1d4a21ec29326ed091e1428246882f03a4453440381ce228a1f6c4af11410fae255889e87cf019444940ad833a02b217dc19d05f50f9614f935687bb0e348f843d7833e486a1cac0d910d50e2614c879886eb0a5c5e2432780a2083218cc625089d0c5623d84790a260fc429b43118bee0752181c0bf0182094c01a847885af170492742658f620992169c2e106510aae1d193ea84eb1fec00180111da909a61ba837b17f908d607680968427004422041fb82a6357a0fcc0e303a907c6911807083db09743b641d789860a6c320868a83ab105c38e41cb8992067c387859e82d3074c7ea415d8b2e43e20acc0550275032e01d80ca827b073c14482168247144c2b64121833a04f2080c5d1006d033630293f6819703649a6806e815b13042b4859e8137174c238864280db1a1c069868880bb16f4975865525d10136962816e8093014c04b4029a4be110200dc6d50035009e1679182803716f44aa86f0803317dc9fd400b80360064056806d009a033406480bb00ce017477f80270802114c025891d1b8a3704090850309fa08ec9ea8693090237246eb80e704fa12cc2fb802903f612446df8dd101fe0604005855d122a15646ea86fd0b3d00a60338dc50476372413e8dc101ce1204090805d1b0e12748e280491b7e13844b985691ba9009e056801b1dfe0064036804d019a032c05d806700ba009c0148dc51b8204846e683e51ba613f44608481091e361c6e8804309560fa41ee874b265a1fbc23184650ab218cc4b98dbf01fe06048e2816905060d5412c8dc680533bfc08b803d08aa00a411c8fbf1f5e505c07092cf0e7e1d043a68123246a019c7e581cf04fa4c9421e89311d3607ec7cc807b01fe4e2a014c03d019a02ec033850309fa24bc34984810052230404d8f9f1d1608ec11c80d91f463e74131827d2666104204dc8c1019a02ec27e8481047608e49ea809b02aa038401e806700de1cfc3a092350e9a0f747478e691d39026e0aa803d00ce3a347d983d71f6d00a606680bb0a061a4c49780cb00ce3ea47e280e102aa08ec9ea8fdb200209f43c285f70e7e1d1c91a87b924ce4ff44518fd31f721e647f8401b803202b4036804d0052006c229803d0b6216dc06580c900ce026c05880a3020205540c08185030e3e6c7fb8fcd04720d941e583b31f820c342874101814602c406580c900ce3ea47cf8fb111821be411d8239031a064c7458fa31f3a3e347d3836507960ecc186850f029a1e8a04dc453007a16c42db806700ba026c7d48f9f1f62230411d84b11d163e8c03c80d904fa4aec3a6823912623e7204dc15501c200f42d08756803700a42d885b7003201b40268dd509c2006c0f8809b1b0d006e25880bb0036230404c81fb1b9a12042488dbf07c6374407f855d08c648bc0b5409b803200a403680ad0b6e16c46ea84e109623704026804301b601260338dc500ba08ec6e4827d25761d3449882391b8500a6026854f00520e042a3897c80530064080806d0136374c056804d047637240338dc50472370c0e7804901d600a400d82691b0e098c97c8547090210d420885d90e9e1e540fc41218196009c03e807900f6371c6c38dbf04e20dac128410180da006404d80ad009a045c06580670052006c013803d08aa3f2c37c81211f5e505c07081010aaa10d421890590bb212047df81cf259e1cfc3a087ef0e9a1e4c1ee81f91d36096c11d92ab1fc2402412e84ab07d211949bd8fd6820300640368455015a2384080812384763f82080c8b3003201b422a80671f96358c026803d015a017413e87850e7e08e491a8fbf039e143c99286d7087a17cc378871b110e040c080887a82430f643c1409b923a114c22a8ffc803301b403480190136114c22a8123024205744d085b31c0e06440ac415d815a01b404d845308aa0064091806721ca01340a8831912590486056806d0136115437c804d02a204843bc888f108a0fb40eb4123815a24bc090804d003202b408b81cb0242013404d8151116601b42298019015a019c2d085b10246060c070815921ce0c642d341598b42013404d815100da114c09080fd09620c6c2a387770a9a234441e88e105ae15fa091c06700ba420482a8191096208ec787906081370064090804d01fa02b403681170176019c00d809b029e1be40ae81590b6e16c46f8823b1bce39ac1f1804b1bd609f40f88123013213cc18881ec824716dc09141598032013405681210136053c0ac879e8247362c9bf812283971be4155409b80320484056804d013605767a681170689026e090809b0a9a238204dc1210032013407e806d0a8e234437b88871046026c22884a50422168446985871cae0644464409b8242006437b888d10062214026854711a21b2445980fd00da019c02e845b07c6012c292840f11ae057447186d30396386c2d8809a839745ec0ea8727237a0c6c3ec870482bb04842a388d1081e235c00c858d013739ac04d85ec80330484056804d0802006437c815d029e23846ad815d01c2013401e814f11bd0576014801b02ba0fac2a3804d00da02b409080190426072c37c81d70a0a1de2109c15d024200a400d94210a8e0faa0aec0ad02ba04840ac415d815a1be400c8401024201b402680290036072c47088d90daa1bc4443888d111e208c401884508b6075c2a392f902ba234424787ad11a6) (ReplayFast.packedGroup 6 0x14e429f91ae9d1f1bbc3c24e8b8c9219cc12846f385ba0b7c01b46d38d921b4c3794e6985c639a2735c0bf01821a42734c2e5006d399e25d84fc9cc7018c7874e5d835a397272fcc1707222f5a72ec4d50b5d396e377851d05ca1b1a72bc6ef0659280e1c38a0284eb019413a4c1180ae10c409c82d907e52f3e6088391179d39561c6838b1795394e3e488aa9ca3043408786c69c9f030406881c89c9b0e2c3b44e4989ae4ad25c9cb9309aa2e3271ac51f08f136c66d882f09c67087c1964e31890616b231bc5bf0c6d38be32691d69b93104c6e44e2d8b1a4f8a45ac6cb116a475a715c11b257938965b281f317711ec642587b09c470e348fb87689b93103c6484c878826103c64344f589ea13b406a4d9d9b92367270ec6cb279d35663658d589c371bac36381018b9e04026ddc4210a6d25be365896e85ef1b2c0f982f7113917862ba8dba85ef21348ed82f705e2045c35a85e10a6d38660fe8207006d1136226861a9bfb15e46fe4e178d96405270ac59b0e2122ce36591e5112e22cc437885d0d3209746fc49038dae240a709c5750c9a1c62707d3bb0a553836209840f191d38267e488489c0f0aa4a0e4843909a210a382d2dd0e09381626c83068d13046c344889c8bc310042f04dfd8d9649da6fdc6cb23c937e62df86389beb07cc4864df38d9e07cc6f8c89d23b6213417886b50bbd374e15491731ba60f0a6f7c6cd114937ae26e91609bcf13747c787b09bcb1b2c6f1c4dd1285252643f85bf129137868f787e705e5377e8ef84c90e3d37760108031027125ee8d9897a9ab307cc6ac4937926e22726ecc11b1b6d375e36588b29bab046c4ae4dd38e6e1fa26e8c0d109f9373e3268575122921de43b85a49b9b0aa434d918b0c9a0e148ef4dcb8a3622821dbc45d076d3726260847a9b8f146c3634dc588ba42c26d6cdad240921ce15488728d370aa434d4d8789b2361a43bc84510ed370e26a894290db1944381485590aa21b26e0d1e511521c1a6dfc4c108f136f626585750b4936ee32687109b73046c9dc4db7859e356a6dac5750e29122e284846108161354293848b1026209a2b2c5090ac936ce0108035086136b635789349b57344c68591ff1a0936a604080870172031c9d546d38da61b5c36a8c089b4f136426e8b809b4b130426189149b47170432786389b4314444504d9f85ce0ba401b4d9da38e1512449c8930939366e24e80f10a05366614782529b2f225c41685649b1f045c6ad4d8b87e211e239dc6d30e75362603092569b0f135459c4701a3ee1c026c0c2370bd935be3168d1a92b7141c35b895a9ac7097434c4d618caa2bf61548698933b1b54902495b933a0bca47dc62f11f62a0447d8d610c560dec58793e315fa29944ad8b049ac323ec58788fb0eda2c4247dc62f11f5356e36791b09aaf1b2c4684d53a3b64f6a47dd395150a4e541bd862b11f535460f989609a13013c0778096991b10a424f47f98d921fe25fec6c926c630125e2c4d50b492ebe356920491f71b3c47d49c1835a272a4d4c6eb0d8d267e027849e933b045c29b49958a2601644c8c0550a6d263e1c6918a91a7197c469921526f12636469921512e5262e36691e49307104c2078c8c9303046c294497d881e149a47dca6911f62c024bbc059086925ce32f86d90e0125c6284893485a70894169496f83e645d24b4c11b1175258616786cf1ab125769de852c919b233442847bf8d9a1efa19ec6e3067a0ca21b2c15d06ca1c524adc1f312ab16f436a917c8e5f0b3c36e872e928b37a417b4943835a0c1a4a0c0cf038124de42693d8926b1b349ce4931823626e2497c2c50d4d24b627985b892570b1c98c491d83e6170448749158dbe1c42489c1f30b7a243e77e88e092071b2c37948ff8546132c32686a691f707cc45948e58daa1bca471c1f311c30b3c17848df90fe218c46948d983e60bda46bc6cd1305235637593b291a7170432f863691a316fc4b142d38dda0b4a3dfc8810f7e0bcc41486b70a552336414852c87ff0ffc2eb48c983d60bc23bec4b70ef9231e25b847891830ea4374871491774efc7d048b987ee12fc23c48b58c9a485a459c5bf24e5229e34f871091470f0437f896091431b9c363489f896e140a449c47f096e127a446c3390495222e085813291131b243658bae910b002c4bb487b83360ee2435c033004604e2434c51b006d1c0e36d838d0e0521961ff847e901f1bac30d48078d9e4ea2401c82910a11fee372861a8ff3479444e888723b644223eed33908fd1f462de89628f6321bc34b47af8df237b23d1c6d90caa1c023ccc7991a111e7e9b78dae8f33195468047978ca2197c6814795823627323c9c6510cbe2eca3c8c03705d21e1628e86c68f071474931477f823626da395c0eb0e551df626186a68ef3193c6834771871630f23b6c6cf13051dae36486cd17391da632a93788eaf065406a47538236270239ac6c90e691d463df82f68e6b47d477c472d801623ea393c4dd060d1c7e36f87148e3b06540e3471ba55e1c0a343c6cb0d0d17ce2f987d08d13476c8f085290d6e0bca343c5bf249d17ce444929e8b5b03943bf45a78a8244822aac0e71261149636c8f0880130394004450580f24fa2274c063270113860c88f04865f063c1974411895246ea134c6c304d10116022841088c706349f3445b81be)) (q (ReplayFast.packedGroup 6 0x39dc9918e6ea1e33614876c0eb051611541884d8b891e362a81ec48f1cfd2426001800f121102de24080b71d5b39f4273c18f1cd902de26080a3016205fc38780b71d5a0f3c1dc86930c6619041aa84e71cee40f440c50eb845639ea874ce79050203ac22a831121cf39d4872c2331cf53a961508c438e1e0bba61fc5f707c612cc2234c138b6615123b8c77118f12f4e62e838b1859006e5e98c0517aa006c7524bd597aa310c1c38c08980b301463d8387187d2f4e72a8bc900362f1e5e38bd30722304a5e3c38d07162f1a5e4cbd5071a0e2c5e450e38a8214ec3634a0393d6280c50949eb93d627da7dbce551d493a4e07092869d1b3a34130825d1d253a36746825f1f6d4336734922c94a326bc52d811b14a1430e027813aa183015c09d50bb8336045285cd2291e52005422049ed938a2b6408d8a7e93d727ac4f650b18f2a2a1a417c509105e157a632c11102e92f061c68bc098632fbc618838718c942861be8136a133008401a8434935314444d4509785aa0e1c9c9509589b216ba3e6c2a90f9942262138f0ea10b0b449e04ebd9d7a0f72792c26104be3c92841c3a31dbd42063659216a0fb021c04293f49c0341a40a98fe29b271b3c8c54d91a4da3b226c6cd911c02363412e8d929c03097c1308e0080ef03140618077076541ee12088e8a0ef021c04286489c3f14d421a4dff87ce4c2c2314d919b2237fc1318e1ea0e714642b95067806a00cc175406b884e01ac91d50658066147c7e2c5711f8a15aa558cab3156e1da45585063810a021c26650618b2e4c8282dd2b707294146828806ea0b3083c11e5057844a18c282ac37f00ed414607e9223028d413e07e8146a09b124407884b709fd412e8d992eaa09312547cb5045844e08f2821c18f06a13cce0728f32a07712142d645778b3615da818cadf02362a127ddc0eb1f750d7e168824106bd40762e68644a0331734809c67d0c89403e1c3918aa0130ff42b3847ea00b1b2c8d941218ae204842b55001a722094a47ec64d11f93ffe93f914a9ffb008480e4ff981c64b3a7fbc04f013d3c167828036874f13241d34fb18dce167438a45f98a323ae2157c189030206347d841f781c609ec0e8803f04ba0abc2fc81f69f973f2c9674f8b9f160e8c9f583df037a19e2704c5090b7e104c2ee84611c113fce1c882d506b53b9636686cf13b531fe2e68ee4982b13cc24b466d8cda3b5a5eacc7f182a0e445ea431189660c427f8c0d900e53fa6036868b09921c523e6d171070e1f3275ed41b1d793f864cd893303e624e221fc065087e211a7efc03102653f76017843282d704140b54fdba72209427a0c18302a63d02485c03b12153f5e2ac81769fab0fd42194fd38bd63e627e6d39117f13f2e96b82ae9f9300ec0384fc7817a034427f4d8b896e362a7dcc01f1f713f160ce81749f83016401b84251f313a7e03e807b1d3d3efe2f48f989f770a049044fb9806610ca7d9c03500660bac1f941438306050a7d5c1831f56050e98381429f57053c73d4fa995e227140d68ab09f4f004444dc01711352be655b8af9035a27327d1c3f11b7d3e8625a84a90b493e7e23985709f3b16242b64f9b81c650ac0394f9980b208327cac4c108ed1ec632887b127593e4626b840d12331a5c48c85dc9f1b140c236849c8ce319c43224f8b83723e261d083de9f0f0e1410783289f0b216c4564f838ed249d49754f8181d6129c9064f7f80b23aea280c4910a0125262cb8ea08e531b2c4a4400180f60004002872883f309f40fc4f7d832a020c07a924a9ef706540ba4f79832a05d40128ffa9eef065c9184f7580be4b827b9c60b23253dc60c883509edf12ac1f484409ed703fc0c0816a83cf095412881e70c853d6e0c8814a9eb303c425b84910132008c23b4f578b8e19127aac66f0c8936d61c28db49ea7038c0394f4f9fda502c7204f4da26a17dc8974f4b8c8211e27a4c1f325d53d0e168835c9e8303840d8928d00e13cfe70885f71c753cee16a8387062d017636c805c8aab010c2aa4009894a00221e3c14f078d011606e80449e73036c98748898d9e2222013c6cf004d25b6031896c8317062c8264f3580c2490a6b4c2951ad13ca60308f289e67115c02080709e5f1e843a2806f000e4c9276ac153001211548de887d002a001476a4f2b80f625d2790c057239204d278cc6df0e220a8438f4f1780ae10c233cc67921c50e9e14a9372874b0e9c1d280d49e2b16242dc4f118c8a0dd430d4f0f8102021c24e4f0d8106021c2b84f0ba5aa3ad424b4f09865608ac1984f059cd23a3a781c6c524593bfe35e86bf02293bf636186bb0655185630a86c693d70e2c4f54ef7833e0ee209cc05702713a967528c849b8f1bbc6e34ef59cd61a9a779c6730c893bbe2c390f891b7236c31c4eed88c2234a774c427093d3b9e12e83c29dcb19b432247858dd61e12474d0f111d2426275dc0871d753b8e1c5835c9dc314649ee4ecf851e0a543224ec3851e09426e8c24106b5347605e8dd088b7344c4b88d1c808f011c22d4ebf833605f275dc3f1006d2ede5db8b1c9d730ff423b4eaf870a48b23b5c6cf0ed53ab615086909d5713142274e9b9d362d9a753c6db24a53a96623838718193a8e1c583c49d3b0b649ee4e5f8a3a045272ace551cbd2f061c58bc0976f2dcc1208bb69d3735341208c469d2f) (q (ReplayFast.packedGroup 6 0x2943b985ef07ca183418681b71cf6184c73c83d10766367c4418e852446382c73b93231cbd184e052921b07ca1dcc2f78e0b1cee39b430b83131cfa18343b986090c02185c1868033003e00940158031036e14743c883b306fe3f32306c293053239e473b921b1c150f966c287730c2e0c347368033003e00940158031036e3d4c0a991751cf639c474483e50c26183473a83131cfa0a841e9879107653d4e05380b30ee617bc73680a501f63d4c0a24d839cfa4d1c73b489b9cda009401581b7113501d68de874500e9226e6c180f71cfa4bec1898e748ee700cc2278617061a39b405280fb0062034c06084a1098a12fc25c82271d0e3a0c7428e75032201fc91183131cfa39ec914814d24f236140a98e708c2f39b405280fb0c2e128426284bf09723a1c7418e85032201fc911927a8c2f36143b98e7911363a14019851d089e39b407d81b70a7a3a1c0c8814b237a185c0a681531cf639c41ec92808c2f486c2f78e6d014a3cbc73a822f0c2e04447448e6f096a3caa7a9d1bd1e5e35763058e748ee7226c7428025005606dc3b980f71aba45f244dd16b244600cc22785ef0a3a39b405280fb0322129c93d807b237639bc73a8111045d001e7a98007042d1dce73680fb0066226c1488293051e39d473e8e77089e17bc2ca81698ee605a244dce6d014a03ec0198025005606dc06a80d701e63614738815303063cd403d8e6f0fb7044408991b88e47131425f8e870aba3a0a30cc781251e074c30ac313042d006600c8017088d184688483111b09183e92f8f6e88c715b423f4363804a00ac0db80d72446035425e8e84857f226c2234267846243a2117c6110c321b1a052c27904ce3a2401880a5045e181c113422f814a08bc73c827f2429099e052828123e502be2318e828157183c30a40a59cea0a241418e7d1cee0d8c73a827d1cf206dc0158279014a0a2473e802501aa0a0c73b828b1d1200c412c8bf90c7e0afc72d83b2814b009473a87db1d0a09f473c82891cfa0a2c74480a504f203ec0db84c91d0e02ac05783bd1eee0ee41868e71077e0f442d18fab1cd902be1418e7705120d8c73e40ab85163a242618e83098e3a041f484c91d0e0a0c73b827d1cf20a2473e80af015609e407d80310d06094c12c826706aa0dc47398e6f039e118c3c08723007e36123edc28b1d1206dc25e91268e171c2c31f86c6872f1c4435d8642863f1bf47388183061a035c05c8e79036e054c07c8e7b063e39f48fa83c1072e1f6c945822b241141e62728481232e3ca62ac857e9abb0a5494d450f9e5211020fdd21902d106de6c281b70a1e3a1491192371d02439473a80d108ae39fc8c9853d0bde18147438e891cda398c906828b043a3cac73e819b1cdd06de2878e85036e129c743923703e314f474041b79b0a492c738850f1d0a488c8728e75036e01ec001800d1cde066c7368e7d02a607c43ec41b7a49639c42878e85244641e48728e7502fe35740fd92fd1d0e0a2413e85a31cfa48c496887450f1a462c0db524b8a1e3a14911907921ca39d40bf8195032e36147378e7d00f60a2497e522381ca361283ccd850bde48dc740817f01a241e422792d507de3a0c73f807f249541e68728e750512085473e9231244641e2925c0411ee948de91b8e6ca48f11445df52378a1e3a1491b8e71094a03a4921ced51b0948de2878e85094a439473a8195032e36147378e7d01ca2252731c4b1246e3a02287cd850a1e39f40cb819b1ce239b49a18e63242f46f443e4e638a1e39f40cf8e872462066c0cb8e7101c2398c74092371cde01ec8728e7500c605fc3a292cf1ce6485c3ae5237896a12b47448b1f1d05485e8728e7504fa48da731c50f1cfa066c737807b032e39c4070819f1d0e39b49a1923121ca39d40bf84b10636398c8de8e790e8a4b3c9254b1f87ee0332287ce6d01a202f4287920d02a63a2458f8e708a1f439473a83130512491c90b8e7101c225442879242a49708dc73952478eea48648728e75062605fc6af813d01c6490e7399237846e39e2911d22325a148c60cb922fa2ca39c2915d39104b107ee8728e7502fe067c0cc8e6d1cfa07ec738521da5aa3a0a90dc0e31b09485e0ca8e6d206e39ba83cc197033639c483c8e6ca42b43dc73e520da2ea45947388195032e39b47378e7d21ca39ec73a823b112a038c73c5079a0f239ba904d2cf1ce508be1178e7aa3ff03947ba51f7807e45828fac27f051a39e474480f7097a4bea8f9c2311cf1475673c91cd847639ea8e2c2a1019a131c01780d48cd73a2434a84a901d617bc13c8e6d00c2063c10e8e75052e39dc9c6883b0cd61bfc8b5421d831e018418991bb24c249ec9478013043946ee006800f246d46c614e90f11ce946ae03e81d32805460e13c8291052639d473e81d3062608743b992128e571a54395517d9d1245d625984b51d0245ae29e8e86a2d345940db516787a20f5a8b2c1531cd91ea613d825d1f961ea49594e8f853a00c408891650d8e3a3c3758226a2cb00c414e860f21ee089a732ce651cf5458673d822b1ce5452e3fe87ff237a48640a2912b80264c92894c4550b623a12893c27d050639e497f8e76a24b0fcc99e5123832239b2890c25d1ced442e9ae8d85221200fc039c0e500e5442622a8d84888b12cc22250098982402287bc31f1cf5382e03e8e0aa1eb) (ReplayFast.packedGroup 6 0x39d41f28e811cda0184052802500560e9c8848d851cf24bdc00b87ff100248643a4800702824b4200bc3e51d0202ac73a9109005600940578e8902d23a1c1d38e791b0a07e42f78e6d014a01840a582bf05de4bdc26480191cde00cc7b784411d06005c2b480b708ed02be0a581691d0e009400c8e6f015e39e49938e8507ca3a040558e75057e029430840af87ca3a040558e750bee05a4743814b057e39b40528025005602bc0c18e711eda36148768e84829702ac73a83e51d0239b40528267029609d474485f7043a39f414982991cf239dc8d889991d0a1e944009389187e3a0c8c68e7e8297034c0558e7502d23a1c1f28e811cda03ec051922324363a1473c889b052a0a3c0a58e891cee1dd42fb81fa84eb02ac73a8e6d014a03ec150829b1cfa39dc0c783132621099e0558e7502d23a1c00c8e6f1cda029407d85691d0601fc13382751d120a8473e818f25e109d613380191cde05a474385691d0615640558e7507ca3a0473680a50bee08742348e7d0c6a0a6473b426781a605a47438e6d01f6028c911921b1d0a39e444d8295051e052c7448e770ede202413a40ab81560a5c73b807d014a0a4473c921b1cda018414e8e7d031e498492480fb04ce39c443e8d8484eb006473783e51d0215642b483eb1d05099e05582911cf2486c736829d1cfa063c14b8e7700fa02fc0b48e87014a03ec914814d087502ae0b48e87003239bc08981111cda029407d8031057e099c74480ab05de089c186927b031e3a3c73e426784ea36141f282671d0109d60b48e87057e39b4012802b1d0a3db473881831b0a054c0b48e87003239bc1f28e811cda029407d922904ea01fc2298e831cfe15a48c642bf804a00ac0db80d72446035425d8e8482d3439c0b48e7107ca3a041b18e890bee39b405282bf01c2361215fc191015d05a615f8e7907ca3a041b18e890bee05a473681b707ce184c270830d0626399473e41699cda03ec14782931cee39f418981691eb50f9e1b18e89057e39e473680fb06aa0f9c1498e7d06264b8c5e88f5a87cf0afc73c80f307ca3a041b18e890bee39b40c880191cde029401281b70c26488c2708e8506263df473e8e7b1d060f441f381c1029a452a309c3e51d020d8c74485f71cda064405280ae86c70afc73c8e6d0322029407d81b7052a0d8c177922924f6184c0a683131ce239f41ea90a885df00647378033006201f403f8e7705de3a0a309c2bf1cf20a541b18e6d0322029407d922902a6361215fc2bf1b0918362fb80ae857f486c736819107ca3a0400c8e6f014a00cc01880af0bee3a2415f807d00fe39dc741829b05df130c320825902e611fa15fce6d014a064473d80fb036e48a493d814d02a60c341898e710df239f41e9835305420de41d940afa0523e9c223401987ca3a047368061014a01ec0c490e51cea186473c80af243617bc00c8e8709621d8440082be8033185c73e802b0c3239e43068025036e486c30980d500323a248728e7507ca3a04736870f0ee612949ae8d851ce221d418682ee8ee7006474486171cfa1c3c01586191cf2183401281b702c600cc00f8773061a0ef46cf8e5e8ee701ec8728e751cda062430c8e79243602bc2f780a50435185e30c86171cf1186600c8e891cda01ec1f28e81014a009401581b7052a0d8c30980d501e603dc6c28e711d0a054c25289748c2700647448e6d031201ec1f28e8100c2029425084c3097a1d847418e851002184a057c0191d1239b40c4807b07ca3a0403080a51cf2486c30c8761100202bc26184bd1d063a14309c3e922121102057ce79243639b40c480a500f6018430c8761107a4aec93490e51cea184c73d83131cfa0c3430680191d1206dc7528e87015e39dc17790e51cea074c7368189014a00cc0db86fd0b0a15642ae8e8308fe18cc126835507960eca057ce6d036e00647448e790c1a184c18690e51cea0c4c73e8ea51d0e00ac01280d524360624052807b00c218643b0883d257648cc07d8033015e1bf42c285590aba3a0c320847e815f06dc73583bd0c820d5405746199cda439473a8613062639f41868e790c1a006474483e51d0206dc2588c431d0d184e73c860d21ca39d41f28e811cda009401581b70c26128425280d526ba361443a8e708c2739e490d86128c2f183490d90e51cea39b444a83e51d0239b4012802b036e128425280d526ba36144a88e708c1b486c00c8e8921ca39d4736818907ca3a0405280fb006606dc06982a1053639f473b831306ae1864309816f096212ac25285591d0e3a0c742847f0d0a16c494c4019a1ca39d4736818907ca3a0405285f70966006430b8e7924361dcc189860d1cf9185e00c83e51d02439473a85f71cda0a3c8c18e7680330f9474090e51cea17dc73680fb004a00ac0db86170032035c911921b09c203547428e79062612ec25b8e7d1cf63a1c74183d1257237fa00cc3e51d0212cc8728e750bee39b40c4807b00c202943af87612432200400c477387ca3a042598e6d0312029403d90e51cea17dc10d461787ca3a0425990e51cea17dc736818900f60294186821b09c30f947408e6d01f6009401581b701ae488c06a8e85097612dc74384e11d05184e736807b031203ec052927a87cb1dcc6ae8e6d00660f940c881891d0e39bc26287da87cb00cc0158025003e39b430b83131cfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47dc7368e7d031e361402f801701ae001c423873f001a39fc90391651ce239ec11580691ce500366c280410155001e73e8e6d002e02ec003807d00fe000c0078e771d06003473981d91efe39fc055873f246a18548758e748157005c06b8d85014a01bc9ae922e801b00347368e7d21ca39d4189813d0f4246f42ca4069802e03048858f731d0100962d18582802f005c055817d1d01005e0128e85002e02ac74091d521ca39d413e8d85243601a473f804108ae3dd4484807f0bde4872034c1691cee02140128e85002e02ac740806923aa439473a827d1b0a486c02f81b707de057c930807f1d0612fc9a380d51cfa0a6c33580ab1d0201fc74184bf2325057e0b48e77010a009474280ab1d0201a48ea81b702be113c9a380d51cfa0a6c335415fa51e361402f91d52436005c8728e7504fa02ac74084bf1d0601fc95d9233098a3a1c9c187b3004a3a142638e890d2a0ad41df80d302d239dc0db815f1cfa069c37e83bb22b60c341aa8371042e39bc009872302dd069e8ea90e51cea09f490d8d8500be005c0558e81097e3a0c03f87610fc2009474284c71d121a54905825b01a605a473b86690c6614ec2a0900082bf47548728e7504fa486c6c2805f002e02ac74084bf1d0601fc3b0883d098a3a1c9c187b3004a3a142638e890d2a0ad41df86ff0806160c73d8e710b42057c7274169804a3a1400b80ab1d0247548728e7504fa361490d805f036e01f40e98e0b271a49842f792c310764a2c0528e7f07de4b549fb844f1d063a2406986350d2a3eec1268669077e0e2c85a8e7c814b010422b8072804b02940558e81097201a46c291d521ca39d490d81b702d23ab49a38e77004a17bc8ca8e7f0082069c405928b251e01bc0a09154834f02ac74084b9004a17bc22783e1034e3a0c74481b700d205a475693471cee18d400b800707da11942ac848102da072c743818d02ee39ba0e5c5b51de100960d38e831d1202ac74084b9036e01a40b48ead268e39dc31a90e51cea074c00b91d504fa001c4cc879d0f4a49a440487e1049a199c1aa869309fe1204233855902ca00920b4c1a71d0601fc0558e810972005c03491d521ca39d413e921b036e05a470581cb1b0505a68ea90e51cea09f490d81a71d0601fc6c2805f002e1d844088e8920421ecc0558e81097206dc2f79195089e39fc1f08041240e39b40a6815302d239c20e5c01723aa439473a827d2436086c1898e6c834f02ac74092d50bde069c73e801723aa486c8728e7504fa087473641a781563a0425c801700d247548728e75243606dc9a38e7725aa17bc8d5817d8a7a39b40c88e86802f39b425080ab1d0201a48ea8d85036e45d4744817d1d0e129c2568e851d06493496a80170cee1f8c738417d83e202ae0e58e6d02fa139c73e8d8523aa439473a827d01563a140d3921b03aa06dc0c881831d0e39c473d912902be504a0a0c1411cd9069e2fb81a6839712ac2588e831d0e02ac74284bb1b0a072c2299129207a13f20e5c0ab1d0a47548728e7504fa361490d8311034f0294744417da3aa439473a827d243605f474484b30c1905f605580a51d0902ae21c91d521ca39d413e8d85243606dc87680ab08aa1294744817d1cee021414d80d51cda069c45b81ca834f063c0d38e7c82fb439473a8d8523aa43b47448439015605f473e81f91cda069e15081b7031239bc04181a701a907e68728e7500fa12946c2845523aa09f490d81cb80be4bda0bed0e51cea01f42528d8508aa475413e921b00be139c97b4169850216dc94083bf056a1a4c32784fb090211920a5c48f09fd02de22a8072816b1294228933081573a0473a827d00ca488c25090f11d12130c2648e831d0e01fc1f4910922462032053c5c70bd902968e68e791cf608cc73a82391b0a39cc0338e71014a09f490d8e6d02a64694967800d257d02967318e87001639b2033c0f50d3e12f43f1404d87de0332012c17d1cdd00660c39382801739c46c28153014e02cc05a801900ce002c73a8e791cf6009473e9167061a4892012c0a70166019c6af8e74803300640db8025052a4c7a00cc007005a007401780871d0612ac740860527f1002e00b8153014e02cc00381b700ce01a473a8e8110ea2544255800b061a39f474192d107ae1c3c3a283bf05f60ef43c693431cde0d548b485a1003100967388d851cf2005c25081b701aa009473a804d1cfa02ac18f80a520de02be303868e814b0c3473883c11b0a005c05984a1036e167c05286ef0ab214649a18e6f259207843b7877524661f7c0b7839306aa39dc12c863f1dc20c7473d40ab9cfa0f046c28153014e02d48758e730c0e3f2c3d39120809b39c46c280251cea1c3c2d8804d014b02b474184ab03e101360db870f002e4d0c737801906aa43dc1de4025802e06dc43a8951061a310c73e40198166072c2ac804d10f9005e14f82a11cea254473e4007836e00ac01280331cda0f9474080191cde04440898007094212cc25884ab094a3a247438e831d0a15a423f84770c7a1b1c384918f015a39c427a829f052a0a8473a8e791cfa25446c24007803239bc73680a501f6009401581b702d23a1c0a580af1d120bbc26480d5000e3a149ae93271ce239e46c2815302ad001e0a581691d0e0afc1f28e811cda001c9218e70800f052c0578e8905de05a474382bf0156) (ReplayFast.packedGroup 6 0x2a1c53d8a71071647ba04ac62d06fe0e042a68551038a152409b86f9284e0dec28c86e1012a189c95485990aea04fc935845d0aa227144e3898d139904fe63291dd02e902562a6854908d61b8428c8f0d06f646a47cf84730aea16646328175027e1b1c00f85c70eb2219c8e88271012a191c048850292e7349c69589731a5d17ce2f98db0845f08bc1984e6f8a32165c8308e010ad6130c2d392629cdb22ec732ca9d023626d2705ce0b1c01398e0cd83ba9c3f3d74834814f1fc50a161448285218938363d38227053e3d5a705c9870ad5380628c859702ba1b9c38a88a103363192602ceef0b0e3dec2dc4bc7978e30126ffc163244137c633790609b630e2c7a14da38d7e1b149154d858b364d7a6c1c11102f5185614486149abf060c9644d5d88de41924cbc4ab132d1a8e07b86a299ab12949234c5383ba3efa621c0d91f9130fe01d8ff098230a4c7bb4501896e14022bbc6e70aed2f4603c8e9e940703c482449f9a392304235cc6cd0d71062e032818a93d712e43b048bd917a0d424ccc6c90d9e2e8a04cc0ed013125d6400874900dd25b602983f1092610ca0a5c4b7029525462b491ac92830a6c320909a9223064c37f89108887110c8a1491988263ffa1b1c6c906c52426364889d240a21343568fbc86c71424440897110620d8c2af48b79d464a9494f42a7854e196434c46b390fe24d442786b30bb9226e8f284dd10824ed42f085a4912b19549da48839f1e404243ac221044a1a2a434c5c524752046112888c802f3b7c00b91d6901b130c8eb48038d9616f48d98fbc8fff200c2ee47e3885e10d43f0c05309351bd60f986f48fbf43f4768825f22391f6e3ed8d470cbe352a3edc6510caa35123e9cd491a9e193c6a647a99c0238da3d2d0751fde054c72146a3897a1a8a3d0c6cb0d9a32523cec4730242148409a8057009e219a3c8c5bd0f463e1429247758c92190c14d868e8ee719540be44038a6a100a3b0c5b724b11c8e02b8e1e811302247468e90839303cc0e44719a0ce0fe2386d0530d133f0c0a98e108cef08f4335c29d044d19a6366915e8cb71b2c8f44639870a1c6231ac391165118662cb93c88c2f165c309c519235118463678df0816702cc3608f9e8c1b1b3c34445df8f5619222cace0d1936103466a4583894a3b52286c1830365142e08d8aaa89cf07b42eb91d9004204ca270c2d11b6113162898473024214da234c3a51f6219e20f8c4c103e1100e02b886b086902260448e8d1f6a098c7e743ed8112097c47443eb804200c409a43e7853a40921f2c0bf12810f5e02b875887a7014c3ac43d18cde0aaa1ddcedd0e290e4e1c3839118a50dc625b847686c7120c4524361816e1294a1941c7832e071c05f83b2866b087c72b431f8482368a087c10f10d10c7619f8221073e092a17dc6390fa60d6a0fac6cf09ba103c7c78de7236a24d418392b510823e840f781f50a1614340d781a9054e1c82177d08b090e3ac215fc10b032a05da14bc04f01310a4637986c6851f19bc74c4275806a094412b829b0135099e2ea80b2849b4f6c2ef422b8cde1c4a048c67301210876214853684370b6419a812b0615085e16c8335245907ee357915e83f30b6419a8e5683e30fc423f41ed8066008c09941d595ba046c54141d3810e13049b841cf9fd63d940a88e3e83973c0c93141b78b9a171c31841a780f209ec12f920a82fb16f448c4169a3d63f54321415f81ee468a0a0d4150a5904f63278696817709047f940b388e61922055c497093a02a6078809680d3129c0c98846802f0a849ba4013829a04dca13400f93d6280c1c6839113f10036074865a8017014c75d400780da1a3c2618648800b439c73d800504fa08ec73c4005802e001c0098e81000a01a49ae4005800e02a400b80f900163a0c73880131d0239b46c2800f1cea001439f923d246a4b542f7912b10f9002e73684af095a002a002ce71001e39d47368d8502a602a400b80f9000e004c74080d700de00340028e7f232a17bc90b8f2e801f45847368d8502a602a473c80ab002e035c05f81b7259e1cfc3a392950f7202cc73b81ed001e39f2059c0ab000e004c740860b0f4d02a6003801701ee02a474240ab800e0c340558e75015239b400b8d851d0a4d7407b8e7110ea39e2055c30d016639b400b80d71b0a43ac73980a926ba39c40a99407259d02a60098e8100d3129c8b540139cda005c25284b309623a149ae800b9d12002c7434007800e439a007c1d10f51001e0038e6d1b0a02ac3a2878d1cf6003c1df83d31ce2060c749400f9b0a06dc0548e73039e005c06b80bf000e02ac39f9235042e0c340079295002639e43d48e77264a39b4034932312da0624737400f9cda02a473981cf01561cfc91a82171cf6001c00b80d71b0a017c0a981411ce2211c1e9800e815702a473981cf1b0a00fc0038e6d002e035c060806f02a639ec738935d01e6029405b8e791cfe3a040be83ef232614ec2f791b928060d848dd40a9847239ea007c07d00f6003c73b8e6f0e1a085a034ce6d002e035c6c2807d00f602a473b8e6f0e1a4892009c0071cda005c06b8d8501e639c40c192251cf60c341e8801300fa01ec87a40139cda005c0798e710306035c6c2805f1e0d001e00b80d71b0a017c7368e7d031e001c930928f249201a473a83130c2a004c2ca40699b0a)) (q (ReplayFast.packedGroup 6 0x1d9245fc0fd01ba010c08f87630ece48f43a7808b04be43ec1ba8fcd21b21f64899482180fa09ec93047db81ee140a3e9c7db0fa51cbe4cb93011edd122e20988cd27950c5624d8049092d0b060f68314843316f47de41198baa07a2073c37b012b039c9ca82c111e225a408c8aa505a2025456f8af70d9e2204422821916022b1c6ad81170a9646244e58e5d15a10866367889d109a2c246c785bd0a22443c29b409582324e5404a8aeb11e21b3c284889d23c20864580897d158d086608c837b272a2a94478821903d624ea10cc119272a0254575821902324e543978ad1012a2bac0738af7014e2c3c2458ac68e5f23c43678119272a025444b885d05822c24575862b162608640538b0f0c9e3be41db93b4843310044b841f5900e2a9208cca6f136e039c1bd838105821524370896911e21b3c1bf825b0aa2071409b81f5117e26f44da89c51372142436e8119023a230c410882b0f8a4a0c39787c31e7645c42de85c111c2085410c48c38a1225f431689c2917f0b3c36781ad27824e8c54e41f58d9e07d44de91e5138107d653b81f527820b4453d41f5917e230c31789c90c5a07d44e14a7b951226d47328341035a3c4a53bc9b9210a2a6a4e0c1ad0fca1e544e04a7582261bda537c969136e0254073837b07021524478837f153e0b445698551038a04dc4df81ad02363784789838706822a3a4dbc09501ce0dec4788ae30a922a8456a81190aa21d4a4b4c09506fe2ab41bf939512d226da4ddc4dd027926de55a8549155525a69ca837f12d22ad24d8c40f0d7125a61bf88f10aa21b3c4128db9136d246e9dd93b891e30e0416088f114fe18b4539854914fa29dc47fc6cb081e1f42478c3810fd74e5454247079b6e2f2a160d395012a0b043138aea85834e5407389bb06fe0e049ca88f113621b3c1608627123e246c5638b131bc6272c2a58adf03ea188458042c18c460dec9ca837f11e225a43f5872d154a24844e58ac70a962b7c2848a6f0fca21044548707162e0b046de93e28e0f15e41c592b10e0e23fc2d24a6f904625f430e8b008fd706b43f583c5070a1f2c3118aa51d462c5a4e0ca9d1d462b823f5c7eb108a4a5c2d4857527c6188c58b496986fe0dec1c080e7272a25a44dd88f1038a189c5528a9513960d4c1c381ad23de41a43f583b5108a2b1c2d485af0aea13749f18b1292d3039c9ca89691377189c57b496987024e544b489b18c4e2a124b4c627272a246c48f837f11e218843128b01158e2c4c0fa854b15bd23c63138ab491d71b9c1f78d85089d22ee19f922c916f09fc442c04524a24902433cbc118451fe622e86758cfa3b5a160c67527c61f2c2bb86a70b3a0ebc160422f832e3ec2089c17b022600cc3778d8302f203440ce9263033608bc22747ad803a3f723cac8410fca06b48f78db50b511db60cb83ba8e7b42c4570473b805604ca39cc23f20391bde36186c1022917ce3408ed681cf153c073459980b24b92202c28726350a8699b9328850f166455b83911515039e04a838106f615342a380e7050e1db4575898b15be04645524287a41e2a120d2c9e70dfa1fe2073c1a50a8e153404a838106f61cb40738a79150e2a1453b8a6f14e61b9c2c687110e2a0a84143873927710a1e4d88a770dee0e1447888871122208c3f68211078a102c0d1814f14ea16e427a83b1273229b2073c3810a9a06942a3809506f6039c101d39515bd039e07381aba72a2baa073c0e71cda2a92073c11901ce262a08cd4152771039e16885a111761e5408e811b02321b9c2c68715118622fc4dc83850dee221c44887bd10461fb41788211078a0f0c20280e70f9e0d741ad816503a235ca0d2c5470a9a0e041bf8aab156a29c44b489b6812b0e041bd837f012a04fc1438547034a06ac55b8ab5153229c44db82d10a161cea0d5c54f050d0696143854f06f6151c77781630b420dfc09f85590702080c0d58867034a399408d85f315c106ae1018287012a0e041bd85470ed60dfc09f87ac834b2a1c53788ef11d64a7c1c593a5116e224439e84b5034a06ac3f68f3d05024ac2433c9cd136217cc4da47f9a41e27a23d6c5470ff2483c8988b9e840702541bd82870a8e153c1c088850b0e1eb41bf813f0a322c5c4339263040645fa4c5d0311395080e143854f070214641bd8eef0b0e1bbc95487ad24c60fdc2a381371e1a31940888e69017a30141018625209a052c02d4867826e0ed41a98e5513961d767ae8fe302a238da143c09506fe0dec09f82870d634e5458b428790ce02541bf920f156a0a1c04a83810a3215b42ba875d0a961ac23aec6cf15091ac657b89c1279d0a1e28c856d06fe0dec1c080950aea15643b5889725062a9455a898b0716370493b86af0d620d6c1438af700f6479442093cf1f4206a40d7891b15be1d748af92391ed5262e1c5889724ee4a0c3588ee290cf4e541bf837b027e058c04a8381150a2c5c367889725062ad46d88aa48b330e2c1c38a96827f165c0ae86e7027d02561bd837f0dc2153404a859702ba04fe38a8e6f1cc502561bd8381012a0dfc09f8a6f06fe0dec1c08095027e152454e860d0aa226d209fc5490b3229dc4c587e50aa204fa2ccc5490a321544367859905a21b3c44b88811ab64a0c422811b0f2a1d4c4dd89b7137236c46ff8bc48b332b245558ad51576370c4de413f9362) (q (ReplayFast.packedGroup 6 0xdf45c1837f03ee2cd2126c2450aa20d8c1228165049a101c20a83b7170a2cdc50c82d1023607cc17a87c1109e4bac1ad43b7880e14241db441599422e248428a1c880f0df40b2435b8c4e328a126cc1f18362c94284837d16de0d6c0f9811b1302209c415884f0f8609321dbca731372046c334436386fe05921adc55113f5059655d824502ca2af43d0835b0a121e845398881105226041aec55113710d6e1c08abd158a14244b88a59155210046e683b7170108d6029823486b3371431b42d7a72a329a122cac70f4240520b3c29903ce1af47e6416582ce18bc0b24243a16e2a847aa416782ca059c3128c91133a322a0b3c1671942324c6538c871b59059e0b381650f42090c12282d71932327423088811062239464b93e30aea157c357920485af0b5c9f185751c124f8c2ba8cc506c638b465642d78f421424209835b08c216fc70493d305ae15d4424884f0c9a1c44416885d0da2159431d835910f10d6e3e88cbc85af1184430424582ce05943d08245193a1bec3eb88e5192e4f8c33687cb18fe15d422e8385047e461435b835a848b059431282430f42104c44e884d279610243568919197d090e0b381650f42325465c8509048632d42308d97230e15d49f18cb30daa170496d82d6848732e4284866f133a32cc9f1866d0f9615d422e83850abe170c8464167983e306c66f8c1882cb2ae433a87a1157e05946498c871665059655f81650486059c64d84612102193c3138c9684872afc33a81651932260c52a86271979059e20984611c12373c430416582ca324470b8c8882cb19d43d0870b192630644b58c991936259c64a8c9d08c21cd464b86e502ca312c343824106fe2cd20b2c461112e23443439081105a4a0c2038415048a090c326865309b605946cb85630d6e15d431c835c82cb05940b3872089b7136c15692b48e6b1cd464d4b3391a23292385c7a10cea2afc20988d1198a21fc4278baf279519d638586bd0cea2cca35ec6bd1d72159c820470b8e16189c599cb3315712e064398dcf23092cce55d87a1166632846518c870fa12cce66f8abe8e171c2c8cb86312032173433e87fb01ce0dd2385c70b0c96039c6688c8f1666322c6938c4919121e8443f884f25d607cc1be8b809a4f1e846934cd18c96039c668864b0f422afc66f8c9b166a349c6258c9710fe213c97581f306fa2e0a693d1e510de4e8457e4cdf882625c2325c5cd0cfa192a385c70b19be1b7c8ef93910d0a039c1284cdf8cea18c2668cca11926328c6438a5498cb104c52a470b8532039c12881e703ca1c2a611c0930935304604f8d6b009e14da5e2cc9d1b9232e2570c6c70f571cb43d54ab795fa37ec4374aa18ba63e5254ec6e725512a6e33e93e095330f8c20c4a8ba00a4baa544c453210d2a1e362853694fb161c9544a7b870e3b9c8b840a3814601c253bd0a7212617dc8564a6f8b9a19f43fd4a579cc21b048d44a558d961f421b9c6c706e63f6a529c6430c920a6c7ed49c18532368a4dbc3b11f6111a623483a51d31265e1d4822a92fb12141ca475781061d5a4b4c4a91f7524a64948ecd01d63b02494c0dd01be446a12ec25d1d6523c638883bc8a1f42e4008850e91c301ec6c445678ace130475c432f8b460cba45fc0c306f20ee23ecc6cb0d9a33f23bdd1770a6d1d9e6e38f048a43148480184ad200d148625884ab2015147e290851f006d1d966058c83070e31123adc4a90d2a13aa0a1c10502851cae0ac90c10bd9130e0688476880b087c11e43d586ea484419443c189863d2a197c4a301d20064982431383360dbc6324287991633442078cde84e702f40688502845310141438aa683ef07cc49d41d583aa27220e8c4a90e55071e7928004830b08a488d81f7030a3fac1bc838106fa4c0c11a90ab0616491400f8e3f039e1afc7bd903303a244cc0cb83b5038e16cc1dd41d19ff21cfc94a80e3125243641ba90fb03a20974123422983ee06147f583791eca09cc185924507020df416e8ec3039e43ec9b49133065e08c486c42018e260e9c38a41f7830a0de476681f721560c2c922838106fa0b74100911b1d8643ec1308a5314aa295c1c39369226508067b28ecd06f207dc18586bf0d8a0e047f582ed039e22fa0fbc2011eca06147f5837903ee446c9b6822921f643640e78313065e44ca189c19707aa0a4c60883b305b21ba419641f79eca3b3402180791fd60de417680dd03ee07641ba936b17f20a6c86c80cf04f244cc8a7818f06260f0481981cf01fa1d6c81b43c19eca3fac07e837902f2073c79a84af096a0f020fbcecd05da07dc87d43c1a29a15a48a441f784be03747b280431fd603f4045874f0ece073c08f41859eca3fac07e82ed1af641c40a78183070207dc766804301b6047c90f87670e9e022c1e081852266462c1c4825f21f50f061bc90ab06164cac13082dd22363b0c87d41f786fa0e04838837905da38fc3bd90ab0616491416e8765017e02f407782510766446c87d9133078207da3b2c3810ef60c2c36186c520e238fc07081611eca3fac0a78097013a0874029913b0bda3d9471f803d05da270c3b2840f13791dee028877b012d06160c280fd023e487c3b183c1247a446c3ec822921b11dee7f580ed20e23d943bd8e3e819331946c180c91aba1bca461c03d01c2055403747659c7e3d947f581cf01fa) (ReplayFast.packedGroup 6 0x3452622cceb1a7e351c2458d0e984f2d946a58c451816343c4798d4e97cb32d465e8cc31f06331a5a0cc2717ca33845a088f319c930ee45d8cce96bb30ec5ae4b5797ea30d46908b57279a349261dcc3b180133d6691840f19e930ee6a08cfb187634e224cc9531c01020604080870172031c24c460b8c1608f2705ce0b0eb618c2707c0b90186070a705c2090c610d8602083609433286451285791435180630090e29b9f382c6e7845308ae4572705d1571c8a11548a94e09a3ae12f464e4e018b9a1e1428d80369bff4b549fb91ea9bf34fbc3ba4de3806610d2658ccc9192213646584de19442285426c8a1a9b9f391c2288e4a945b181c11e4a29945a291426b8a288ce319c423b4dc39b8638426e6c1511fcd37266cf83de945b135426e8a2c9b8f47fc7ba80d91d99371605386ad0999370e86a845521b1001e003864485370a6c1284dc18c8a191c04387aa9b7f015c6494dbd80ae10d26ddd0a708aa42aa6dcc0d901c23aa26dad117222a114c7134db185060a2c14491049b5b342c2058ce89b4700cc01181349b3f02fc6cf487790ee09cc90085029b3f033c0e14d9789721f6a6bdc03d0076001234ec4dd0d39110e2218d7b267e38fa6c7c42709f536266168241169136161208b4c9b07135467549b18b7e26c2398c64f0e6135eea1a84511c7121de069927c8d3b21dc34e4d73852a1a2a6b5d1c317e1354629886c69a5f379c2f08dea9a5723342044d27881e1ace36686b2891716f42454cf38de6337e33a93de90bf00cc0ba43599096217c1ac93d2853b1884369412d853a049e14f871280d74224035923b024e04b43794cd384124a9c64cc34924c9321e16f82dd0bda108c2158036983321243534a07999e1364679477f884a1a1a285c77f0a16281a579d1d911412b3e6808cd304323262561cc19026929ce56189c715e639745674931926229ca57ac165193d1d6e91d9089190e01aa368cab3035a2bd219dc33b0da1169e66885a6874b0e741d240eb81d61d6a012c4a70049160e070858299a31b9c6c24cbb82ca32ea3ecc6c90fb127061b689c08a2b14546dd41a781ba069a0fdc6a903f5074614081d086c311541b043ed85460fb2090c519024100360c3800c804b061c012431185160c4265fcaaf138606b45774cad809e224a30dc6eb0d86186c3434a27881e10345134c258d8e0fcc2998f168a2f1b1428b85150cda0c2a58ac40f081a3092549caa3161a2a4c53380bb162922fe06288be8c37112c30d46ed85b21bb41998225065932968e381f10a891266281849899471b146dd82dd170a087434346d78d924794443929f240a1b5c54b476d8eda1c52650c4bb097a23c264ecedf219e475a5eac6511a6d2f265e48bd4992b15d47504911896a24423e7c7cf0fda29ea3e2c7bb0f8a472a61dc8f31875324e7288134991f00dc3798dc699170ebc33d93ea9913082c0ff8036990f17242e58b84989323942dc4c1f8b8e396a60dcd1d23d913de260831489df13dc27780d49833476472845938dd20ec42c94c0fa3b2396a5f0c5110a892f360f38646978302f4060859e975f0ebc06a4b8582622e121e9c49707a6126a5c4d3a709920aaa46fc46111bd2e160948036970706fc5c0c33916df0b0c1ef47e7a5421f9c958439b87360ce41694b3784fe01a210dc20704352cd633a86c69667354459c451b8a3620c2592c5cd13512b162848e0f20192af64338ac69573065c90081c290cf483c0b2936517c119fe33f868101a90e4e4338bcd10ce0e4c607486790ce0e1c5e08be085830b046df4aa9a722095a4b1c6cb12c52a861fc91b882cf19bc0b3822a859319bc23482c923c5090e1208df882cf059c1214a599fd21c4a4ced395199105960b2896b8a9209324b3c115043a00da15ec59715390ade15b82bd01a924ae2dc8fc70775246605f91a091cb030406881c091a3157439748bb9176234424284831d8d234689c84891d9522ee7669149090e44ea1d2c3a300ee0e922c9c5930e2913860f984e08ef71b7c48a8f190ef60eea43cc6750659218633e91808ef7034434544698aee11a215cc2c305711cb6396877a8eaf1cb43ab451f8e5a147a3b3c72d0ecd08063968200802f1cb400b48498e5a24aa2efc72d0bbd074e39681d2821f1cb408741018e5a0402418c72d1c350a46396829081231cb404844698e5a11a2415c72d23891f2e396924c80171cb400547358e5a4492385c72d21991bce396910c85731cb415c46d18e5a3e2a35ec72d1f810e9639683a48d5f1cb47be46798e5a19e21d3c72d074d1ab63968eba8d0f1cb437944f58e5a13d233ac72d1cd119b63968e188caf1cb46cf46538e5a4dca21ec72d087918ee3968ffa8c731cb47b646378e5a195a06ac72d01a900de39680368bff1cb48bb4245846e1a9a0b2cabb02ca09142a885fe8b5716ac6e793b48bff29cc30689b882cb0de40b245c38c4e287a2b7c5d31b9515962098a148ac70b841d488ba880f16247ce8e350add0d6e2098ab882cb0594203835a89b70a6411544078b2e4f8c54e435b82ca0d6c20386170b2e11ac8308e011e3217fc345441585aa16fc12082fa880f05942cb835b02ca14647058914876f15f42b7416586b618bc0b243638d7e1b0c16e822b17f23d521adcabf1c2e2b1a17ac5cd1e2109369ca8ac682cb05941268c19192a)))) (q (q (ReplayFast.packedGroup 6 0x227c4a7837d06f20e0453986310aa20ed43ae89b4929f0de41be93950702189c3108abd0fb2331c7db8d27129d227e1eb830b05ba1b0c1c0837906fa227c6258d230c8a3b3c70b489f8702003c6d483d70616328c1bc86c305ba0df4313855702c22464128919f110728b432240af88e611b402d80931eb202bc6e780d51d9e182a3cecfb7178e220c5e145cf913e12721ebc5cf05fe003c1c0837906fa281c50a862d0dc215441eb8da307d61e742eb86c719261464656479d9b463c2c1f5879d15262a842a24a939b521b040878d23009e02fc4364a7387262f1c6938bc2942b281c2e7837d06f20ed41c08a15272a01b43e98c271f6e35fc6d5889723ca23cc8bd886f26f21a6464282a916cd285650385cf142a029c08b8401258e1b4c56f4a158b9e18c2503c5cf001e1d6c4a6c5490c6121b67c6849e8b9f0df41bc86270c422af417f8117076a0e0408088270b9e4e546638d2715bd173e31085cf15791a8e68482cb01ee127a2e7c5cd0dd618841eb90e305ea373c3518a2c82030bfc5928100801f0df41c08379001e18b431385cf0a920ed427d894d0c7e47944208897250645ec2a8806d076a2ac45498a730e6244d231fc6cb140e32f22e8c7ab0c7e02146e045cf8702003c313837908920df4007862d0aa20de431385491cda071421784fb076a373c50a400f86fa0de41da83810b9e0c2c36286bf001e4e545548fb70ba2188455e886d181736b4613486da72a3edc1da854b15f22a5444b8b0f162e45ec55a886d16252b3e31089099c1a348c346cecf0479003e1bc83810b9e0c2c36182dd001e348c76786311c1a08f2007c3790b9e13ec1be83b50c422af4007868d085e30c4310837d06f213ec2e78abd001e1a344848ace8d1b0ed42a581c50f5228a40c2400f957a3edc5e389090a960714a13800e8b9f0df41bc83b51a7e4e547db85cf0ba34e5427d806d0fa635fc8b18897196245b48bd8c831a9e1c0c60545cf86fa0de49ca8fb709f60ed41c08621157a04042178c2718be45b48ab4101a72a0bfc1c08379135204c409485d10202173c8db80c50d1934fe1bc83811a7e362431885c7014e015c2188db307e232ea224d2d51cba0fec22487749b1334fc3188535014d077e06980c1000e0b2c0ef823c9a7f362417f811706fa0de41da8621164a2af40fd8d3e9b130bfc08b837906fa0e4c6c486d31f6d36263108b25104d31066208c28918b37b4462906a9b0b15343184d11a1fe42bc1308ed2989732cc6258e35053e08f2485ce3720d23f8c4858ec48d1b1a3404283b5134e24cc4ab89ad13563edc9774c4198ae2f9c5a18f1f19d123ce6208b631a8a35244798c0699f34564882840f0f3130b66ab8d448f33342c6c28c2e8f2f30b467f8cf925de2d223bcc7790f2e1e62686c40f1a15336610480a6998f30f46a18c0316be336467e4cc38ba609d613a8cc299771dd40698d22996702fc060868e8c7f01b43d5863f018a331a626c5d31ca9312e14a82ca97bb4b1c5f64bdb8d9636223bccd110ef234322f1ccb3196e32ec5ee8e2318990a1e2f192eb08260a1a57ac7a1192e326c57a8c4b1c462f6a680c6cb1aae1f446804e6d978e2f0c1c988ff1791344e68786511a2539364268408904f2f1c7db8bc3081e14b44138829109e223c88886f09a7f10bc55e84fb186330c462fce6d1cde33f2618d15722da2c4a5f1d3951f6e2f8a5f2cdd7236a39845f2840f0b7a34025fecc3d1a7e31e46a18e4d1a692b3e5678bfd1a852b3e9078b0093071b2c44e8dd7236a21344c18ace979f16f462f4bc398622f3c1c5838d178536263668d711b1233e26bec6cb113a213473092eb0b7e2c12503c6cd140e35f24a6c393178e2f24802894c9ceb1aec72a4e73a72a1f4c6a48c7d0e06301a5f1cc3d180634ec16a8be29b5b10bc27d916d22ae440c6d68e6d1cde3622738c6490536190a737c40b081e338a736c40d081e335a6b3c9330482255a66cc8f31a752f8e61e939316bd253e4a78b4c962b45b465846c9814e1ab452941fb8d92479444389090de2483c0fd8cfe92132424693920f19b12be60e28af893ef27dc4e54a13801e284a57cc6cb197e359a509c3b5038a284a550c0cf0b3e2f040698e34819f033c05e8e348bff1b0483b85fe942732fc83449f7a3f6284c57c90df13ed25661da81c5272a293c7db87a8818f0ed488080c6929f342c9c98c2e8a8314ec2a08aa0929b16f42ee8219081e2c545f1838718a924f603693951f6e1f4c89a48c588a641b2063c0c7018607142cf88c50f523d3c49e894f129a25624dac9af137a27344e389b511e626ca527d395140227d416a9395001e27545008a4b149e1b2c9c94e69978e2a2c5e44e65817e089a50ac4fb076a0e4c3d48a15142e378450e841322ad398e31785569a8f0b6c34382751a8d398636592729cbb113c9fb92d501a62f3272ace8b0c8505a63568e8b02d134860198d209c97033c05e82ca9c8f46d45e34e45819e02f41288c7f0c8a089c6b4cd69047938d616590449c37181c32240af819e034412882cb0c8a02bc11e4e198c8a385e1ba823c9c2b4eb49758d449a971b9c3418e149a8f1b0c66186869a4709440034d2188ea3f12672c8bb15a133860c89034999f41dc3b34cc78ba637048db868e998711c43244cbd8d961b3467d4bd58c9e2f5265accfb2772) (ReplayFast.packedGroup 6 0x2763ec864d1602027458b40858dd61f6440786c115520212063c5b10dd608a41da85cd05ea254c36387850c9a1a0428c80c702f604020d0c3b5157a08a437587d91b9e1d641f9801f0fc630140f88b0105ea349c3268d0f18c621cc5a641018b6e068427a40c798be1f64580845b013b47f469386db17d902165808b0f126e344c67c401b801e0d2c318800f06960df41a485570a22040429b840105f22c949ca868c801f006c2a7801b0aa20274007838106f20df43158abd0fb20b2c0429395198e227442685ff1b5623cc2078408810b0df41bc8381001e0274063862b05962af4042801b076a189411183e503fa081c17e877f1e1e373c054849d08e200dc28e8161022a246435743e586fa0c2c36286bf0d860b7483b8a5308da3914424823d0f4e3bcc11342cb8f3a2af2063c00f0c5617fc1be83790702003c04e811706120b2c00d812b024a0bfc04283b5157a1f640639395198e36ac44e88f3081e3932063c77f1e1e031a0fdc6910d4d02161c0837d06f20ed4007809d010a18ac2178abd003618943ce81fb0446373c60d8160810b003c315808484474b5472e8035189902161be8379070202742ff811705962af4217801b0256049418482ff001e0ed40fd80c7010a021c3d4864683f71f649ca8be31a4e36aa063c7ab21c6373c34f86a51c3102762a5801b801e18bc007809d0c56159406384f3278e0df41bc83810bfe006c0fd822307ca239411a849b07e210d4010801f040e089c185823d0d8a1afc36188491c8a18fa111c4f3278e168455e8223076a24b42c5858f10921a9c4858053012e10d473583f504e9031e413801b801e18bc2a3837d06f217fc007809d0c5607ec200801b038a15942148515076a031c343830b03d6387c8da8a128acb07ec007862b085e151c2b246d38e6a0c2a2b2c09d03f6003c315837d06f217fc317840100360ed40e28e1f001e18bc04e81fb0c5610bc3d6851706fa0de41c085ff0802006c7dc8ffd149e27dc2ba85650616081c3d581688acb1afc3618a5325aa2f820fdc00f0c5618bc0fd435b95760d6c55f451b942e159450e41fb86fa0de42ff81fb001e398c55e8223076a146c2798c1525aa373a28dcabd04460ed4896851b1579088e5e18bc7081e006a0fdc09d120e088a04ec00f0c5602740fd85f39b4636f20fdc535013b003c317837d06f2003c3158abd10da1b4c1f58da3022e17fc1da888306f20c243158abd05fe0e0444f93950bae095c3cb84f309f207ec04e85f2913f39746e7869f0d4a16c411e87a71aaa1912441cbc917862f1c2de840f119a1772436c6d3104f398c00746d38a8e0df41bc800f0c5e1b4c315838112b11ea635087a9047a0a7c0f182268da70df4007862f06f21b4c7db83090c562af4098812905fe17fc1da8381018e1eac41346d38bfe1b4a413c7a91b82190c1ba92d5047a1a946e747a98d3e1e5e8718dce8bff189400745f393aa292c517840d1a210f5e2f9853703fa081c2ff42cb97864f0c7db40af9d9e0b2a007c3d7041202bc6c2800e8eff1d643cb842e87af003c2a683d68bc719141ba85e287af02bc1be8379076a0f5c49e4727885a1dfa1ebc38106f21c9c2e383d706160b7456743d78e4e0f5c057800f07020de43d4854f07d51ea62e389088e4f18c4057c627015e188455e41f187e2362c0f88c4908fd1b5e200868d961e355c580463f9b16301465240af8c42189c1eb80af272a1f645878b01126e2b7a2f9ca870615088e28b853683f716dc3d440af92a602bc0fe820705fa3802057c62106fa0de400786270b9a254c1c081fb06161b1435f82dd14a6088c6a385cd0be608a42e685a1076a02bc4b6823d1d9e467448540af957a08a42e68953076a02ba111c3790c420f5c1be8627044517ce1ba8e1a844710bc55e83b50a3608a489641fb8c420f5c1be83790b9a0e040fd82751b7a17342f1822306ea1a8c44145e38d1a0a1a0fdc37d06f2189c3108abd07ae045c41383b5085e44b43138621157a045c0fd8c5e8a371b5c62f43d78a8e003a1c9c5cd0be64dac32442878d4608f2007c37d06f20e0400781eb03fa08241eb8257050e189c2a4839317ca0ed45ed806d16ba178c5ab87270aa232fa143c381001e08241eb837903fa095c1be939503d60ed455e8fb7050e2f6c663887f236a213c9d68d0c850f0e04007820907ae0de40fe837d050e36a4103830903d61cb42008257272a3edc1da8b0f0a361b2c6b88c3d04822d7a28dc97b17c50f5e143800f05fa081c10481fd07020de41be83d70a3618fc3ac8797886a1aec13a463f83d618fc3d085e310fe213c9758ac08c7f07ac1c98449076a373c054886d017e348c2dd8e6115ae2bec5818a91155e2bfc3668e2287270e4c5e38bc3081e391a28dc00f07ae08244a64287801e0bf4103820903fa0c240f5837d06f20ed41c084fb050e095c28d806d1cd2227c217863f1afa2d742f18b570f2e13745a0840b22ad227e0078209050e0c240fe820705fa253428dc38106f2095c1be9395076a189c55e8fb71816248439684331f72146a143c381001e082427d820703fa0c240f5837d06f20ed41eb8499113e39b431f889d109a11246e785e3050e2bd244fc5ff0a6d12662198fb90d5a174c65d43d785fa081c0fe8498801f003c6d483d706161b0c64383d706160b340078da91946)) (q (ReplayFast.packedGroup 6 0x1b143618a53232e110a087c6e706fa08242e38cd9021e19e2261c94d0b8e3364831871a872f0df42c68397193a38242a78c48872f4e540db854d0eda077c2a387d905b215bc6a591d70c9a16341be844f0f061f5c336830b022e311426183968edb0df42c686e70eda24aa1c3c4011af22f7496382cd1a1634146318c2f0f32343c2e0864f070e0bea115c66f0f3a08aa3f4cd271a011f8e63c8d3b187a300c84b8b5e8faf26144d1897f18ca266a3e7c4dd09ae2b2a3b2cd2718c21d946938bce8f5b1b2c6938873276a2cfc6c38b468ecb349c7c88c548a2f0c2c10381fd0702145c08a85328a3b14745794299a3d20a643b24219843205923d4ca9516122a9456f8aeb161e2c0436e82d50a1226c22dfd4172849049e113866b024d03162d9876c80ef00dc062807714b106de18281b68917295461642198d961bec43f87d7109e31047de82190b7e35120dbc48b036e0d2c1a485570666006c1bc86e706fa16343b687a8836f0ccc00d848b036e18ac17c85110dce228429b8ffd07e6175a3d4c8a70b711c5e8c092110e25190e9e78cdc8b170ecc52c448b86f206dc199801b06920d2c1be82f90916155c37385110c621b1c2f285368917327476f858d01a24ca20dbc381036d0b2e636939f18c507c60f882ca872f2d0c5b18b4d09162d7a165d36114d107c614c81f10f510a6637d91e90fda0f245948387164106de1a5939512420de4199801b06960df414c813f004600842c58397036e1c443898f9517f2191a0dbc1b70595130e4398ab4872f008c35d864305960e5c32284c30e2d0b2e01180210d0a1a0c12884770c910a661bc83330036059c14c833305950a663d683790666006c1be87cf0e221c4c0cf83b301a60a643eec6450c8e174c23b47cf8666006c34183790f5a1f3418282f90ade11dc3e786490d8204543d547cf8666006c342834b06f21eb417c8fdb0a2218c46bc8cd88f9b05e40cd819d0e291eb619986e70035130e5fc8299076600d426147a994020e1c4fa479da04a1c423cbca291bc11dfe449804f0152025c24b80c110c91d561048333248a04940fc821f006e46dc64e8da88e6b1b0437485570b4e382460990f283bf0824199924519b2015c1bc81df025e04946d985ff1b89077e16c82090666491466c85c7184a1ba4315906306fa3c840f48425170a077c6fc40b7807e02da38dc7271b411c260e38f22821f015c2e390631b66472408786c88cf31b9c18586c5027e294c6a593ee8c871c247ca864288431bbc16c8e33006d101637782d9191615dc4db82bd181e1f7406a884909de126c24b8093084200dc33684048bbf4914607866c87a71bbc16c837d191615dc4db813f0fba0f4c277801d0d01085e092821688b704c4094845a87f7164c33c42178dde0b641be821b042e22fc77b8767021e00dc1fd854482433b841ff81208a3f22fc28f85de8dd708b436bc2d91cad1ab62198fb90d5a313231fc2d906fa085c0fc863f0442049428e811506f221ea2c7c6ef05b249144b2858f0d3e0fac37786d7010e18f43b38dbf133d163e2c792ec8daf126c24b804f0eb11abe323837125d91a36110824f8bbe48b20f4d245025204c43d582d906f20df42898d21170a087c0f4824f0bbe4952340c02f086a3c3a13ac7ab04ea00da31fc21b05b20df410b81f9117e087c3d587668bff0dd45fc824a8bbf21ec77b856c86c30d8483b4475806e11d42ef458f89e6398a2c5c66f0b160a7435386bb1d863d522c5c29d06e239d22b2c5d727bd01767c18f8700b90ca637483af04420ca2299c7ab006e4ce432186490d0a0942238c6c70a6e0fd42eb446b94ea396a22dc4290bae00dc36385331e1d10a6210933901550f963d593de878716f42fe43b58a522b621b0c6c11e190c461f1836085eb0dd480c42cb86fa0de409f801a82cf19bc3738df102cd0a76337816782ce1c4211dc67d23ad006e00d862b0702003c1a582cb152a0a7400783790596006c1a58625154a29a4580823b16110b2e1c0801b053a0de4312920f152e2a9c5818a6b161647e44aa88870f9e224214ec29d06fa003c1a58ab4853b0df49078c7b12062f6211dc5bd0d96479437d87e50fae29ec7304229a17a45c2108cab503e306b457b41a19a76338c69a8d431dda345a0bdd3b90a5a104c66d40c7838a32fc65c80bb8eaa268422b8a888037003c1a5939516260df4007834b018e0de400d8381272a3edc0bd80bb03421da445887ed07860aa453440bba72a32045eb80bb0ca21b6c38d41a1a72a301c7398b63071a381a00dc6210035031e007834b018e068458940c786fa0de41da801b0c4233642e380c7001e08cc11d834b03423edc0f88c8504220e045b341f186fa003c1a583790342006c3108cd9041208ec0f842118552374c1e190cb1c52447c3f480e508aa1cdc1888afc83e310040f88fb7076a0e0453482a91aee4d820f8cfb70b8e314463e86550ed222a445688230e6e4f5c62b875b18c60844636846b08e61dd20d0c29d003502ee9ca8c8117ae2cc405d8c1682f74e545b38c471a9e32146068e9b0f99006e007834b003618c2080c5350be5031e96a87430c8502762a3842e811302240a88d8c810b02e4077805b0521006e0428547003502161be800f069608cc00d8349272a0be41bc83b5157a08a430083810342031c04e86d70109) (q (ReplayFast.packedGroup 6 0x1dc37382bd0f9a003c087862b0a224e540f181f9030a0c2a0fcc9211945078e37393af06c6145a062c7d9185e2fb46318799045101de1c0810f001e4e54062854b00ee0b6430c81f90436087c1ba81e3022e049416587d906b60be21c3c1eb1cc10d6e4c2939f13110be63b3803704ea0ffc1fa80aa859707e410f821b05b2003c1048dc50eaa17246e541e383f208b4922407786fa04fc03b82ff06fa4e54062800f0a9601dc08b810f06b61f6409582f903d621fc39b8b1305961b9c0b2875903c62d346938b5e86b7049409581170a96153c17f8209272a36a437985ed11421004283835b0d9a2b7a1adc89d23c214ac56f4077818a18c400782091932334c36286bf0d860b7416f842308561b2403b42fd8dee1d9a062c631018a1ba4087800f06fa08243ad824f248a04fc6d182fd060b1dfc2f642fd8dd21cd46df42f99602412c58440c5818a18c20f1c37d001e21cc8b9864d0996125c24f8d0905f2025c11e803503c603042f1847e85f33424027823d1cca025a062c37d001e4e54104875b0189093e104875b19b2171c83184230856324c18586c30d0e10ac2f6410f870208e408741158c2e357428c85d71141043e1be800f06660d2408a810f049e155a14cc71709b608aa127d1d71dbe163433d83b3032e24b2087c10f0c610456087837d06920ccc00793950dce151c15e851116021b2c0f487cd05f20c143638345043a0454200848b03e34ebc2ea853283d32ad44e5829903e21b420dbc021012d043e007875b06920ccc9ca837d0c56031637385571dbe163406283850b7229a458984cb1ba62ad2007c379001d02ee11681a0801f06dc087800f01760b6428c86ef06fa1a340d041df8a32093a0bdc00f0a26440469081290cda07a20b3c2d907d60482063c00f248a081c0fe82d906fa1b5c110851f245902ee0bd8551036e043c00780c703be0fac05d81671b46175c23e817b0c5e153427d837d07023fdc08b842f1d3a141c33487791876340436589830bb60bf20d0c965001d02ee0ef80c7036e043c007863f1b460fac1be817b0a9a18bc1c081671fee045c37789650bfe088410c8e5d0b760e1c323847701a20ee405d86cb0d9a2be45e98b02817713ec08b842f10fe213c0d080bb06b50e1e2dd84fb085e19344c382fd0d960e1c3d042fda3ca220443f88411052213c0d082fd0b2a0d6c3d6876485fb13ec2178cbf196a2b341c390951955068696385dd15ad05ee9ca810f02ce031c17e837d034206dc00782d90fb2077c08b8881105248b40bd83851b550bf608781b7001e0e0437780c702ce077c9ca847b0c7e368c1f589650bfe1abc1f58da30bfe0f5c2dd864d041e1f6417e83fb1a8511ee9ca81b7001e0e043ec839706fa479443f88a9109e25945fe90e10431077e0db810f001e1bac9224167836e043c00786ef05b208241858965043e088410b81b7021e003c37780c704122594107838105b20c2c9ca862d03be0f544fc862b0bda01b43e985bb08e22c4c9da84cb0fa601b417e816688e31b343cc8d7485fb479458488570db217f20b3cced1d3633346a784d72225031e2a480c7036e043c007837d272a24840b381a10d962c5c58485bd05fa331464888df194d1086210800e82cf14442618e9c818f06dc087800f0a960df41c082d9272a077c0b3854727be04a409885bb0ba617543d5843327f246dc05c84fd0a92031c17e897887f733b466688031a910e5e62f8bc483430e5c0d043d78ce239521cbc7711a85086610f82211a45059e0db800f0702077c92281fd040e0f5c3568498821f0e041be813f021e4e543178921043206dc16c83970c56059c58081651cc6395c10d821f0ece16ec17e4167821e18bc9ca839702ce2484315857708f606dc8eb842f08e23fdc2ef83fb09f233922efcedf23ae1b9c1be854f05422b0c1f580bd040e049c6b44471821e4e540b3862f124218ac0db847105b249142ef81eb1b9616ec7308b0088e3043c9ca81670c5e18ac1cb87a902c90e5e087862b02ca086416c93df0b764e54087862f0c562c0417ec6cb10fe213c7de8ad084330df49ca810f0c5e059c3158218830b07f4238410f86fa0e5c08782fd0c5a15240b2842f09f6154433c82d9030a0fac6d185d721c602ea33cc2fd036e15442a4810f06fa061418483eb0b950e1e0e28acd197e2bfc26b82ef20fd061617e810f072e06dc316854902ca061457f85950fd1061627d87cf03090bf631882fd072e06dc9ca8209070e0b6492289210aae395c10d8125043e323a1c3c679272a0e5c08782fd1242155c09581250de6045c10486e7272a0df41c385ec8cf30df409f81b704120c2c36182fd0bda10049ca8adf12e22baa2e5c6e7024e033c11e83bb0b3635cc9a8871285fb4e540878921072e06dc17e82d927be16ec2618b0102ca1b2c8d991e51f7a21bc6758cdd19ce26ec67444c3841217242e58b8524890bf61cb84fb057a4e54087837d036e0bf410cc21916010bf69ca89210a22082417e812902621bcc38d8ff70dce367467242fd86161c9c29b410f836e130c08782fd0aa218c217ec4c31a960bf46d1844f072e06dc087842f02ca13ec22140bb838a02ec65f8fa91006349c56442fd86fa04fc1cb84c3036e043c6a5842f02ca13ec33c82fd0ade113c22146798dce0e5c26181b7021e10bc0b284fb0616) (ReplayFast.packedGroup 6 0x8320dcc31d07462e247d882b903720352115c6cb04550a86171833485331e4c54041bb83763e22143c0690e95093e10681d91071091695b8c3e845722746a98e60845308a46708f92845306240c68fec80173ff47dc800a843719341ac41138376044a0dac055036a04ca10bcffd1f31083e073838280ef164c37480770e224fac2c88bae84131ba44cb42078b7a07cc73041fd945628cc2058a1c83f7289c28d41f9a0ae08f2064c2db019107c628a896683d3130416041e3801e3cb20efc28d122106f60c488e08193020c06441b9837a0f7a0d0c85f118d06166f4893e82f7380c22990a68243418c05385c7085a04820b3c6ef14f9057e1d48382827f19545884131885a1094679412f8a7216e2092cd9f238649640fd4121884a337a08ac39d051d044e0df8090815f06e40de80ae821f416c81c4101a25e44cc22a8e36819f12f418a40c588ba19348f540bb832222f2057d06300ed02161d88bae80ef1a1434180d4801f0de4007401b99ee104c66e400f801e189c00786ed07024e541be8077015e006c09780850189006e092812b0036003c2e6867d05ea41f43fd861b1062150c9f040af86fa4e5403b8381010a02bc05d80c5960203146938abc81770d241c0801b001e173433e82f520fa1fec225901301760b7416f8ec30cda182a05dc00f06161e1433640af8a9601de0078625070201dc9ca837d010a2c0436581e880ef006c1be8edf0542065c1c2800f23ae19f432685471c5a4e541c0862121e61f64265807714d21a6c58940858c42003a03bcb3118f22f5c60b84151901003e1bc80770aa2003c04280770dc20d2c05d400f80ee18b4057808500360b6406785f307021b841a581a104420fac1be862f0a9a003c0908a930309033e2a48076815f021400d82d9070201dc1a5862f0a9a18b4007810f248a07f41038c0f1b520be2042c085061201dc1a585510a9202141f580af07020b641948251001e18b408a8da30202045c0b286e10c5e15341be8f0b050e1a8c067804f02622b0a067c54d0a920b6408a849d093e117426580cf1566044c2ba813f03be1b2c4524113922a1934931850702ce05ea067c5510a9a15240e281130aea033a089c20f0aa215342a481c5122a1934931850702be32f45338d8d0226250c4e4415f8d2e21bc438882323ca21641da86a90d5617f2098c117038a04d464987831dfa15d4387864708ba04c455981df0d96110c26588a5027f319c4178c5a8263110c26580a9019f033c65e8a671b1a2294089ca4519ea50fa067c0cf0d3a16946f782a9108237ec5a440cf95de1b2c8f2886f22e6297a057c08506120e0403b834b0aa2152404283eb0c5e0df42e58077069615442a4808507d61b840938da30c5a04041be854d02ca18bc72e80cf047a0eec0af8442810b01dc1a5862f0a9a18b4007837d0702021416c9245027e044c0fe82071b520bf417c408580ee0d2c1be854d0aa2071431681650dc218bc042877b0b3a14f42c59427017e468c0988442810b0214103807707021b84317854d001e330c30b87cd1b5219b46a38e5e810b01dc1a583810c5e0df418582dd0b9601dc1a583810aa21b84317862d0a9a0df4007830b05ba049c36186c5038a330c11e80af284e0214098c4010261077e6378c5d09ba37ba0bdc66918b9059e3658d27276a3182098c9c514aa270a03bc37900ed031e28c88a080ef003c03b801b07020b640b380c7026218ac09081fd040e303c34082f88243006c37782d90666003c9228965043e088409082171586368c114413180ee006c37780c702ce0ccc007863f049e1bac2c740c780ee031c0bd81310252003c00d86ef03e20e0416c833308b610a4016842082f7031c0988129001e01dc00d81f102ce0df416c8333272a0f940bd93c7135a268c4ab895f133626244c986d9071637f2063c07700361bbc16c8333272a4914063834503fa11ac49086d282cf0df403b801b07020b64199939503c601b43e986ef07aa07e4238816703d6082444e8897109a45ec70a8bfc82cf086c0fc807700361bbc0f18333001e259410f8221042e368c0ef8ac302ce08a602b8cac83bf01dc10d801b066607e43778965043e088410b93950702078c16c83d50fa601b4238837d001e077c4128228842f085c00d42299b4608a402b83048453368c08b86ef19261dfc9168401070a14b46d5421b80ee4e540f187d300360b641998381001e49140fe8209040e303c17c8933133626ac45989a683f3382c00741f184121d6a0f1c0770036003c19986ef0c7e093c31841858dde0cac1dc819f0892498a087c01b0dde0b641999245018e07f41038ccf0d82174437b817921763c2203bc381001e01dc087818505b20ca40f189b70aee07c40fc83d30c5601da0fcc00f05b20ca44db857703e21ba49ef8131061210a43ad85d7005a10120f8c66f275e13bc60c41e3821e061416c8329001e01dc922862b03fa081c4db81e3181e0be401785650d01078e33793af09de09120c2c10f00ee0df40f181f9030a4e5431581f083f30df4373866f051e08ac38883e705760c2411e41f18fb21f8c06281f102c9078e1be939500ee18ac0c28b0102ca078c06281f1881e122a0f1c37d00ee1b9c14c810f06c63d5418585bb070d061603b86e7001e0af42888185025204c417f8429114207c429a877e830b))))) (q (q (q (ReplayFast.packedGroup 6 0x69c30282de834f06c400c90d901ae030486e84a90492436c18290d323260fbc2f786010c123f0c03081911c22069c86480ef01e63adc829870d00f2168c3998f3700ae077c868828d03c5077e05e80bf0172195c33a88f0834f018486d90dd0032436406b80bd017e02e41518695034e3adc02980ed0cae19d482988f107be434481f88a303bd069e00c90d921ba1a5414090db0322018425480d700f24f940ef883b21a2199c31989c1034e4312182c01921b20a9622b8e10849314f40d8c0191b8505e61f883c108f210cc86286330bd60924849401981e23adc7088475207211d418290dd1c2203d482980f11d6e03dc86484cb01ae030405f873f0e824a2c3f7874d00320c742518f370362436c0bc804d21a61a7c30280cd25aa1a2c1f090d70c66121c256846482f3384402f803b124a0e0429a8057082a43141b281790bd612040ec825b011d06c6708803b0b6214f449280570d3e13ec2408045011e424c12d825f0bd6076486240cb809a435200cc0f520a60c7424f80cb21ae006424c40cb81ea414c18290dd063a2c7c24f401981ea414c18e80d71c2211d43a2878d0e7e017c00c81b101ee432423a8e1101e23adc15280ca89471d143c687410e9a1cfc02f8d6d0aaa3ce40d981b1244e424c12d82a5218a2504452801921ad127e86a87450f1a1cfc91e8475060a4374708805f01ea414c0788eb701ee432406b849f09560e0486b85b11f864c5c81180ad0e1e4c4c868449f8e7e1fdc9458415218a11045df8f6f07c2434c86b848f0781126629e90da88eb03d438643a19c220e4e3868c4286e301e4708805f25761d348648365a656424a182c0f520a60c1418ec1831f850c1618290d5096603dc86482811c2203c475b803b00f203d406b870d25950c1607b90c9050238440788eb7007601e407a905301ae14f486d870d096a061c96542df9c2243646e184572326434a16dc6df122a409438942b9841e165c1b242a192622aea136c6d1139105ce0b98474844b10044b142198d9e4ec435a8d5a83f3123c27d8553085d078e070879a838f4e544c541bb8c4201b20dcc6dd0db230320bcc5eb085d05a62b48f9482cf14d409c41438d960c12097cb7b13c606b45d341218a5e10d208cc089038e1c2207cc0211fbd00de3308464803f0dfc01b8c1f003d00de2e3906306720ddc315831d03720a843108d22803f418c3168007006e322411683390c56188400f824a806f04842ab402b806e19d4719401f873e0e8c2e38377006a0dfc691400783760f3401581bb073e0e8c19c83770a8e050c00f85c70c420dfc003811926d60ae200fc37f00561bbc0dd83a1073e007c06a80f90b9a089416d40f98286361200fc143001e153c19c802b0a8e04dc377854d03760e841cf83a306ee06fc00f85b9025e161c054817905f2059c07c827482cf04dc2178218803f0304377854d001e13d40fc826d003e20e42fc81e2803f007c01181751dde0b7c1b8839282870dfc315800f0a9e0ce40158547026e0ddc0dd83a10c4a059c0bc82f90dde15341cf85a1077e0b7427c81bf025e02a4007813702d203e49ca842f072e509c0a14169826e1eac13a816904334e541cb898b1ebd00ae2a7802a82870c3489d902d20d63f94074814283770ce41bf854f005606ec841833906ee223477e8811043100ae007802d06720dfc831801d041a00ac2a68547218e04cc79393951fc111f6856911d04c63b421a1c99d068618b424c8cb68687153465785511442313c0d6862d196e196c3168cb7080a332c1a18bdf071a313c1be8b8d16661014665834317be0e3423e4343870a127c610854919360d0c510800f0c1a2e321a1c2e1068648b224fc62d196e1014665838b189e12661be8b8d0aa228842a48c9b023608ac1bf8b388917071478943178db60c5c72991f088fb0dfc627447b82361e5423bc7bd104611da17dc39105f511de17986b7130111c612088db20190b4e1a082d288d71bc494f86d51981116e31a8b20889b09f479844499c7a39042ae8dda83b30764007820c884b07cc212421b89e6086c353442b83e6417a214c6cf0ea110960078b6c884312248cd80b4882b0374410436f8946120c8b742eb86de0baa202c62d02c90fee00f8de287eb393c5f843eb817e40aa1f3c29323bd0f9678d8df702a23eba1ebcec91b2a114c76343d39d92365422a8ecc8773017c0328e3a876b12d42599144876707b443c439d831e3dd20bdc17b21490e1e25e868e8703435425890da86eb075439e865513d90b2e36582ca86c7359c4d343358bca396a185c6e90bca0c2a17cc2e51cbd0ae62e38335014d04661bb90830b8e307c08c821919860be464482b904790d6e6a68e9b1a920d662e093b08697169496c87a2869308347cc8990866b36cc691433389de127a194c423085619d2185c42d0a5e109459a43098caa34f2182c6cd0d9e2e6217ec5cf09f5071e00281c704c63d1217cc3a1049506ee16281bb17060f7c04885b70d4d033e060846d019e2f3217ac00704324dac11e41cb8332072a171c1ed0a290b7e3478bcd08ee00d42e98d2285bb0354048877d17990b6e33f844c81f3024c07c4119818211b4276831481530b8c10f91af27220462028c05101510b6658a8d2d1b063322165cd57236a1f4454081f316c10b0626e8772845707cc11542bb80aa) (ReplayFast.packedGroup 6 0x4a2c62180c782a23f0a01bc0290022436c15f9023031a000c01b81db017a02fc060863b1d6e01e4708803b01e6432400c90d90022436c25381a7187e371c3a0827f050209ec3a690d121ba43144e0836d04a2190412d897d21ad00de05e80bf018218ec75b80791c2200ec07990c90032436400890db094e069c06b9093187e371c1318741050209ec3a690dd218a25f4047803721ad00a62ac801921b2004486d81a701ae018475b8079018e414c0798e112192017c01d80291f8604840b590230162032c04590d1166e1d2a090c1e30f01032e18980028053004401490da818f006486c801121b6129c06b81a30b46061c2bf883d0f1e1c340d940618032436400890db01da414c2d180d71f861c34286878b2516018205cc3f121ad02c600186c30d7e1b1405f825b04be02c205bc53d21a9004600890d300324364708853d06224352008c01921b2004425484a501964372058c3732189018670881a725a50046001801921b2004429e90d51f8601847088009237a4c5c189902280c305340018e1102a23cdc0868057068d004686880b9018202fc00890530ca6432413f80611d6e384401d8079034e035c1ce8fc28023384400c801121b1018600c90d901da384482980118a7a004486a400d89ca466466a400380c23adc00c90d9001a435400181a7018202f405f80b91c2202dc82985b30ca6031c058817921a604842f590d702ca167c2ac872e82f3006486c84a50aea069c06b83e3187e00ec3a087490fe6207c20d8e1d09c902c6864909301624adc022412187e216cc02c85eb12ee1c8c0b28121086602b474b81f0818f01847088eb7034e078c240800300c23adc00c90d9090a435c24490d307e205a48118fa30ace02e406080bf001a435405b90530ca6432425280650a7e1b1c7e1863d0312141486e40b79c22006400890d880c3006486c800d21aa38440768025a0a600462c18fc2801b14f4001c0c1000600342a090d4801b02f405f80c10032436486d85a320a618ec75b8e11007603cc86481a7001a435c00884d900c243741408f9b21b2122486990c904b6098c12f9093218a016405b4011801a435c05e80bf0182006486c85a320a618ec75b80791c22017c07990c9094e069c008825b04c6097c84990c51282426c86e863305021a540e884110af6479c40e4011817a02fc060801921b2168c829863b1d6e38440d382450729003600c90d90b46414c07990c9017a02fc060863b1d6e384425381a707d200344be860f0e9d003600c90d9090a069c05f825b04c6097c84990c5213618cc23281e31015000e86d800321aa004475b802520a600340ef90d6801b384401d800d0032436425381a70b5a018607990c91c22006486c84a7034e00dc862806503c600a420a4025804a384201bc48109120f041f890d2804b061c00c90d9094e069c06b80c1004a206c41b84e50902121424490d721a63ca49f740258346069c9458392801b019400c90d9094e069c06b90dd00c243240799053001a435c1f4848509ca0cbc40d8819018e202401b400da1ba018486480f320a601940d3801921b200340bc84171036205c06388330cca00920bcc061219203cc82981870032436425381a701ae030432c865d0842434c063881b106e13942c0848101d715649f740c7834e497c222400da0a601e400c90d9034e003439f83a080c301e4032801921b2129c0d380d7050203ac40b8847005306447e140118006435486d801121ae384400c90d921b6069c030802921a5018625380411c6100a686b83e901da414c0c380ef2192019400c90d9094e069c06b8061218a00a4410406180a6435c00c90d900c202c413780b78bd60762058ce11016e424a030c3e90032436425381a7286500460769053030e03bc86480650032436425381a701ae004439f874925161fdc40f88210162139407590c507c212041e090dc802303b4829818701de4324032801921b2129c0d380d700c2139427580eb09021a4c86e80c7218a09ec410801124be02c2063c3c103ae180c99c401181de432403280d7018200441f192bb21a649a402981788163069c00c90d9094e1102030c0ed20a6019400c90d9094e069c40d881724be0184109800c80c303bc864828104f64374862864100c209c418140619c2200640d890d88007006486c90db094e000c03090d707ee02c475b80ef1c224324140827b018e4374862881b07824a2c0d8c493036102c686d80031c22018486b801921b2129c12490c901e602c2124c1a7018e206c0f1d28b187d02c603090d70162006486c84a7034e035c0f1873f0e9220cc40f907883c7069c1c940618032436425381a700c2206c94581e3219203bc07983a11d6d078e1408e1121ba006486c804d036302948694061834e006486c80d709ca12142418eb721a603bc864828103c5000e00c90d921b6129c0d380611d6e03bc0768e112192000c07580c721ba435c026836f21a5000e7089053003243640d380d70e1a000a063c1a70032436406b84e50902031a001c05f1036205c945800d000601c2063d197034e006486c80d709d603ac34990dd0c0a261c0638cb280c3006486c90db094e069c06b80791f8601840c881b083c7013486e41df9c2200ec00c90d9094e069c81d41b1908e3cf440b855909ca1204242919721ad069e0d880190182)) (q (ReplayFast.packedGroup 6 0xa686c80df004a3cdc02180191c2200a486b934f26b100a600490d90052434a01bc74f249200560128f370032023a005c49300a60fc400c92f92556002c2a5862b209a0112004c0251e6e006400480370a7a436c7e1819106a246f43a28c431c21002600490d9096e123c058876120a5002670880df0172435425280251e6e010c1f8801900e21cfc3a487f7103e110400a8fc3003200248de84a5010e009479b80030b064c5c821831b20a6408c86890db03a605a431b82930902437498a90c88173132c6e140378a7a436c01b84bf25aa000c06191970ab202e486c814b09fa187404e40b9804a3cdc00c8003094e3f0c05d84df09aa02e47cb8eb6818712fc240848f0926436475b80df094e3f0c05cc079004a3cdc00c800301fa0644914835104f21dbc3ab874d0f12414a01bce110a7a009479b803d0032408c05c8481091e124c86c8eb701be3f0c01b808c81734b5400191971dde048c0b6842f21b2187c9ca861d05b10296052874f2492009479b83c71f8502c670880e101621d143c684b7000613f400c85a10b6206cc0c390da816300944618f36814b009479b848109221e2475b408f9ee23f0a041c00f02650096012854f0a8e0042030d0dd05024322020cc4301b23b6201bcedb262d0096020802521a600dc04182a5124a018486c86231d6a15446d14083803226e42a88040808f000c24084871a3a0fac3e590d68083009486980370032469c8298e111f8603840208083008e01c439f923d1abe0c3455e4047808e00dc8d390530aae3f0c0c18e1101c20094869801900060a9449290d9097214f434f86a502da150486d90dd2192043425a82811e56408c047812b0191023e70880e102b2430c1b88eb6810718ac023c02521a600dc7088041234e414c0708fc3022e006403080710e7e1d0491e87f31abe21f400a8109008e176419b841d090214a427d882921b2223c8bc82d8808f003c0234061804a434c00182a5124a464486c4047861a05944338ccd171e3d0416787c511ed009603090d5006e3844012842f0106056c8298fc30b06011c86c4083806e009421780190aae18a427d80458f2e4362012c08300c2435401b8e11004a43640528fc3008a469c82940459c22006424a8eb7091e435c02284ab07d2036427184811ada023c223903903061cfc21f923d0fde21f40a48465020e042436e85c10cc23fd2052c0570aa204d2047ce1101b200ec00c8974804b018486a80250106015c01b815b0269020e7e1810b2046006498b876f0e9a00dc8e4848107f6018486a8073234e414c70880e10b06436424a83991d6d01ce37085e51ca1018602b803725be0fbc218848100c2408c039803101f604347e180830b8a1e12041c18907de006496a844f1d561d0c6ff90d701a6128486d93170aba1dbc919880902de119c1aa8259124501ce00790c080c300dc02b92df0106042c379805725be003c3954037806e4364039848100c101ce2a5803721b214d486982a50a46006450d8e1100823ccc39f8741247a1fcc54c8419083e435400a85d902ca14f451290db0af605147e140618a6a434c0018489052e3ada01bc019000600dc29a806102da13ec27e8e6721b6441c492854b0aee2862030c037000612dc27e40378902148c00c80030a6a384486980410a9600dc03090d5124a2a643fa8749188601c475b80e31f5a4322030c5310a6a12e45f881c31b3e071421d819506fa0ddc1bf812305c64a748e08eb511263f6c63f4037a1a6384400c800320a6038401b89250972140c34f86a521ba4324140853d0a82039c86d84b500c2408c7958fc280c30bfc189836907be0e0a022c3e9095650cc621403781c2010400c80710e7e1d0491e87f30832005443e8fc28033384434490530006053400c90d90b6e070c0e28d9f006e3adc68e848106fe0f6c1bb90c900c20e54022825f21264dac86240618d12414c001814d003243642db81c3032e43440e28e1107b6432413f843b21b605fc01b8eb701b2017c03c874b108e12d403390dc808f18ac27d4019803200de3449053006e3cdc073929c806f031c7084019829a00dc8698fc300c2030c0688e1102a23cdc02b853500320fbc6de91c1089e14ec2e282911ca2059a00cc03721a638447e181511e6e14d4344905300c206548118105032e43440cc90db008e030c00c817f01a23adc06f8079099643546e1807321ae0fc46de85e521f24e14319818b218a190486e903f101e0a3437f8cc124f632a464f85f50be20c3c2ad86b880e7121446840618d12414c0a680030382053401b90d31f8638440a88f370a6a4282023c03721a608f42f580591c22011c75b80610902121405c843280c300ec03987410e9a037c0464047899638446e1823d0b3214d40638f36806f3adc014ce11014a1d043a68046803312a425390dd074e436a008c00f026d000e00180611d6d000e00890db0006414c00c90d90b46129c0d380d70052139440c874d011a00ec70840298032436424490d30052006486c80c1090212149f790d68007004486d8003018202f405f863b01e63adc86480371e6e032c3c0808f04b6097c05890c5204606340f2825101fe423a047c0cb0e9e02f405f80c10c763adc708803b0052006486c80d70e4a25f404790d321ae12049f740cb806e3cdc05e80bf018218ec75b8e11034e) (q (ReplayFast.packedGroup 6 0xf5a06cc11b0f7d035655f8b3b04562e3a064c0d513fe03242a4805d1a4e27f206ac62d0191032e007835281934e5450040a181421da202ec05d01960d0a02ec0c90c5a01741bf89cf06ee27ec1be802505a22afc37a85c2814b18b455f405d940a01742028a25001e009436786271c46287a02eca0501ce273c154800f004a101406a89fb13de0b8451286e3014a0d040f9805c81ab28944e78a050fce07cc052405d80ba170a065c62f01934e5451140c7919610342078ac88147479445487e5113a1f241c6898f078a0ab405140c386fa009205ec945085502ee48d88f681734ebc16440b782220baa05ac197039502c606880b081674e545dc40b181a63282052cabf0c5a2b1c3678621113211aa051c2cf0e060f744b091cb096a061c9c740a18b7a195445488ab115a212c42c8737081214942288696813b2e1c9ca8ba90a922b54693862d174902666dd8e02812f1b3c4404093a0ce15ba048c24311fa374203fc5b707e901d603a9395187101d6316800f041e01d461c800f186a2dc44b7837f164d01d63138c37183a30d42a488ff15a9005e03a800f002e1b9415c40758b122a72032c50b14e1005e9e2806500ea06fc00b40759e2a01941bb858900ea02f44d282bd153601fc203407580ca0dfc03a406581a216241bb880d076d00de0328b20804b02444f08037004902469ca862d13cd023e289856d24de2654445402581221524012402990aa1a5a012c9d7012627849ca89e713d2276c04789d9082600944f284d70ee600a2049c62d012306944f4408f811e276c04889e113ae024c2a689de812700944f289e91bce37ac32686510aea15e45408a5713b90246316808f93b627a446b89e6806f4e544f389d7006e1b7c2a689df1a5e15244ed407f834215f203ac3a51dbd01c6540865f1779019e2e485ec80c33d1c7a880a11e4d013605f80bd01260cca025c62b0096013423983610166099c323817302e219cc04884ef184501369ca8625009a0dec030849b092e014c033809701de3bd2033c04d129101962128c0280c3013434f906109e6132c31783791112189464a889722f622944b9404d8c4a0de447d856908ba4e542ba862f16120574587898d162d012e025847308de013480483670c4a018436393910bad018602584730a7e01361bc88fa80970dac93540458a960b8a020c04f111500de31789e4804b18bc01240298c4e278a012d39513cd008e01a80230419006679f8e42802b0b4437a400d8b82197c005c24105aa0bea004c6d50371000e708800b001a414c00490d700fe009479b8019000600dc869804121b612b400a845721b212e42db8fc30a0603f40c880290d4a48a407190c8802b010486d80251e6e384401e801900ea0052020c53d001500de0128f371c2200f40058019006e4364072853d21b64a4c00a40378016000c25c803702da011427f403789023f0c0058a031d6e002486b804d21ba12bc708800d20a600dc86d85b5009500de70880d9004a3cdc01e801903220c82005cfc321aa002486b80251e6e0064708803d001600dc7b7400b8082009479b8e11007a002c7e180fd0012435c86a83e909560194006905300fe00646e185b700ce437402590db03220c6c6b2876f0eee0734404880108ca111c31989230cc248a407180d921923adc1358d988097009479b80fd001a414c00490d700fe0064001806117e612540148eb701b248a4795818f204643441e7871c8083009479b8e111f86002486b90d50956006402090d28017009479b8fc30012435c86a84ab0032002c8698e11008324940258bbf006f1ff440091bd0e92028c1a8400b9f8600dc86c848121aa002c75b80411c2101862da8e66808303640128f3701fa002486b84ab001a414c03f8019000616dc27d8e6721b6064401492288017002c01bc4810012435c0069053090a120c75b90d300a60262014c6a50d3e0182006c0251e6e3f0c1e391bd0e8a230c708400b94064362004c0091d6e002c8298029014a02c2004c00b20a6002486d81870082124486c800d0013002405b400d8016414c0748019006e436a004c00b20a6010424890d90902009479b800921a600646b6808f204601ec07f8181013a00340388087000609e406a819f21a20a34142827f21ba4324320826b036e094a04ec451094a0f8c03280e90096211c93087210ec61fc492f811f083602d40f7904a811f003403880410922436400490d308a21294005905301d2021c00c8003033a035413c8fc30306143a006c0410922436400490d308a21294005905301d2120486d85a3001901c6020849121b2002c82980e90032130403840418082436400590530012434c0128f37011e14f486a8fc3094a11445df91bf078d023e005905300824364074801900e3436c0c380378b4606cc01b87868083002c05890528017002c75b8041096e12443b0404180824362023c55908fd010600490d3003200dc39f8f331c2100de00490d30fee48f466a90d50a7a005486d400b9c2203640128f370012434c0258019005216dc0058925008e0102005c029004a3cdc00490d3009627ac29e848121b600dc04640098016002475b40459c220114849801900061a4c35284f30d3e432486e80e305023fe43a387b924820acc75b825b272d01162f5809d0902125475b80d9004a3cdc01e80192035) (ReplayFast.packedGroup 6 0x37ec437824d0c5e35841a1405d82560934099837d00ba2e4436c8123157e16f41a78dfb10ae21bc73081eb0c5e0d0c32a869907860a8c82c405d849a1544099824d06fa017406f80a506860504493812b167a1b3c32a86d9113a47f46fd93b50e022164437819307861a6414480c68283093410380a482672cac0918abf001e081c5ba412b880a0932014c5bd0caa1b6409587910bf6129c014412b894a12c48e741258c4e0932091c62d049900b63678e23005900c643f8863063e00c208cc12302ca2b549ca8cfd023218bc67d4123a72a153467e4119801e050c373889a82274e545874101801e083a07cc1f5150903b661e81f316e5017e474805f04ba3b02002c32705760012071c71509921c4a06fc34f000d037636c86550b7a213c42d92eb089a17f206acd5b0d6e19a2051cad5013a01d408d8140805b00b405140c7805a3e02062c02d02ad030e01684e8815b00b43af4099805a482a047cce916860904614408da84e05844e54089a05e40b42298dda810f369c5c9407d8aa2030a03dc1f3121d01e60cd819d0e3d01a637e862f002b00542a4807919e1005600a854900f2153456a80690aa228c2034cde500d101e66938068802b152403d8ae900d2003c00a8c5916ee2cb420781f3127e214442988290f86003c5bb8c5905e21adc2934015801e01e45cb8b450c4e0ddc6778015185501e60348aed0dbe003c697855100fa01e403480871c5501f60348aed0dbe34bc03e408780d22bb436f8d2f03e615345a8407b80f60dfc635407b8a9201ec1bf806918b2103c3138c69081221444148551285e282203ec54d147501ee0348aed0dbe003c5cb8d2f00f3153404e406995da101416b4061823611da02fc8e907da098484f404d91861cfc91e83c71fd501260d68ad480870b44367889d23b6232426c80a70802205406293b480631884584402da72a00b447c80e711ce247c3178917008600c448240438a92247a01ac11b15a900c63668264805b0ddc00788f511de01ec03e90a280471a5c70985a4800f0ddc1628023005a001c01a837f006100d682a939b0d4e044c1ef85b9240618da018c2c500461894016862b029a1a7c27884f3006208f410b87610b620f7c1c487dd011e004a018c0070f4e19142ea866b0ec20f7a016d395029a008c3178031003e0dfc3128223058a010c01a802d003a021c106804880870e7c6e44035858a00c40118625029a18bc1bf822300861bbc00f83d10aae1444054803505ba0304026821d09de09d417c8783284e3de4056404d86fe144460883490c661a4c05f80d704a201840448a6880932f3434f8ac7013229a454281f3160100d6317801f07a20dfc2ab862504460b1408b80f9026a0aec2888535006a304406a8049017e09441eb8db507da29a2024c23d0886088468e82dc806b1a4c24084c5006a2b1c91f84431b6a05ec34f80df0502252a021c0b51f1100d609a804d17821e0c0994031829a0b14315862506fe00c405f803501f20aec822403580620534011862f0c562af42ab82c50c4a0dfc11185110d2614dca1380bf079e03d4076810107a600d411e8099044e3ff40a48481116d00d607a88cf01da0f4c02180790202035c05f83b9045a3e649b58217050a3a5c240883f039e0a1c0464031829a008c317862b0aae0b14312837f044614441dc9055077e1a4c23480310a6e0124a1391c31b3e10ec55c875721f220fc114875d0292151477f827f0d7600d4010805f26d6093c5e8918d1252073c034928480bf08f43d3864517a2046434f8f81039d00d635e9044806318ac162814501f20f7c15d86768057480c1ef402380460534317812b006200d47078511024a14dc3158625024a303c6cf80e704aa144437791c3058a464c05a863b00be087428a802a80bf085c09140358a8e00c60a6862f0c4a04ac09280230c560b140188f511b5e038c02f814d0aae0c341df85b70b660dfc7b28f67181e3dec7808eeb00f6129c0c8921312d249247b4882123023d1a018c6250c5618bc162814d131627b41508adb11961b54378888710964f4c063821b0aad008e317862b157a053409581250c4a0b1401185b70a8e071c3cf88cf085e464c26392a2804705340958d9f238618bc09286250c560b141df86930aae14441bf83cf0a6e095411a91930772008c11e8227006200d40e68ffd03c23dec3ae8119090214fc1148463107e052413f82b10f6a1ecc934874d01ba38841238dda81bb038c1ca93831d95008e0a691c30a2214dc8c98d9f04aa08b4011834918a6000c01881cd03b63a5c7bd8da10452118c5e886910eba36c406e81499ea23f640a88e2681bb0ee40a480dd01c636520a4c2b50f6e1ecc94788470c2a1482092c125028b189431582c506fe03e415d823d044e034c14f8d9f25da4a8c3b041258c4a18ac162837f21424a7407c81ed09ce0aec11e8221026a1bbc72d854702ce470c18c8be1016a18e4199844302ca049209ac01d0e7504ae312862b058a05341bf83df284e03e485084e7057608f4335832506463542091d395161e29a483d8aa482434e54568411f8b7e0f92049c00f012502b6056849a822308444e5410d80660cd43914109865217a43b3410792923afa082c0bf258103fe0c288e281fb26cc546811b14d903ce20782c081df10f410040e9852a0f9a06fcdb5110a)))) (q (q (ReplayFast.packedGroup 6 0x3f44b8424f834a0f240b7405182360142126c655039509266ec81d0848f14241014245836e4ad2121c62103610886110914880bb0174582424182c2062c1c8818c81f31534007821b06ee03e211ac1691ab507f689f820d228d06760ce81fc845336bc1068f608437153400785470435089e05980c50335088e07f814e844345342ae9032801b03244e289af139a26cc00689c6839b07340b9421d833637cc0cf421b8a9e071a013c459004d085e22880268427133c013421189a2009a106c453004d082e22a80268413115c013420789ba009a102c5590b3d00562b8801483f715cc00a41ab88e600520d3c5190029001e00780068233046467f419d8bb207ea0bbc5750af204fa0b8c72906b2077c0ec41238d9e1faa04ac2f703b102460cd8207033d012e007804b0c5e1faa025c62b01ce024404a8123009618bc0ec81710b7a037c0cf807b034105b607f816c82e3189431781ca824718bc091415f94c62bec53f8df51609048e3158625004e072c0ec81710246057c3878091012a0eac1d680e71006048427786a710920b1c27b41718122039c312800f275e069a0afd321001e024404a866f11f5048e85f828f0dce048c07380910e261a7c3268015001e18940af82cd02e2152431581cb022607644448dd70596227484080370802476c22e84611202125c4ad819a82e318bc315811301ce003c31281d905964204200845d092e06ca0afc091012a1c4c13484d282470a3c3158091012a06740bb82e90c4a1472048c0e702e2057c350812306ee18ac374800f0c5e0ce4048800706760742091c0e70dd2003c1c183a905c2048c119833082471ba41d4812282bf039c00793eb0556057a0b8c0e7001e08241e8838282cb1be48364091801e044c0ec817102ca02440d541a78396044c0ec8171035624740d34149801e0522100c719089d05267d984348203078409340b98e324fda04ac62f012a052408980b9020105260a481ff801e1faa0a4c6e703ee18ac0ec8149012307cc95087c10f76218c94182d1012107de073819082d30b441678168829305240b441f5833607cc0cf41f189aa009a0f7c62b03c737cc0ec41df8c42072a018d395006107669ca8b0083af4e5438340eda72a03b207cd39501f1023e9ca808e83a74e54321408da72a02320e8d395139500de9ca803682234e540884071a72a01c20e6d39508b5072e9ca8b0883874e541b141c1a72a0d6a0dfd395176d06e69ca8e2480374e5400d41b7a72a0b620d9d395072d06c69ca87d283574e5449c41a7a72a251a0d2d39518e5068e9ca8cd683434e545f3419fa72a2d0a0cdd395172906669ca8c56832f4e546754195a72a2bda0c9d395162506469ca8a68831f4e545bf418da72a2dca0c5d39516d906269ca8b9c830b4e545eb417fa72a2d320bdd39516c905e69ca8b5a82e74e545b34171a72a24ca0b7d3951a5905b69ca8bfa82d74e545944169a72a2f2a0b2d39512ad05869ca8bbc82bb4e54590415ba72a2ad20acd3951549055e9ca8b1c829f4e5454a414ba72a343a0a4d395059e356458041458846019a052c597002900a601480a4815302a457082e104e9050617086c6827f184c00a4133a0e60052095c8b924c5049622e81158ad60052081cd27004d03f6205802680632a0458e8b73006202ca05cc6e71be202e408a829c81e7057400a40bda27a44e42ae902c8113232c07e89ed12262942028c1f30179005e00b801480030b8c21390890902009c2e38239041608140ff86211b0208b464480ab0e5a3c2c6da80031ca2042c2368443077209f404480510a8e0bf41eb8bf1017e035c29f86e7118a0abc3478d2312960d541da80011df5033e06980ce81bb110c01340c39e624a3c06140c7881a009a062c4d7004d0286724802680d3103c0134015835618bc57480dd155a003c53c8015153e01a41c580c515d6189c3168ae715ca028401340c5a41e01a606388ed15d500560348a8f002a4d94575401580d22a3c0078a7901ba2ab4574802d002a0312034c0dd272a01a457680f315d62ab4081837b14ba0b4c5738655156e0312091c2e10655040e1c2800f14f21b3c06e8aad01e60dec9b08a5c81e7003c5d0837b16a603cc6f98d1481e74e546b74069a72a01a457540dd81e64e5406e40f38aa226fc2a4810301e6009c316837702462b92030c0611081048e69388071855040e0078a7881e7046c56940dd86fe0ddc06e8d1b186603cc3158d1681e72d5400781f7174503765aa800f1746266406e889701e6217468b801f1a321884584831f06ee30ca079c89d23b607cc82592a116120e6c61940dd81ba06aa06fc803004d03762a6855115c6152400780dd14f2009c5478ad3018a0b3c2078dd481bb031c2a480271462189c731862d147e29040798a3c818f2bb4034c069018b18b457240ad95aa1d4c04e40298052197c3278d40814b34c45ea8d3280bb04fc5864029861234e2013c96b049a00a40138125192e18341ae4029849a003c01386271715009e0738123157e04ac0528027040e2cf2013cabf018e249c052805d0d9609348f2887f10de22a4013862f068600a432a86990ed20a9c15680dd071e486405640278d961bec3e191e511521f1c36c85bd004e1c0c47b838d1d4e47a44c781030cca198c0a780c4818f2afc10380a580ba003c0958b911632) (ReplayFast.packedGroup 6 0x218c21b87ea8037003c04e804f0226012c0358d570002006a035c6cf03b218840e5864f036e4ed2027c0e7009e03e40ca404f809e003c025818f02ae0aa411381232569013e02781a502f20aa4367804b0489013e027806d0331013e03580710552418c367806706aa24ec80781eb009e01dc0d04071833e01b671784370e6e031434b406b801e076411d81cb01be0242033c0e7000e056202acf4903b1013e15480a0808b046c0e8404188c222d201bc20b1b9a3d82011c2210892082c010d145205e15748a04019802a38e41059136802b085c1048e3a801708a47af400981ce001e00381ff032207bc0c9400783fe0bb400080070012080c2b181c701a900261bb8191000e0b840ff86cf05da002400581ff085206440ff800103d607cc0ec80a708021efc101400b86ee064400382e10d2607fc17686cf022622748ed800911b2076412186cf085247944378d630431002600081c702b60cfc7579360800f07fc1bb80070d62053c016815a800f06440ff8377000e056c0ca82a90dce1b3c04b887f1b26211439b8385040e008a003cedf070a1b3c003815d26c20612003cedf070a1b3c00393610321001e0008aab0a9e0922000c0e70a8e152c0008239001100060008009001e002c2a481d1000e06d40e2808c8017003c00480010a220d240ee81db000215244d486308013039c2a4800b0012003c00a80f9003205ec10381788033000400785490016002400a80f903c6027410380b2802b152c07380150a92000400c81d90012002c2a380cb0042071408882070372411a00cc00b041200542a4854b0196151c0e281111bd900262a585490096003c000801906fe002c26581d9002a0ddc497864d0c4a072c0048a8b009e1b2c8fe86b08033003c2a4800b002a032c2a381c50222411c07385490002076400a8625039616f42888037003207d40228041044a14da020c4031e16019a00cc0c703e2027407f81788017003c2a5800b0082006400a8549019600040ec854701ce0fd4088806b208d002e2a480410016006400081d9002a13cc2a581c5019604440369046808301041a281170a9200040ec837f06ee07dc11587ea80831004000854906fe076403591b4801700642a384fb0a92000407381d90016031c10e40318cfa072a00cc54b001e15240008015008200c400c807103b20ddc1e590b30c22090200cc019001e0b8c2a480150062010400081d90096039c0418e9906ee01c41198631019a29bc4308054810701041e5803080ab044c84e81bf02d22432027c03703b207340f980ed07220582018c055001e42ac02780e70a9200040ec803103ed01c62a4800103b201b6073806b8062064202ac549039e0742027c3770083152400a8547009d00c60f987ea8033003c00c4021813a05b40bc40198a92000407381d9002a04840c880c704461faa005c62504a900062a480010a8e462431581b709f600542a581d10016032c0e7400b80160f64000854b0a92151c8c4862b09f606dc08f81d080171524000854b03a2151c8c4862b036e13ec0e740018c56152c00583010042109c2a485110bce368401881290472000487188d5039601b40d8822d003100c62a5800b00aa020a00cc1fd0031008600585eb0016152c1808549022e00542a384fb036e013c1be81ed00422c946ff823904b900861bb8020801718ac2a480310eb6109c03588692476051405381cb0b761aec785811317c215d40058ee923a6010422e8260801700542a484270a8e3c2c03381130396045c8d184bb01e212741bf804712a203cc1bb81b10322002c23881d680cf032c0e2811120d641b41068dec8063151c0188549002a13ec0db854b009f032c0e2811120e100c61bb8535014e152400a837d022e00861bf8123046a00c2005c1130316055c0b0818d00e2002a00ac0950c5a152c04a8021084e013c0e880150dde039c07c8339049e0ddc0198d8f036e43ec0e18335026100860108015001e1bbc288833900ce14dc09a822d0765019e04a8021009e074400a824f0c42019c19c800f0a2214dc09a870b07460f3c0dd81b10f49013e00a801f012900ce1ea81e504ad008604a80150066007c010403386ee0052010c0e7013e044c2a38095085a008400a825700660154027808f191a21a424e82fd0672072c22e82c301ea2e0402f83850746234c0b9408f8a8e039c04a804f0042095c216801509f606dc19c825d21f622e445d808e806700cc04a409f8c56025200ac095001e039c00a85470a96027c02780ab09963ba413140ab822218ac09186fb0fda03aa04fc095002a00ce2168344802b0254007854b002a151c8c481110c56048c09081951c0a064a00ac0950c42039c12f80ab013e152c08685470222071404a8c1f021600cc0078511025600540e9853d1d6a07a4131c62b036d07a6848908b0aba407a0e9c111038a1e0c2ba862b09f606dc091907f05de074a095c51103d204aa055c25f021a025408580e70156188422e8095183e044c01981cb1e161e0c2ba82618982263402380f30d61097e2a5808284bb44ec71f820d22850256007809484ab09540e5424f8672001a0fbc11702ae201c0b540eb860e093c0bc40958a22152407580950fd503ae2a481f680ef005c03b85c7014e02fc06080eb179a192414d830b1b6509660c480fd1269095652a81d884a7)) (q (ReplayFast.packedGroup 6 0x347c23d8baa80eb012c007814d00d201d404e80f301d216bc93f884080eb02fc08d847b12ba0b3c5fb4031802e01b4007800100ee02c4018809500ea023403480d88063000403b80db001e0004058807701fe023c08d813701aa00c207fc0b1001e019404140db8162003c01280a101b6020a010c00f000201dc0104087801e13ec0438046809f040c5fa4043809e010a07ec10300e903a604e82071765028e00780a280af1f6c11e401f80ae0fec09d400d801a007a032c00d00c9001e074800681f300347d4407980f2001a03fc00d00fd03de0fc800681eb003416d800681e7003409740ed801a162a075c00d0391038e006820e81bf003472540db801a142a06ac00d197d033e00683ba819b3c6400340cb9bbe001a063cda5000d0316006928081871b8c00340bf8dbe001a059c00d18e102c60068aaa815f003463b40ab801a31ba053c00d038902860068a0c813f00345084097801a282a04ac00d16f502460068b7c811f00345bc408d801a283a03ac00d18e901ce0068b2e80c3018488c405d8df2001a026c0690ee500a601480690ef1011e0038551001a001c023854d0389011e83880471eca013471f4047800e003c024913b00ba011c316862725aa000424b819c80d707b4227405d801e0374024c167080601cc0034047800e00042a6800d001e38fc0a681c5026e41c40aa8f648083001c37c81650f5e083483540338002001c3168ad51a4a01a4003862714aa34a2018c007001a1534245402b800e1b2c10385aa804300340ea8020801b001c1a7800c80370104533400d80ee001c1bb800d0c5a18bc000800f026e006c7b2802b040e01d2015c001003601b402480d515a9006e003862f000201b400b806b00921b3c00780ad13da1cf40ea820711290036003800d0b6e00242a88d6a801b001c006800100da1544731400d80da01ac27d801b10ee0dfc1ef87db019e001c313806b001e00042a880130019006e00384fb0036123c24a84cb00d60dfc01987db07be00ac30f85e50eea4844018402b87be000484c8bf9005500ce003800f09f6006c1bf830d091e125413984cb01a6128425d84b9097a033c0f3857d026611246dc8031079a08dc313862d0462000c19e8db1059a057c53b915101863d32018c00700d60124367802b0bd6017c5338a6b112a187c531402b8802003c00090991fa6017c53086b314b5006e0038627003612e496a80308037001c00d806b00661b8c17e80f7005500ce1bf84fb00e2006c13984cb00d6127417e84b7017e03dc6598b6f077a011c0d5803300ba08f4191821f07fe069c363405d86fe01ac0f5822d000601745328a6114ce1ec4535405d9b221f7c02e85f70e622c1a023c06b077a0dfc10285450d820ff417a8046803709cc28080f10062468c25c857d003604ca045c0070dbe02c46ef407da14e42941068e0280eb001c024800f00022a8c57f8add05a2154403481d512b901ae003807100020ddc0258049001e15440358aa315fe2b740ea82d100f901ae03a8207000e1b7c02486cf00d501d6003862d0c4e01242a6837700ea0b445788aef0dea0dfc52f408380d234aa03ec06912b901de2a8800680e318b4003406d8a9a001a035d3b50bc22292024c007001e153404e8049040e00042a8862d0c5e189c5d68b9b176601a42de87ff001e00040ea852c80cf36bc1058f6080ab05dc14c404f8af2069a024c00700fa0d3c0038551001e000409b9427000e15440078001026e15340e78e631ad50116103834a8087001c37085750af2151496a8114806b00d404e404195fe2a0c2708aa28063366c27d401b803602f2010c00f038a09b409b8f12803f2aac02489bc803711241068020802f189c00340098c5e001e000800f0fd60114003801700120dfc0b5400784b6001c0ac80178d9e0b4400b86fb0f860bcc10d8194802f0bb400b81c7100d005e00b86b1009e005c02183550d9e01140c8801b127607cc0ec8207003e019a00dc0430d9e053c1c8801a802f01141bf86e70d9e225c941804100d615d402286e7002e1b3c0218897250620b443f884f0b421a4c12385610abe11740c88055070a0d5c07187130c9a00c40ec806d02e2044a036c34d015e0f7c5b787db062900c632687291e9200c4089405585a21b3c3ea9393047e044c32584cd00aa072a035c6e70d9e010c388864d040e4ed2033c62100861a4c0e581b1112a0702021c1930c56010c022837f001e07640c48df302fd010e0c9862b0085013e1bf8045801e002410740438206076200dc6db003609348fe401b8db6225c8fe92830c9a19447f987390225005e000800f002e1dac00d80430336062412c825301fa141c05281251029010e033800f0ed6005c2d086fd0036012c0db8043022601141018897250621fc409825301fa38149e892c7102a123449a818701b615d408e845d08be1614283883503f61d340b1835f011501163b581a3008a21fc39b813d03bd010e0218120808b07640d986b28087005c00d80670086005c025800f0ed6006c0d988150ff218c200dc00f00ce012c05986cf112e4a0c00d86e7008303cc05281631e860e1438a401b8096065c00082530295005e033804b001e006c0cb80b302de005c000814b0a9e011407e8ac48037013c089801b002e01ac0ec8041024101ae090811303be005c230800f1df2) (q (ReplayFast.packedGroup 6 0x3c74201870f003e015c023823d00060adc108801a8007001c0018005018608f407782b71d86509c00a8012803f00240009099001e039c7cc400d800a007c99080090002001c061801d06461d6402983f3002e0ebc1168231075223ac84c806d0096003c03b80e70a720944363805f0bae0034323401f8012000400380c3000a0074191875900a6005c1d7822d04620ea44758019213201b4025800f0e1e1a2c03b854501ce1b041288e7100be003607b8047001a2d644e98b4b00e611ec58d401d800a001c00c804b018642fc74c832b1e063bf412582cd05c208c4096822d10ea001405280e700ee00140048007002e23ac00083fb213210bc005806d0096030c0078251015239c402980f700be011c00689d316964f0458d4019800a166c00c401580c6001c186801d002a06040c18f92803b001c1868fd1204e43f414581bc8033001406380110266001499084bd01960344060882b018e008a00ac2832521004e003830d1f4a417487790168023001403c800900020fec0038011118205d2008c005001200041fd801100f23f5a008c0a50009002e004801d005e01c40008434801301dc0008007000a01b400581170096004406e84fb020a002428180f10102005400c83a900250066002804b000e030c85f8e990a72181c116832b03c21a2c02d82e505c2039c13a4015800e092c002804b00220064005800f070a07540328dd301ce2942009c00f01c50046002806d0096001c06185a719a214ec29e80130282396c06690bf2642112c1fb868b020e07ec05e84490412011c27d80e71985002e002806d0096001c0618011001636bc7af85a719a214ec29e80130412050472d8f67019a42fc990844b07ee011c3458f63020e13ec72c813e8027001400f86050a7a4c82004c59b097a4c82002c06d002e01dc000800f026e00146d780710011003603b8001002a081c05189d0801301dc000802b0012008403b8001001e232c39e80ad06ea081c009817d00d20032002c009000e030c00280311d6a0fe41708001001e01dc43584b9099610e46cb807f09f60414281942709020e1c07880251dca032404d8071110224ec40281eb004e00a40164031800a01dc0078047041200c47f2803300121e5ca1f8151238601ac7af4033a5aa125a018c047000a4b5400080772326470c02180090f2e01c43f092de800b01dc0078033007a001402380dd0092019a002c007001200ec01f803d007201dc000800f09f6001424a8d7b1d6636a46ee81090805001603b8001001e002c03e803100e2377413b8004806701dc000800f006a082c0238037008205540198137001500ce019804380ee003c0214041806601dc007804100870124a134037806a083410580470066002427d804300de1d043a6873f247a00dc2408077001e3e947f28049092a3bac3c48e94808736e40708495008100de03b8001000e0c34007904f1abe051c0208f1301f604e201ac007061a3f9c01a803320da03846af8153252500d60038fe700ee0c34007804701ba03940248f61006e4142019c077000e02d406240319d8e0834764402d9da211f4087402b814e003c4f680308027081c32a804700fe04141c39074800f01c403b8001000e003c0048013004a00ac01980b1005a28da019c0130012001c00b806d0066023404b80a1013e081c0264033801e004c0128007000201b4004802b059e1b6c00b838d00ea00cc5228a4911ba010c6f98ebd062e22bca0f81a9035e085410980988067004c0078025000e0004016802b93e6040c4f8401380da0004009802b009e2b52015c0130056001c0048001002e003c0d680430b5221044118035008a2fa45ff803316d100d60078beb16d63004019c069285d004e0158007002e1b6c1c68013035a010c3824013801e01b40008012805701b40008017001e02c401580b3015600d4041402b800202c403680070012005c0158043006602bc6f980e700e500ce02280fc806303e4789402b801e02540478087012201140348055040e05f2009c09d006a36da003c0010066012c018806d00a2001c03b80130042003c103809d15aa040c0278a43006a02ea009c00f0286012c0238d6b0042004c1bd92b5055226ba003c07700da00cc025802b008e02fc00b800f000e367c11791c3019e03ac07682010a72024c00c810112ee08f200fccd1089d001e019802b008e02fc00b800f000e03d405c8019003e509c0308024800f02fc00780d3000e04b4100823d003201640a44061808e02fc025800f01ea02e400c806721320524093801d00b208f403080e701bd018605f80cf0b360adc044402b80da00cc05f804b0056005c00782730116033c3ed8bf100ee14e4080823d03d604dca1380771516270a028c033002e02fc00781a7014a42fc990854525aa169c87180b903f60b9c05b403381b200c406a806d006600240288d41040e0004030811880a300ac06c80d50b7a0004073807b16462fbc034805080f701ec6ec8b4e81b3036403b8a4c81b301dc000810314710356015803100da003c5d880d500ee009206ac5bd0066003c0a680011cc62e7c5dd8069040e177442191188057005c0158075800201dc51a8103148d00ae00b800f0056302469b8bb5059e000468380691ba900ae000804b0062005c036807515aa046468181ad005501d605f800f00ea) (ReplayFast.packedGroup 1 0xba01c400c80110012000484c800b08020014036804b000e030c007801711d600741d883a9010a035c006832d00ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36128 : (runProg 6 (evenMask 217) (s36128,get4 s36128 0) p36128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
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
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h61 h64 h68 h75 h78 h84 h94 h100 h107 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s36128 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R Z7271 u75 75),(R u1 Z3 1)⟩,⟨(R u84 Z901 84),Z4824,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,Z5496,Z1712,Z1712⟩,⟨(R u116 Z2642 116),(R Z6795 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3840,Z7465,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z4948 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1924,Z5648,Z1924,Z1924⟩,⟨Z2864,Z6894,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4080 u14 14) u78 78),Z7654,(R u1 Z395 1)⟩,⟨Z1322,(R (R Z5045 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2080,Z5779,Z2080,Z2080⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7058 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4562,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5352 u100 100),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2425,Z6609,Z2425,Z2425⟩,⟨Z3445,Z7157,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3707,Z7314,(R u65 Z22 65)⟩,⟨(R u84 Z948 84),(R Z4846 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1743,(R Z5529 u100 100),Z1743,Z1743⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z6819 u28 28) u68 68),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3878,Z7515,(R u7 Z302 7)⟩,⟨(R u71 Z1175 71),(R (R Z4972 u14 14) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1977,(R Z5681 u100 100),Z1977,Z1977⟩,⟨(R u116 Z2911 116),Z6926,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4116 u14 14) u78 78),Z7699,(R Z462 u14 14)⟩,⟨Z1374,Z5220,Z1374,Z1374⟩,⟨(R u121 Z2128 121),Z5839,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3320,Z7082,Z3320,Z3320⟩⟩,⟨⟨(R Z754 u75 75),Z4702,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1585,Z5394,Z1585,Z1585⟩,⟨Z2454,(R Z6730 u68 68),Z2454,Z2454⟩,⟨Z3503,(R Z7190 u75 75),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,Z7387,(R u1 Z39 1)⟩,⟨Z1032,Z4880,Z1032,Z1032⟩,⟨(R Z1787 u43 43),Z5579,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2761,(R (R Z6845 u28 28) u68 68),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3974 u14 14) u78 78),Z7556,(R u71 Z322 71)⟩,⟨Z1224,(R (R (R Z4997 u14 14) u78 78) u100 100),Z1224,Z1224⟩,⟨(R u71 Z2018 71),(R Z5701 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R Z6982 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z499,Z4342,(R Z7748 u28 28),Z499⟩,⟨(R u84 Z1429 84),Z5262,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5861,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3352,Z7104,Z3352,Z3352⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z4744 u14 14) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1614,(R Z5419 u100 100),Z1614,Z1614⟩,⟨(R u57 Z2518 57),(R (R Z6749 u68 68) u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,(R Z7212 u75 75),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3805,Z7436,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R Z4931 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1879,Z5614,Z1879,Z1879⟩,⟨Z2838,(R Z6868 u68 68),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z339 7),Z4042,Z7605,(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),(R (R Z5020 u14 14) u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2049,Z5739,Z2049,Z2049⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7038 u75 75),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z593 u68 68) u75 75),Z4467,Z7784,(R (R Z593 u68 68) u75 75)⟩,⟨(R u94 Z1474 94),Z5303,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6149,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3390,(R Z7130 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z851 65),Z4793,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,(R Z5453 u100 100),Z1659,Z1659⟩,⟨(R Z2585 u54 54),(R Z6773 u68 68),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3613,(R Z7243 u75 75),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3663,(R Z7278 u75 75),(R u1 Z7 1)⟩,⟨(R u84 Z905 84),Z4830,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1720,Z5502,Z1720,Z1720⟩,⟨(R u116 Z2647 116),(R Z6800 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z247,Z3860,Z7471,Z247⟩,⟨(R u7 Z1146 7),(R (R Z4952 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1937,(R Z5657 u100 100),Z1937,Z1937⟩,⟨Z2873,Z6900,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4092 u14 14) u78 78),Z7667,(R u1 Z402 1)⟩,⟨(R u94 Z1331 94),(R (R Z5049 u14 14) u78 78),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u57 Z2089 57),Z5783,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3254,Z7065,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z716 7),Z4644,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1555,(R Z5357 u100 100),Z1555,Z1555⟩,⟨Z2430,(R Z6715 u68 68),Z2430,Z2430⟩,⟨Z3470,Z7164,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,Z7337,(R u65 Z27 65)⟩,⟨(R u84 Z997 84),Z4852,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1756,Z5540,Z1756,Z1756⟩,⟨(R u116 Z2703 116),(R Z6830 u68 68),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3882,(R Z7525 u28 28),(R u7 Z308 7)⟩,⟨Z1197,(R (R (R Z4979 u14 14) u78 78) u100 100),Z1197,Z1197⟩,⟨(R u7 Z1987 7),(R Z5686 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2933 57),(R Z6936 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z476,Z4214,Z7712,Z476⟩,⟨Z1389,Z5233,Z1389,Z1389⟩,⟨(R (R Z2159 u44 44) u46 46),Z5846,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3324,Z7087,Z3324,Z3324⟩⟩,⟨⟨Z768,Z4722,Z768,Z768⟩,⟨Z1592,Z5401,Z1592,Z1592⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6734 u68 68),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3519,(R Z7194 u75 75),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3775,Z7403,(R u1 Z43 1)⟩,⟨Z1046,Z4891,Z1046,Z1046⟩,⟨(R u107 Z1802 107),(R Z5587 u100 100),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6850 u68 68),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z3990,(R Z7578 u28 28),(R u71 Z327 71)⟩,⟨Z1228,(R (R Z5002 u14 14) u78 78),Z1228,Z1228⟩,⟨(R u71 Z2023 71),(R Z5705 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6994 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z518 u43 43),Z4368,(R Z7754 u28 28),(R Z518 u43 43)⟩,⟨(R u84 Z1434 84),Z5271,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5868,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3359,Z7110,Z3359,Z3359⟩⟩,⟨⟨Z809,(R (R Z4748 u14 14) u78 78),Z809,Z809⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5426,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R (R Z6753 u68 68) u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R Z7221 u75 75),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3824,(R Z7444 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u94 Z1104 94),(R (R Z4935 u14 14) u78 78),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1897,Z5627,Z1897,Z1897⟩,⟨Z2849,(R Z6875 u68 68),Z2849,Z2849⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4056 u14 14) u78 78),Z7612,(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R (R Z5033 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2054,Z5748,Z2054,Z2054⟩,⟨(R u121 Z3057 121),(R Z7042 u75 75),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4474 u100 100),Z7809,(R Z620 u14 14)⟩,⟨(R u94 Z1479 94),Z5322,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2336,Z6325,Z2336,Z2336⟩,⟨Z3417,(R Z7136 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z859,Z4798,Z859,Z859⟩,⟨(R u1 Z1672 1),Z5468,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,(R Z6781 u68 68),Z2596,Z2596⟩,⟨Z3617,(R (R Z7251 u28 28) u75 75),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,Z7293,(R u1 Z14 1)⟩,⟨Z928,Z4835,Z928,Z928⟩,⟨Z1728,Z5511,Z1728,Z1728⟩,⟨Z2655,(R (R Z6808 u28 28) u68 68),Z2655,Z2655⟩⟩,⟨⟨(R Z271 u14 14),Z3864,Z7480,(R Z271 u14 14)⟩,⟨(R u71 Z1161 71),(R (R Z4960 u14 14) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1954,(R Z5661 u100 100),Z1954,Z1954⟩,⟨Z2877,(R Z6905 u75 75),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4100 u14 14) u78 78),Z7677,(R u65 Z430 65)⟩,⟨Z1355,(R (R Z5053 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5787,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7071,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4666,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1566,(R Z5362 u100 100),Z1566,Z1566⟩,⟨Z2435,(R Z6719 u68 68),Z2435,Z2435⟩,⟨Z3488,(R Z7176 u75 75),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R Z7356 u28 28),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4860,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1760 u100 100),Z5550,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6834 u68 68),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3886,Z7533,(R u7 Z314 7)⟩,⟨(R Z1204 u20 20),(R (R Z4986 u14 14) u78 78),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u7 Z1995 7),(R Z5691 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z6941,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z486,Z4246,(R Z7735 u28 28),Z486⟩,⟨(R Z1393 u75 75),Z5245,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u108 Z2166 108),Z5853,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3328,Z7092,Z3328,Z3328⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4735 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1598,Z5407,Z1598,Z1598⟩,⟨(R u108 Z2485 108),(R Z6739 u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3531,(R Z7199 u75 75),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,Z7412,(R u65 Z67 65)⟩,⟨Z1070,(R (R Z4921 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1819,(R Z5596 u100 100),Z1819,Z1819⟩,⟨Z2827,(R Z6856 u68 68),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z331 71),Z4010,(R Z7588 u28 28),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R (R Z5010 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2036,Z5712,Z2036,Z2036⟩,⟨Z3018,(R Z7000 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z548,Z4402,(R Z7767 u28 28),Z548⟩,⟨(R u84 Z1440 84),Z5285,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z5957 u68 68),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3376,(R Z7118 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z817 1),Z4777,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1637,Z5435,Z1637,Z1637⟩,⟨(R u121 Z2548 121),(R (R Z6758 u68 68) u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,(R (R Z7228 u28 28) u75 75),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z163,Z3828,(R Z7448 u28 28),Z163⟩,⟨(R u94 Z1110 94),(R (R Z4939 u14 14) u78 78),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1903,Z5633,Z1903,Z1903⟩,⟨Z2854,Z6886,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4060 u14 14) u78 78),(R Z7633 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5037 u14 14) u78 78),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2064,Z5765,Z2064,Z2064⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7047 u75 75),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z641,(R Z4490 u100 100),Z641,Z641⟩,⟨Z1487,Z5333,Z1487,Z1487⟩,⟨(R (R Z2346 u110 110) u125 125),Z6457,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3425,Z7145,Z3425,Z3425⟩⟩,⟨⟨Z881,Z4803,Z881,Z881⟩,⟨(R u65 Z1692 65),Z5484,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2625,(R Z6785 u68 68),Z2625,Z2625⟩,⟨Z3632,(R Z7257 u75 75),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,Z7299,(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R Z4841 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1734,(R Z5522 u100 100),Z1734,Z1734⟩,⟨Z2659,(R Z6812 u68 68),Z2659,Z2659⟩⟩,⟨⟨(R Z295 u78 78),Z3874,(R Z7502 u28 28),(R Z295 u78 78)⟩,⟨(R u71 Z1169 71),(R (R Z4966 u14 14) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1973 u118 118),(R Z5668 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6911 u75 75),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z450,(R (R Z4112 u14 14) u78 78),(R Z7691 u28 28),Z450⟩,⟨(R Z1364 u28 28),(R Z5196 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5833,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3263 u125 125),Z7076,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z740 71),Z4686,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1579,Z5376,Z1579,Z1579⟩,⟨(R u107 Z2440 107),(R Z6724 u68 68),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3495,(R Z7183 u75 75),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3754,Z7371,Z35⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4867,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1765,Z5570,Z1765,Z1765⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6840 u28 28) u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z3931,Z7547,(R u71 Z318 71)⟩,⟨(R u84 Z1213 84),(R (R (R Z4991 u14 14) u78 78) u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2010 71),(R Z5696 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6964,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z490,Z4308,(R Z7742 u28 28),Z490⟩,⟨(R u84 Z1425 84),(R Z5255 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5857,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3337,Z7099,Z3337,Z3337⟩⟩,⟨⟨Z790,(R (R (R Z4739 u14 14) u78 78) u100 100),Z790,Z790⟩,⟨Z1603,Z5415,Z1603,Z1603⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6743 u68 68),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3550,(R Z7207 u75 75),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3787,Z7417,(R u65 Z71 65)⟩,⟨Z1075,(R (R (R Z4925 u14 14) u78 78) u100 100),Z1075,Z1075⟩,⟨(R (R Z1839 u44 44) u52 52),Z5609,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2832,(R Z6862 u68 68),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z335 7),Z4030,(R Z7592 u28 28),(R u7 Z335 7)⟩,⟨(R u121 Z1265 121),(R (R Z5016 u14 14) u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2044,Z5716,Z2044,Z2044⟩,⟨(R u57 Z3029 57),Z7016,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z584,Z4420,Z7775,Z584⟩,⟨Z1464,Z5295,Z1464,Z1464⟩,⟨Z2295,(R Z6005 u68 68),Z2295,Z2295⟩,⟨Z3384,Z7123,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z843 65),Z4788,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u94 Z1644 94),Z5442,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2560,(R Z6764 u68 68),Z2560,Z2560⟩,⟨Z3608,(R (R Z7238 u28 28) u75 75),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,Z7455,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R Z4944 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1920,Z5641,Z1920,Z1920⟩,⟨Z2859,Z6890,Z2859,Z2859⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4071 u14 14) u78 78),(R Z7646 u28 28),(R Z386 u68 68)⟩,⟨(R u94 Z1315 94),(R (R Z5041 u14 14) u78 78),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2076,Z5775,Z2076,Z2076⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7054,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4508 u100 100),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5346,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2404,(R Z6545 u28 28),Z2404,Z2404⟩,⟨Z3434,Z7151,Z3434,Z3434⟩⟩,⟨⟨(R Z887 u20 20),Z4813,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1700 65),Z5490,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2633,(R Z6790 u68 68),Z2633,Z2633⟩,⟨Z3644,(R Z7265 u75 75),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,(R Z7272 u75 75),(R u1 Z4 1)⟩,⟨(R u84 Z902 84),Z4825,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1713,Z5497,Z1713,Z1713⟩,⟨(R u116 Z2644 116),(R (R Z6796 u28 28) u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3854,Z7467,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z4949 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1925,Z5650,Z1925,Z1925⟩,⟨Z2865,Z6895,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4082 u14 14) u78 78),Z7655,(R u1 Z396 1)⟩,⟨(R u94 Z1325 94),(R (R Z5046 u14 14) u78 78),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R Z2081 u100 100),Z5780,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7061,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4578,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 (R Z1547 u78 78) 94),(R Z5353 u100 100),(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,⟨(R Z2426 u43 43),Z6653,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3446,Z7158,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3708,(R Z7322 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z950 84),(R Z4847 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1744,(R Z5531 u100 100),Z1744,Z1744⟩,⟨(R u116 Z2697 116),(R Z6822 u68 68),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3879,Z7516,(R u7 Z304 7)⟩,⟨Z1182,(R (R Z4976 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u7 Z1981 7),(R Z5682 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2914,Z6932,Z2914,Z2914⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z4120 u14 14) u78 78),Z7705,(R Z465 u14 14)⟩,⟨Z1378,Z5221,Z1378,Z1378⟩,⟨Z2136,Z5840,Z2136,Z2136⟩,⟨Z3321,Z7083,Z3321,Z3321⟩⟩,⟨⟨Z758,Z4704,Z758,Z758⟩,⟨Z1586,Z5395,Z1586,Z1586⟩,⟨Z2463,(R (R Z6731 u68 68) u75 75),Z2463,Z2463⟩,⟨Z3505,(R Z7191 u75 75),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,Z7398,(R u1 Z40 1)⟩,⟨Z1038,Z4883,Z1038,Z1038⟩,⟨Z1788,Z5580,Z1788,Z1788⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z6847 u28 28) u68 68),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z3975 u14 14) u78 78),Z7558,(R u71 Z324 71)⟩,⟨(R u84 Z1225 84),(R (R (R Z4998 u14 14) u78 78) u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2019 71),(R Z5702 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6986,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z514,Z4350,(R Z7749 u28 28),Z514⟩,⟨Z1430,Z5266,Z1430,Z1430⟩,⟨(R u107 Z2226 107),Z5862,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3353,Z7106,Z3353,Z3353⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4745 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5421,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),(R (R Z6750 u68 68) u75 75),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3570,(R (R Z7217 u28 28) u75 75),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3806,Z7437,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z4932 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1893,Z5615,Z1893,Z1893⟩,⟨Z2842,(R Z6869 u68 68),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z340 7),Z4046,Z7606,(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R (R Z5029 u14 14) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2050,Z5741,Z2050,Z2050⟩,⟨(R u121 Z3048 121),(R Z7039 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,Z4468,Z7790,Z599⟩,⟨(R u94 Z1475 94),Z5305,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6213 u75 75),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3412,(R Z7131 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z853 65),Z4794,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),Z5454,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6774 u68 68),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3614,(R (R Z7248 u28 28) u75 75),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3665,(R Z7280 u75 75),(R u1 Z11 1)⟩,⟨(R u84 Z906 84),Z4831,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1723,Z5506,Z1723,Z1723⟩,⟨(R u116 Z2649 116),(R Z6801 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R Z268 u14 14),Z3861,Z7474,(R Z268 u14 14)⟩,⟨(R u7 Z1148 7),(R (R Z4953 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5658 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2874,(R Z6902 u75 75),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4094 u14 14) u78 78),Z7668,(R u65 Z418 65)⟩,⟨(R Z1338 u122 122),(R (R Z5050 u14 14) u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 Z2091 57),Z5784,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3255,Z7068,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z719 7),Z4650,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1557,(R Z5358 u100 100),Z1557,Z1557⟩,⟨(R u107 Z2432 107),(R Z6716 u68 68),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3471,Z7166,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3715,Z7347,(R u65 Z28 65)⟩,⟨(R u84 Z998 84),Z4853,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1757,Z5543,Z1757,Z1757⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6831 u68 68),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3883,(R Z7526 u28 28),(R u7 Z309 7)⟩,⟨Z1198,(R (R Z4981 u14 14) u78 78),Z1198,Z1198⟩,⟨(R u7 Z1990 7),(R Z5687 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2935 57),Z6938,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z480,Z4230,Z7713,Z480⟩,⟨(R Z1390 u75 75),(R Z5235 u100 100),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R Z2161 u46 46),Z5848,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3325,Z7088,Z3325,Z3325⟩⟩,⟨⟨Z775,Z4724,Z775,Z775⟩,⟨Z1594,Z5403,Z1594,Z1594⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6735 u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3521,(R Z7195 u75 75),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,Z7404,(R u1 Z44 1)⟩,⟨Z1047,Z4892,Z1047,Z1047⟩,⟨(R u107 Z1805 107),(R Z5588 u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2771 u125 125),(R Z6851 u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z3994,Z7579,(R u71 Z328 71)⟩,⟨Z1232,(R (R Z5005 u14 14) u78 78),Z1232,Z1232⟩,⟨Z2030,(R Z5706 u100 100),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4376 u100 100),(R Z7756 u28 28),(R Z519 u43 43)⟩,⟨(R u84 Z1435 84),Z5274,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5869,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3372,Z7111,Z3372,Z3372⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z4749 u14 14) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u94 Z1633 94),Z5429,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u121 Z2542 121),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,(R Z7222 u75 75),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z156,Z3825,(R Z7445 u28 28),Z156⟩,⟨Z1105,(R (R Z4936 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1899,Z5629,Z1899,Z1899⟩,⟨Z2850,(R Z6877 u68 68),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4057 u14 14) u78 78),Z7613,(R u7 Z344 7)⟩,⟨Z1282,(R (R Z5034 u14 14) u78 78),Z1282,Z1282⟩,⟨Z2055,Z5750,Z2055,Z2055⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7043 u28 28) u75 75),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4475 u100 100),Z7824,(R Z621 u14 14)⟩,⟨(R u94 Z1481 94),Z5324,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6377,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3418,Z7138,Z3418,Z3418⟩⟩,⟨⟨Z864,Z4799,Z864,Z864⟩,⟨(R u1 Z1674 1),Z5470,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2602 116),(R Z6782 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3618,(R (R Z7252 u28 28) u75 75),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,Z7294,(R u1 Z15 1)⟩,⟨Z932,Z4837,Z932,Z932⟩,⟨Z1729,Z5515,Z1729,Z1729⟩,⟨Z2656,(R Z6809 u68 68),Z2656,Z2656⟩⟩,⟨⟨Z286,Z3866,(R Z7491 u28 28),Z286⟩,⟨(R u71 Z1163 71),(R (R Z4963 u14 14) u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1957,(R Z5664 u100 100),Z1957,Z1957⟩,⟨Z2878,(R Z6906 u75 75),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4102 u14 14) u78 78),Z7681,(R u65 Z431 65)⟩,⟨Z1358,(R (R Z5054 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u121 Z2115 121),Z5788,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7072 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4668,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1574,Z5370,Z1574,Z1574⟩,⟨Z2437,(R Z6720 u68 68),Z2437,Z2437⟩,⟨Z3489,(R (R Z7178 u28 28) u75 75),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,(R Z7357 u28 28),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4862,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1761 u100 100),Z5564,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2719,(R Z6836 u68 68),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z315 7),Z3895,Z7534,(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),(R (R Z4988 u14 14) u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1996 7),(R Z5693 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R Z6949 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4248,(R Z7736 u28 28),(R Z487 u78 78)⟩,⟨(R u84 Z1422 84),(R Z5247 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2171,Z5854,Z2171,Z2171⟩,⟨Z3331,Z7095,Z3331,Z3331⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4736 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1600,Z5409,Z1600,Z1600⟩,⟨(R u108 Z2487 108),(R Z6740 u68 68),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3545,(R Z7202 u75 75),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,(R Z7413 u28 28),(R u65 Z68 65)⟩,⟨Z1072,(R (R Z4922 u14 14) u78 78),Z1072,Z1072⟩,⟨Z1822,(R Z5597 u100 100),Z1822,Z1822⟩,⟨Z2828,(R Z6857 u68 68),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z332 71),Z4018,(R Z7589 u28 28),(R u71 Z332 71)⟩,⟨(R u57 Z1244 57),(R (R Z5013 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2038,Z5713,Z2038,Z2038⟩,⟨(R u57 Z3019 57),Z7001,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z551,Z4412,Z7769,Z551⟩,⟨Z1443,Z5289,Z1443,Z1443⟩,⟨(R u108 Z2280 108),(R Z5969 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3378,Z7120,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z823 1),Z4781,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1638,Z5437,Z1638,Z1638⟩,⟨(R u121 Z2550 121),(R (R Z6759 u68 68) u75 75),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3594,(R Z7230 u75 75),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3829,(R Z7450 u28 28),(R Z164 u20 20)⟩,⟨Z1114,(R (R (R Z4940 u14 14) u78 78) u100 100),Z1114,Z1114⟩,⟨Z1905,Z5636,Z1905,Z1905⟩,⟨Z2855,Z6887,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4064 u14 14) u78 78),Z7637,(R u71 Z368 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5038 u14 14) u78 78),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2070,Z5768,Z2070,Z2070⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7048 u75 75),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z644,(R Z4494 u100 100),Z644,Z644⟩,⟨Z1490,Z5338,Z1490,Z1490⟩,⟨(R Z2347 u125 125),Z6469,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3427,Z7146,Z3427,Z3427⟩⟩,⟨⟨Z882,Z4807,Z882,Z882⟩,⟨(R u65 Z1694 65),Z5487,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2629,(R Z6786 u68 68),Z2629,Z2629⟩,⟨Z3633,(R Z7258 u75 75),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z7300,(R u65 Z19 65)⟩,⟨(R Z942 u20 20),(R Z4842 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1735,(R Z5524 u100 100),Z1735,Z1735⟩,⟨Z2665,(R Z6813 u68 68),Z2665,Z2665⟩⟩,⟨⟨Z296,Z3875,Z7506,Z296⟩,⟨(R u71 Z1171 71),(R (R (R Z4967 u14 14) u78 78) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5669 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6912 u75 75),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4113 u14 14) u78 78),(R Z7692 u28 28),Z456⟩,⟨Z1368,Z5205,Z1368,Z1368⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5835,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3317,Z7077,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z745 71),Z4688,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1580,Z5379,Z1580,Z1580⟩,⟨(R u107 Z2444 107),(R Z6725 u68 68),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3498,(R Z7185 u75 75),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z7378,(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4876,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1766,Z5574,Z1766,Z1766⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6841 u28 28) u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z3947,Z7549,(R u71 Z319 71)⟩,⟨(R u84 Z1215 84),(R (R (R Z4992 u14 14) u78 78) u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2012 71),(R Z5697 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),Z6965,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4316,(R Z7743 u28 28),(R Z491 u78 78)⟩,⟨Z1426,(R Z5256 u100 100),Z1426,Z1426⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5858,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3339,Z7100,Z3339,Z3339⟩⟩,⟨⟨Z794,(R (R Z4740 u14 14) u78 78),Z794,Z794⟩,⟨Z1604,Z5416,Z1604,Z1604⟩,⟨Z2507,(R Z6745 u68 68),Z2507,Z2507⟩,⟨Z3563,(R Z7208 u75 75),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3789,Z7418,(R Z87 u68 68)⟩,⟨Z1076,(R (R Z4927 u14 14) u78 78),Z1076,Z1076⟩,⟨(R (R Z1844 u44 44) u52 52),Z5610,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2833,(R Z6863 u68 68),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z336 7),Z4034,(R Z7594 u28 28),(R u7 Z336 7)⟩,⟨(R u121 Z1268 121),(R (R Z5017 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2046,Z5730,Z2046,Z2046⟩,⟨(R u57 Z3031 57),Z7022,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u108 Z585 108),Z4442,Z7776,(R u108 Z585 108)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5296,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2308,(R Z6009 u68 68),Z2308,Z2308⟩,⟨Z3385,Z7127,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z845 65),Z4789,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u94 Z1646 94),(R Z5444 u100 100),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2570,(R (R Z6769 u28 28) u68 68),Z2570,Z2570⟩,⟨Z3609,(R Z7240 u75 75),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,Z7461,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z4945 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1921,Z5642,Z1921,Z1921⟩,⟨Z2860,(R Z6891 u28 28),Z2860,Z2860⟩⟩,⟨⟨Z387,(R (R (R Z4074 u14 14) u78 78) u100 100),(R Z7647 u28 28),Z387⟩,⟨Z1317,(R (R Z5042 u14 14) u78 78),Z1317,Z1317⟩,⟨(R Z2077 u100 100),Z5776,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7055,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4530,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5347,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2411,(R Z6549 u28 28),Z2411,Z2411⟩,⟨Z3437,Z7152,Z3437,Z3437⟩⟩,⟨⟨(R Z888 u20 20),(R Z4814 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1701 65),Z5492,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2634 u52 52),(R Z6792 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3645,(R Z7266 u75 75),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,(R Z7273 u75 75),(R u1 Z5 1)⟩,⟨(R u84 Z903 84),(R Z4826 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1714,Z5498,Z1714,Z1714⟩,⟨(R u116 Z2645 116),(R Z6797 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3858,Z7468,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z4950 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1928,Z5652,Z1928,Z1928⟩,⟨Z2866,Z6896,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4083 u14 14) u78 78),Z7659,(R u1 Z398 1)⟩,⟨(R u94 Z1326 94),(R (R Z5047 u14 14) u78 78),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2082 u100 100),Z5781,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7062,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4584,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,(R Z5355 u100 100),Z1553,Z1553⟩,⟨(R Z2427 u43 43),(R Z6713 u68 68),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3447,Z7160,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,Z7326,(R u65 Z25 65)⟩,⟨(R u84 Z952 84),(R Z4848 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1746,Z5532,Z1746,Z1746⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6823 u68 68),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3880,(R Z7523 u28 28),(R u7 Z305 7)⟩,⟨Z1184,(R (R Z4977 u14 14) u78 78),Z1184,Z1184⟩,⟨(R u7 Z1984 7),(R Z5683 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2923 116),Z6933,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z469,Z4200,Z7707,Z469⟩,⟨Z1385,(R Z5223 u100 100),Z1385,Z1385⟩,⟨Z2145,Z5842,Z2145,Z2145⟩,⟨Z3322,Z7084,Z3322,Z3322⟩⟩,⟨⟨Z764,Z4714,Z764,Z764⟩,⟨Z1588,Z5397,Z1588,Z1588⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6732 u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3506,(R (R Z7192 u28 28) u75 75),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,Z7400,(R u1 Z41 1)⟩,⟨Z1041,Z4886,Z1041,Z1041⟩,⟨(R Z1790 u43 43),Z5584,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6848 u68 68),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3976 u14 14) u78 78),(R Z7568 u28 28),(R u71 Z325 71)⟩,⟨(R u84 Z1226 84),(R (R (R Z4999 u14 14) u78 78) u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2021 71),(R Z5703 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),(R Z6992 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4362,(R Z7751 u28 28),(R Z515 u43 43)⟩,⟨(R u84 Z1431 84),Z5269,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5864,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3355,Z7107,Z3355,Z3355⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z4746 u14 14) u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5423,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R (R Z6751 u68 68) u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,(R Z7219 u75 75),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3818,Z7438,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4933 u14 14) u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1894,Z5616,Z1894,Z1894⟩,⟨Z2843,(R Z6871 u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4054 u14 14) u78 78),Z7607,(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R (R Z5030 u14 14) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2052,Z5742,Z2052,Z2052⟩,⟨(R u121 Z3055 121),(R Z7040 u75 75),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z615,(R Z4470 u100 100),Z7798,Z615⟩,⟨(R u94 Z1476 94),Z5310,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6269,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3413,(R Z7132 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z854 65),Z4796,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),Z5458,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2589 116),(R Z6779 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3615,(R (R Z7249 u28 28) u75 75),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,(R Z7282 u75 75),(R u1 Z12 1)⟩,⟨Z915,Z4832,Z915,Z915⟩,⟨Z1724,Z5508,Z1724,Z1724⟩,⟨Z2651,(R Z6806 u68 68),Z2651,Z2651⟩⟩,⟨⟨(R Z269 u14 14),Z3862,Z7476,(R Z269 u14 14)⟩,⟨(R u7 Z1149 7),(R (R Z4956 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5659 u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2875,(R Z6903 u75 75),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4096 u14 14) u78 78),Z7673,(R u65 Z421 65)⟩,⟨Z1341,(R (R Z5051 u14 14) u78 78),Z1341,Z1341⟩,⟨(R u57 Z2093 57),Z5785,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3256,Z7069,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z720 7),Z4654,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1560,(R Z5360 u100 100),Z1560,Z1560⟩,⟨(R u107 Z2433 107),(R Z6717 u68 68),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3472,(R Z7173 u75 75),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R Z7354 u28 28),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4856,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1758,Z5545,Z1758,Z1758⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6832 u68 68),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z310 7),Z3884,(R Z7530 u28 28),(R u7 Z310 7)⟩,⟨Z1202,(R (R Z4983 u14 14) u78 78),Z1202,Z1202⟩,⟨(R u7 Z1992 7),(R Z5689 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z6939,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z481,Z4234,(R Z7733 u28 28),Z481⟩,⟨(R Z1391 u75 75),Z5239,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5850,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3326,Z7089,Z3326,Z3326⟩⟩,⟨⟨Z777,Z4732,Z777,Z777⟩,⟨Z1595,Z5405,Z1595,Z1595⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6737 u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3522,(R Z7196 u75 75),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,Z7405,(R u1 Z45 1)⟩,⟨Z1049,Z4893,Z1049,Z1049⟩,⟨(R u107 Z1808 107),(R Z5592 u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2825,(R Z6853 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),(R Z4002 u100 100),Z7581,(R u71 Z329 71)⟩,⟨Z1235,(R (R Z5006 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2031,(R Z5707 u100 100),Z2031,Z2031⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6996 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z546,Z4392,(R Z7760 u28 28),Z546⟩,⟨(R u84 Z1437 84),Z5275,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5871,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3373,Z7112,Z3373,Z3373⟩⟩,⟨⟨Z811,(R (R Z4750 u14 14) u78 78),Z811,Z811⟩,⟨(R u94 Z1634 94),(R Z5431 u100 100),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u121 Z2544 121),(R (R Z6756 u68 68) u75 75),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3589,(R Z7224 u75 75),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,Z3826,(R Z7446 u28 28),Z159⟩,⟨(R u94 Z1107 94),(R (R Z4937 u14 14) u78 78),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1900,Z5630,Z1900,Z1900⟩,⟨Z2852,(R Z6884 u75 75),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4058 u14 14) u78 78),Z7617,(R u71 Z362 71)⟩,⟨Z1288,(R (R Z5035 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2058,Z5752,Z2058,Z2058⟩,⟨(R u121 Z3059 121),(R Z7045 u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4482 u100 100),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1484,Z5325,Z1484,Z1484⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6409 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3422,Z7139,Z3422,Z3422⟩⟩,⟨⟨Z869,Z4800,Z869,Z869⟩,⟨(R u1 Z1675 1),Z5471,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z6783 u28 28) u68 68),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3619,(R (R Z7254 u28 28) u75 75),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,Z7295,(R u1 Z16 1)⟩,⟨Z935,(R Z4838 u100 100),Z935,Z935⟩,⟨Z1731,Z5516,Z1731,Z1731⟩,⟨Z2657,(R Z6810 u68 68),Z2657,Z2657⟩⟩,⟨⟨Z289,Z3868,Z7494,Z289⟩,⟨(R u71 Z1165 71),(R (R Z4964 u14 14) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1963,(R Z5666 u100 100),Z1963,Z1963⟩,⟨Z2888,(R (R Z6907 u28 28) u75 75),Z2888,Z2888⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4108 u14 14) u78 78),(R Z7689 u28 28),(R Z436 u75 75)⟩,⟨Z1361,(R (R Z5055 u14 14) u78 78),Z1361,Z1361⟩,⟨(R u121 Z2117 121),Z5825,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7074,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),Z4670,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1577,Z5371,Z1577,Z1577⟩,⟨(R u107 Z2438 107),(R (R Z6721 u28 28) u68 68),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3491,(R Z7181 u75 75),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3752,(R Z7359 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z1007 84),Z4863,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1762 u100 100),Z5566,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2735,(R Z6838 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z316 7),Z3915,Z7540,(R u7 Z316 7)⟩,⟨(R Z1207 u20 20),(R (R Z4989 u14 14) u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1997 7),(R Z5694 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z6953,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4286,(R Z7740 u28 28),(R Z488 u78 78)⟩,⟨Z1423,(R Z5248 u100 100),Z1423,Z1423⟩,⟨(R u108 Z2177 108),Z5855,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3333,Z7096,Z3333,Z3333⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4737 u14 14) u78 78),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1601,Z5411,Z1601,Z1601⟩,⟨Z2489,(R Z6741 u68 68),Z2489,Z2489⟩,⟨Z3546,(R Z7203 u75 75),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,Z7415,(R u65 Z69 65)⟩,⟨Z1073,(R (R Z4923 u14 14) u78 78),Z1073,Z1073⟩,⟨Z1825,Z5598,Z1825,Z1825⟩,⟨Z2830,(R Z6858 u68 68),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z333 71),Z4022,(R Z7590 u28 28),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),(R (R Z5014 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2041,Z5714,Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z7003,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z557,Z4414,Z7770,Z557⟩,⟨Z1447,Z5290,Z1447,Z1447⟩,⟨(R u108 Z2281 108),(R (R Z5989 u28 28) u68 68),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3380,Z7121,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z825 1),Z4782,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1640,Z5438,Z1640,Z1640⟩,⟨(R u121 Z2551 121),(R (R Z6761 u68 68) u75 75),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3595,(R Z7232 u75 75),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3830,(R Z7452 u28 28),(R Z165 u20 20)⟩,⟨(R u94 Z1116 94),(R (R Z4941 u14 14) u78 78),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1914,Z5638,Z1914,Z1914⟩,⟨Z2856,Z6888,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4067 u14 14) u78 78),(R Z7644 u28 28),(R u71 Z369 71)⟩,⟨(R Z1312 u28 28),(R (R Z5039 u14 14) u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2071,Z5771,Z2071,Z2071⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7050 u75 75),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4502 u100 100),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1499 u125 125),(R Z5340 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2401,Z6489,Z2401,Z2401⟩,⟨Z3428,Z7147,Z3428,Z3428⟩⟩,⟨⟨Z884,Z4811,Z884,Z884⟩,⟨(R u65 Z1695 65),Z5488,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2630,(R Z6787 u68 68),Z2630,Z2630⟩,⟨Z3641,(R Z7259 u75 75),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3694,Z7301,(R u65 Z20 65)⟩,⟨Z943,(R Z4843 u100 100),Z943,Z943⟩,⟨Z1736,(R Z5525 u100 100),Z1736,Z1736⟩,⟨(R u116 Z2693 116),(R Z6817 u68 68),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z297 u78 78),Z3876,Z7507,(R Z297 u78 78)⟩,⟨(R u71 Z1172 71),(R (R Z4969 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5670 u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6916 u75 75),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z460,(R (R Z4114 u14 14) u78 78),(R Z7696 u28 28),Z460⟩,⟨Z1369,Z5206,Z1369,Z1369⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5837,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3318,Z7079,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z746 71),Z4694,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1583,Z5380,Z1583,Z1583⟩,⟨(R u107 Z2446 107),(R Z6726 u68 68),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3500,(R Z7188 u75 75),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,Z7383,(R u1 Z37 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z4877,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1768,Z5575,Z1768,Z1768⟩,⟨Z2757,(R (R Z6842 u28 28) u68 68),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z320 71),Z3955,Z7552,(R u71 Z320 71)⟩,⟨(R u84 Z1220 84),(R (R (R Z4994 u14 14) u78 78) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2013 71),(R Z5698 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),(R Z6972 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4320,(R Z7745 u28 28),(R Z492 u78 78)⟩,⟨Z1427,(R Z5257 u100 100),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5859,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3341,Z7101,Z3341,Z3341⟩⟩,⟨⟨Z801,(R (R Z4741 u14 14) u78 78),Z801,Z801⟩,⟨Z1605,Z5417,Z1605,Z1605⟩,⟨(R u57 Z2509 57),(R Z6747 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R Z7209 u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3801,(R Z7424 u28 28),Z88⟩,⟨Z1077,(R (R Z4929 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1871,Z5611,Z1871,Z1871⟩,⟨Z2834,(R Z6864 u68 68),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z337 7),Z4037,(R Z7596 u28 28),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R (R Z5018 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2047,Z5736,Z2047,Z2047⟩,⟨(R u57 Z3033 57),Z7024,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u108 Z588 108),Z4450,Z7777,(R u108 Z588 108)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5300,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,Z6029,Z2310,Z2310⟩,⟨Z3386,(R Z7128 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z847 65),Z4791,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1649,(R Z5448 u100 100),Z1649,Z1649⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6771 u68 68),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3610,(R Z7241 u75 75),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3837,Z7462,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z4946 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1922,Z5645,Z1922,Z1922⟩,⟨Z2862,Z6892,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4076 u14 14) u78 78) u100 100),(R Z7651 u28 28),(R u1 Z389 1)⟩,⟨(R u94 Z1319 94),(R (R Z5043 u14 14) u78 78),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2078 u100 100),Z5777,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3211,Z7056,Z3211,Z3211⟩⟩,⟨⟨Z651,Z4546,Z651,Z651⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5349,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2415,Z6581,Z2415,Z2415⟩,⟨Z3441,Z7153,Z3441,Z3441⟩⟩,⟨⟨(R u84 Z892 84),Z4816,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),Z5493,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u52 52),(R Z6793 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3647,(R Z7267 u75 75),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R Z7275 u75 75),(R u1 Z6 1)⟩,⟨(R u84 Z904 84),Z4828,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1718,Z5501,Z1718,Z1718⟩,⟨(R u116 Z2646 116),(R Z6798 u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3859,Z7469,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z4951 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1931,(R Z5655 u100 100),Z1931,Z1931⟩,⟨Z2872,Z6898,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4084 u14 14) u78 78),Z7661,(R u1 Z401 1)⟩,⟨Z1328,(R (R Z5048 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2083,Z5782,Z2083,Z2083⟩,⟨(R (R Z3235 u61 61) u64 64),Z7063,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4642,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1554,(R Z5356 u100 100),Z1554,Z1554⟩,⟨(R u107 Z2428 107),(R (R Z6714 u68 68) u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3469,Z7162,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3712,(R Z7333 u28 28),(R u65 Z26 65)⟩,⟨Z969,Z4849,Z969,Z969⟩,⟨Z1755,Z5536,Z1755,Z1755⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z6829 u28 28) u68 68),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3881,(R Z7524 u28 28),(R u7 Z306 7)⟩,⟨Z1191,(R (R Z4978 u14 14) u78 78),Z1191,Z1191⟩,⟨(R u7 Z1986 7),(R Z5685 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6935,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z470,(R Z4205 u100 100),Z7709,Z470⟩,⟨(R Z1388 u75 75),Z5228,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5845,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3323,(R Z7085 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z765,Z4716,Z765,Z765⟩,⟨Z1589,Z5398,Z1589,Z1589⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z6733 u68 68),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3517,(R Z7193 u75 75),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R Z7401 u28 28),(R u1 Z42 1)⟩,⟨Z1044,Z4889,Z1044,Z1044⟩,⟨(R Z1791 u43 43),Z5586,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6849 u68 68),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z3982,Z7572,(R u71 Z326 71)⟩,⟨(R u84 Z1227 84),(R (R (R Z5000 u14 14) u78 78) u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2022 71),(R Z5704 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6993 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z517 u43 43),Z4364,(R Z7753 u28 28),(R Z517 u43 43)⟩,⟨Z1432,Z5270,Z1432,Z1432⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5866,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3357,(R Z7108 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4747 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5425,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2538 121),(R (R Z6752 u68 68) u75 75),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,(R Z7220 u75 75),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,Z7439,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R (R Z4934 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1895,Z5625,Z1895,Z1895⟩,⟨Z2848,(R Z6873 u68 68),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4055 u14 14) u78 78),Z7609,(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R (R Z5031 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2053,Z5745,Z2053,Z2053⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7041 u75 75),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z618,(R Z4473 u100 100),Z7800,Z618⟩,⟨(R u94 Z1478 94),Z5312,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2332,Z6313,Z2332,Z2332⟩,⟨Z3415,(R Z7134 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z856 65),Z4797,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1668 1),Z5462,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2590 116),(R Z6780 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3616,(R (R Z7250 u28 28) u75 75),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3668,(R Z7284 u75 75),(R u1 Z13 1)⟩,⟨Z917,Z4833,Z917,Z917⟩,⟨Z1726,(R Z5509 u100 100),Z1726,Z1726⟩,⟨Z2652,(R Z6807 u68 68),Z2652,Z2652⟩⟩,⟨⟨Z270,Z3863,Z7478,Z270⟩,⟨(R u71 Z1158 71),(R (R Z4958 u14 14) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1951,(R Z5660 u100 100),Z1951,Z1951⟩,⟨Z2876,(R Z6904 u75 75),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4098 u14 14) u78 78),Z7675,(R u65 Z422 65)⟩,⟨Z1353,(R (R Z5052 u14 14) u78 78),Z1353,Z1353⟩,⟨(R u57 Z2100 57),Z5786,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3257,Z7070,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z722 7),Z4662,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1563,(R Z5361 u100 100),Z1563,Z1563⟩,⟨(R u107 Z2434 107),(R Z6718 u68 68),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3475,(R Z7174 u75 75),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R Z7355 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z1001 84),Z4857,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1759 u100 100),Z5549,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6833 u68 68),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z312 7),Z3885,Z7531,(R u7 Z312 7)⟩,⟨(R Z1203 u20 20),(R (R Z4985 u14 14) u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1993 7),(R Z5690 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z6940,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z482,Z4238,(R Z7734 u28 28),Z482⟩,⟨(R Z1392 u75 75),Z5244,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u108 Z2164 108),Z5852,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3327,Z7090,Z3327,Z3327⟩⟩,⟨⟨Z778,(R (R Z4734 u14 14) u78 78),Z778,Z778⟩,⟨Z1597,Z5406,Z1597,Z1597⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6738 u28 28) u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3524,(R Z7197 u75 75),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,Z7406,(R u65 Z66 65)⟩,⟨Z1062,Z4899,Z1062,Z1062⟩,⟨(R Z1814 u100 100),(R Z5595 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2826,(R Z6855 u68 68),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z330 71),Z4006,Z7582,(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),(R (R Z5008 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2035,Z5711,Z2035,Z2035⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6998 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z547,Z4396,(R Z7762 u28 28),Z547⟩,⟨(R u84 Z1438 84),Z5276,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5872,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3375,Z7113,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),(R Z4772 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u94 Z1635 94),Z5433,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u121 Z2547 121),(R (R Z6757 u68 68) u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,(R Z7227 u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3827,(R Z7447 u28 28),(R Z162 u20 20)⟩,⟨Z1108,(R (R Z4938 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1902,Z5632,Z1902,Z1902⟩,⟨Z2853,Z6885,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4059 u14 14) u78 78),Z7618,(R u71 Z363 71)⟩,⟨Z1296,(R (R Z5036 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2059,Z5763,Z2059,Z2059⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7046 u75 75),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z625,(R Z4486 u100 100),Z625,Z625⟩,⟨Z1485,(R Z5328 u100 100),Z1485,Z1485⟩,⟨(R (R Z2345 u110 110) u125 125),Z6425,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3424,Z7140,Z3424,Z3424⟩⟩,⟨⟨Z873,(R Z4801 u100 100),Z873,Z873⟩,⟨(R u65 Z1689 65),Z5472,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z6784 u68 68),Z2613,Z2613⟩,⟨Z3620,(R (R Z7256 u28 28) u75 75),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R Z7297 u28 28),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R Z4839 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1732,Z5519,Z1732,Z1732⟩,⟨Z2658,(R Z6811 u68 68),Z2658,Z2658⟩⟩,⟨⟨(R Z294 u78 78),Z3873,Z7495,(R Z294 u78 78)⟩,⟨(R u71 Z1167 71),(R (R Z4965 u14 14) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5667 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6910 u75 75),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4111 u14 14) u78 78),(R Z7690 u28 28),Z440⟩,⟨(R Z1363 u28 28),(R (R Z5056 u14 14) u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2119 121),Z5826,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7075,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),Z4682,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1578,Z5374,Z1578,Z1578⟩,⟨(R u107 Z2439 107),(R Z6723 u68 68),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3493,(R Z7182 u75 75),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3753,Z7364,(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4865,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1764 u100 100),Z5567,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6839 u28 28) u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3927 u100 100),Z7546,(R u7 Z317 7)⟩,⟨(R u84 Z1209 84),(R (R Z4990 u14 14) u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2007 71),(R Z5695 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),(R Z6961 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z489 u78 78),Z4306,(R Z7741 u28 28),(R Z489 u78 78)⟩,⟨Z1424,(R Z5250 u100 100),Z1424,Z1424⟩,⟨(R (R Z2187 u110 110) u122 122),Z5856,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3335,(R Z7097 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z783,(R (R Z4738 u14 14) u78 78),Z783,Z783⟩,⟨Z1602,Z5413,Z1602,Z1602⟩,⟨(R u108 Z2498 108),(R Z6742 u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3547,(R Z7204 u75 75),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,Z7416,(R u65 Z70 65)⟩,⟨Z1074,(R (R Z4924 u14 14) u78 78),Z1074,Z1074⟩,⟨Z1831,Z5606,Z1831,Z1831⟩,⟨Z2831,(R Z6860 u68 68),Z2831,Z2831⟩⟩,⟨⟨Z334,Z4026,(R Z7591 u28 28),Z334⟩,⟨(R u57 Z1251 57),(R (R Z5015 u14 14) u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2042,Z5715,Z2042,Z2042⟩,⟨(R u57 Z3022 57),Z7010,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4416,Z7771,(R (R Z572 u28 28) u44 44)⟩,⟨Z1461,Z5292,Z1461,Z1461⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z6001 u68 68),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3382,Z7122,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z827 1),(R Z4787 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u94 Z1643 94),Z5441,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2556,(R (R Z6763 u68 68) u75 75),Z2556,Z2556⟩,⟨Z3596,(R Z7233 u75 75),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3831,Z7454,(R Z166 u20 20)⟩,⟨(R u94 Z1119 94),(R (R Z4942 u14 14) u78 78),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1919,Z5640,Z1919,Z1919⟩,⟨Z2858,Z6889,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4068 u14 14) u78 78),(R Z7645 u28 28),(R u71 Z370 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5040 u14 14) u78 78),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2072,Z5772,Z2072,Z2072⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7052 u75 75),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4506 u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5344,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2403,Z6497,Z2403,Z2403⟩,⟨Z3430,Z7149,Z3430,Z3430⟩⟩,⟨⟨(R Z885 u20 20),Z4812,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1698 65),Z5489,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z6788 u68 68),Z2632,Z2632⟩,⟨Z3642,(R Z7262 u75 75),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,Z7302,(R u65 Z21 65)⟩,⟨(R u84 Z945 84),(R Z4844 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1738,(R Z5526 u100 100),Z1738,Z1738⟩,⟨(R u116 Z2694 116),(R Z6818 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z298 u78 78),Z3877,(R Z7512 u28 28),(R Z298 u78 78)⟩,⟨(R u71 Z1174 71),(R (R Z4971 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5671 u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u116 Z2910 116),Z6920,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4115 u14 14) u78 78),Z7698,(R Z461 u14 14)⟩,⟨Z1372,Z5209,Z1372,Z1372⟩,⟨(R u121 Z2126 121),Z5838,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,Z7081,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z751 71),Z4698,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1584,Z5381,Z1584,Z1584⟩,⟨Z2451,(R Z6728 u68 68),Z2451,Z2451⟩,⟨Z3501,(R Z7189 u75 75),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,Z7385,(R u1 Z38 1)⟩,⟨Z1023,Z4878,Z1023,Z1023⟩,⟨Z1771,Z5576,Z1771,Z1771⟩,⟨Z2758,(R (R Z6843 u28 28) u68 68),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3973 u14 14) u78 78),Z7554,(R u71 Z321 71)⟩,⟨Z1222,(R (R (R Z4996 u14 14) u78 78) u100 100),Z1222,Z1222⟩,⟨(R u71 Z2016 71),(R Z5700 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z6976,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z496,(R Z4322 u100 100),(R Z7747 u28 28),Z496⟩,⟨(R u84 Z1428 84),Z5258,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5860,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3351,Z7102,Z3351,Z3351⟩⟩,⟨⟨Z804,(R (R Z4743 u14 14) u78 78),Z804,Z804⟩,⟨Z1606,Z5418,Z1606,Z1606⟩,⟨(R u57 Z2512 57),(R (R Z6748 u68 68) u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,(R Z7210 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3803,Z7428,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z4930 u14 14) u78 78),Z1079,Z1079⟩,⟨Z1874,Z5612,Z1874,Z1874⟩,⟨Z2836,(R Z6866 u68 68),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z338 7),Z4038,Z7599,(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),(R (R Z5019 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2048,Z5738,Z2048,Z2048⟩,⟨(R u121 Z3045 121),Z7026,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u108 Z591 108),Z4464,Z7782,(R u108 Z591 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5301,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6141,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3388,(R Z7129 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z849 65),Z4792,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1657 u128 128),(R Z5451 u100 100),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6772 u68 68),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3611,(R Z7242 u75 75),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3839,Z7463,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z4947 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1923,Z5646,Z1923,Z1923⟩,⟨Z2863,Z6893,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4078 u14 14) u78 78),Z7652,(R u1 Z392 1)⟩,⟨(R u94 Z1320 94),(R (R Z5044 u14 14) u78 78),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2079 u100 100),Z5778,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3231,Z7057,Z3231,Z3231⟩⟩,⟨⟨Z705,Z4548,Z705,Z705⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5350,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R Z2423 u43 43),Z6597,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3443,Z7155,Z3443,Z3443⟩⟩,⟨⟨(R u84 Z894 84),Z4820,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),Z5494,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2640 116),(R Z6794 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3649,(R Z7269 u75 75),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36128 ok36128)
