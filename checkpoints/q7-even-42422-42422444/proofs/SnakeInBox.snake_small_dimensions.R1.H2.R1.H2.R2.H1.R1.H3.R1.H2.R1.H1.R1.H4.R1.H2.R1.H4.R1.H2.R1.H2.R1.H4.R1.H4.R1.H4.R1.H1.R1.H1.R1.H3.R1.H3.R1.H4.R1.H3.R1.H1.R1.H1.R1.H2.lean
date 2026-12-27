import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s27779 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 774702707851493400) (lf 155653) (lf 155653)) (node (lf 864779649745617040) (lf 126454307012694) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691389105) (lf 8781541966586139164680) (lf 106115691389105) (lf 106115691389105)) (lf 140203907735787)) (node (node (lf 106507) (lf 900819990092513334) (lf 106507) (lf 106507)) (node (lf 12416589961) (lf 136351522422836) (lf 12416589961) (lf 12416589961)) (node (lf 13490512009) (lf 90170020102166) (lf 13490512009) (lf 13490512009)) (lf 16712130791)) (node (node (lf 12013707411) (lf 126458468032614) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672337) (lf 1117012567241195584) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641470535) (lf 8191246172719034187814) (lf 52232641470535) (lf 52232641470535)) (lf 3162383)) (node (node (lf 12416458905) (lf 126454038577176) (lf 12416458905) (lf 12416458905)) (node (lf 135802505322647) (lf 1144040757645852758) (lf 135802505322647) (lf 135802505322647)) (lf 129757741613220) (lf 3293511))) (node (node (node (lf 1204363) (lf 1143997877564981272) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 1144050655263965304) (lf 1351717) (lf 1351717)) (node (lf 5570617411) (lf 7674539165976971395084) (lf 5570617411) (lf 5570617411)) (lf 9372026984762366017710)) (node (node (lf 774698310208405636) (lf 119859653435456) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15772016811) (lf 9371810780636921724982) (lf 15772016811) (lf 15772016811)) (node (lf 8634058124478159274122) (lf 107762206408726) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2097388)) (node (node (lf 99516339658901) (lf 1117019160485757030) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460881) (lf 128656283091016) (lf 12953460881) (lf 12953460881)) (node (lf 120410684874907) (lf 114361021104176) (lf 120410684874907) (lf 120410684874907)) (lf 3490073)) (node (node (lf 88521223397517) (lf 9371972893730832941080) (lf 88521223397517) (lf 88521223397517)) (node (lf 136901614297241) (lf 9150666049822886068324) (lf 136901614297241) (lf 136901614297241)) (lf 1108016365720846534) (lf 3506533))) (node (node (node (lf 9463472261) (lf 131951865421936) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 136350985551916) (lf 15369347237) (lf 15369347237)) (node (lf 15369576645) (lf 7453376395475658784780) (lf 15369576645) (lf 15369576645)) (lf 141303419117745)) (node (node (lf 1433759) (lf 1106006) (lf 1433759) (lf 1433759)) (node (lf 130303739125901) (lf 1026940574022533174) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 8191102054232423186464) (lf 14966972619) (lf 14966972619)) (lf 1153061708850118878)) (node (node (lf 84022336846697872777953286) (lf 1035913686403563544) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 15301640278) (lf 12282388627) (lf 12282388627)) (node (lf 6376005665) (lf 999913478834339920) (lf 6376005665) (lf 6376005665)) (lf 3309867)) (node (node (lf 6375596055) (lf 12080873524) (lf 6375596055) (lf 6375596055)) (node (lf 12752076954) (lf 828744803935240200) (lf 12752076954) (lf 12752076954)) (lf 130307900334283) (lf 3457393))) (node (node (node (lf 1122439) (lf 864790093561856052) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 7379517383576880857140) (lf 15503515811) (lf 15503515811)) (node (lf 927851487757353094) (lf 828755799856988180) (lf 927851487757353094) (lf 927851487757353094)) (lf 1859795)) (node (node (lf 10805715085) (lf 16644104312) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 981894682815037504) (lf 7449600047) (lf 7449600047)) (node (lf 131955422773392) (lf 111061412429856) (lf 131955422773392) (lf 131955422773392)) (lf 3293443)) (node (node (lf 1261021641035644936) (lf 8633895965198249279512) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 99517749035156) (lf 128658296356966) (lf 99517749035156) (lf 99517749035156)) (node (lf 15772442787) (lf 114362497499206) (lf 15772442787) (lf 15772442787)) (lf 3522871)) (node (node (lf 4362346527) (lf 1053947876390813760) (lf 4362346527) (lf 4362346527)) (node (lf 17114341567) (lf 96766150443016) (lf 17114341567) (lf 17114341567)) (lf 15906676909) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 900803497418096664) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 136354072854648) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744801) (lf 122054918258696) (lf 141300197744801) (lf 141300197744801)) (lf 132507192058063)) (node (node (lf 1155211) (lf 100061329932299) (lf 1155211) (lf 1155211)) (node (lf 101166211170440) (lf 1144013269855027252) (lf 101166211170440) (lf 101166211170440)) (node (lf 14027399305) (lf 828755799991205910) (lf 14027399305) (lf 14027399305)) (lf 16577781943)) (node (node (lf 14161207443) (lf 131956026171504) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 9371972915721065496640) (lf 11879702701) (lf 11879702701)) (node (lf 65426780905495) (lf 130853024677926) (lf 65426780905495) (lf 65426780905495)) (lf 3293455)) (node (node (lf 1270031589404983306) (lf 139648178307096) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 9076653869361651925142) (lf 1080989269525135460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 56631493189671) (lf 3490121))) (node (node (node (lf 1597587) (lf 105563586355264) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 7379517379178834346028) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 8781388846397831544844) (lf 15235326147) (lf 15235326147)) (lf 9372022478413690945710)) (node (node (lf 81605370723245044590002182) (lf 1116998269764829248) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 14631223350) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 7674755344256643710998) (lf 6376005711) (lf 6376005711)) (lf 1720444884563640382)) (node (node (lf 12147957909) (lf 1144046255808168048) (lf 12147957909) (lf 12147957909)) (node (lf 8855301943827497320592) (lf 119860189904968) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 120410617757850) (lf 891817192172601406) (lf 120410617757850) (lf 120410617757850)) (lf 3490079)) (node (node (lf 87971467575444) (lf 8855491081263790243864) (lf 87971467575444) (lf 87971467575444)) (node (lf 12416622745) (lf 9150666050922397696102) (lf 12416622745) (lf 12416622745)) (lf 1108016365720617126) (lf 3424615))) (node (node (node (lf 10000375941) (lf 900814492534374444) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 1053936877918928940) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026930679425286276) (lf 111060070252556) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9445818464107209818288)) (node (node (lf 1187857) (lf 1785867) (lf 1187857) (lf 1187857)) (node (lf 1062946280693907620) (lf 1117012566570106934) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040845519) (lf 855785095008075808) (lf 16040845519) (lf 16040845519)) (lf 1148553160883421374)) (node (node (lf 100615985488019) (lf 1144000077460652056) (lf 100615985488019) (lf 100615985488019)) (node (lf 29140480991253) (lf 16643981398) (lf 29140480991253) (lf 29140480991253)) (node (lf 6913040483) (lf 1071978769453793374) (lf 6913040483) (lf 6913040483)) (lf 3457325)) (node (node (lf 10805829783) (lf 12215091254) (lf 10805829783) (lf 10805829783)) (node (lf 35738356211759) (lf 7305604282303086018568) (lf 35738356211759) (lf 35738356211759)) (lf 131407411765419) (lf 3391859))) (node (node (node (lf 1122313) (lf 12080701492) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 8412535051706494795828) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035941177349128326) (lf 936849887495585812) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2023543)) (node (node (lf 11879456905) (lf 17046790270) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 125357211287616) (lf 16040468655) (lf 16040468655)) (node (lf 5839151171) (lf 93469494558756) (lf 5839151171) (lf 5839151171)) (lf 3514795)) (node (node (lf 84122774184073) (lf 8633941001194523066392) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307581975) (lf 139653681234026) (lf 34638307581975) (lf 34638307581975)) (node (lf 195719848542276) (lf 8781650092559614853200) (lf 195719848542276) (lf 195719848542276)) (lf 3350935)) (node (node (lf 4362346513) (lf 13423050824) (lf 4362346513) (lf 4362346513)) (node (lf 12819292335) (lf 936849886690279432) (lf 12819292335) (lf 12819292335)) (lf 69826572574827) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 83571944112152) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 1080989265364385892) (lf 12013838499) (lf 12013838499)) (node (lf 869299194036617376) (lf 828744804203675660) (lf 869299194036617376) (lf 869299194036617376)) (lf 140203773485287)) (node (node (lf 1155085) (lf 1080963973643681803) (lf 1155085) (lf 1155085)) (node (lf 10994466657705893576714) (lf 1144034164200161332) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410416439491) (lf 882806692101259286) (lf 120410416439491) (lf 120410416439491)) (lf 25233924214)) (node (node (lf 1220629) (lf 136354072715384) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 8855491103254022799424) (lf 16174686383) (lf 16174686383)) (node (lf 12618104422856248573974) (lf 108863060230186) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3277077)) (node (node (lf 10537361555) (lf 1080947480969527320) (lf 10537361555) (lf 10537361555)) (node (lf 106115288719541) (lf 1117021365079048298) (lf 106115288719541) (lf 106115288719541)) (lf 13208400238163494748198) (lf 3490135))) (node (node (node (lf 1409359877) (lf 1277963) (lf 1409359877) (lf 1409359877)) (node (lf 11611185315) (lf 981890283426283564) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 93467883945996) (lf 14161633475) (lf 14161633475)) (lf 202317723713584)) (node (node (lf 1433745) (lf 13422362635) (lf 1433745) (lf 1433745)) (node (lf 1351106279510458404) (lf 131953610063926) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989319) (lf 8191075029336124031002) (lf 6375989319) (lf 6375989319)) (lf 141304358953183)) (node (node (lf 12147925125) (lf 774704908015599640) (lf 12147925125) (lf 12147925125)) (node (lf 3557187603) (lf 8855473093253559795784) (lf 3557187603) (lf 3557187603)) (node (lf 140202699612319) (lf 936856486981271620) (lf 140202699612319) (lf 140202699612319)) (lf 3162407)) (node (node (lf 1302559) (lf 864785696924631084) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 9372063010803357253738) (lf 16711688377) (lf 16711688377)) (lf 1630363545429098570) (lf 3391851))) (node (node (node (lf 13221666949) (lf 1026915279751708679) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 1035947772606201900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687883331) (lf 828744804740546580) (lf 56630687883331) (lf 56630687883331)) (lf 974899)) (node (node (lf 5435957261) (lf 15301640203) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 9150620988537844842550) (lf 3288719403) (lf 3288719403)) (node (lf 7583965263) (lf 12349341728) (lf 7583965263) (lf 7583965263)) (lf 17249018097)) (node (node (lf 819742003801809030) (lf 8633850929201975492632) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1387137825643986964) (lf 16107913328) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15504023779) (lf 108864402407486) (lf 15504023779) (lf 15504023779)) (lf 3375413)) (node (node (lf 12819095707) (lf 1080963976596946998) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956063) (lf 87970057289736) (lf 69823350956063) (lf 69823350956063)) (lf 1071986469458493610) (lf 3375481))) (node (node (node (lf 9731907717) (lf 119858848129076) (lf 9731907717) (lf 9731907717)) (node (lf 12416508069) (lf 981890283963154484) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453641) (lf 108861583835156) (lf 44535120453641) (lf 44535120453641)) (lf 8121147447)) (node (node (lf 14027202705) (lf 131950455947350) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 136352327729216) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 107763145932836) (lf 1728659) (lf 1728659)) (lf 3211529)) (node (node (lf 10805780631) (lf 981894680130682904) (lf 10805780631) (lf 10805780631)) (node (lf 101717107957927) (lf 125358956118102) (lf 101717107957927) (lf 101717107957927)) (lf 195719848296484) (lf 3473729)) (node (node (lf 88521223381137) (lf 1786012) (lf 88521223381137) (lf 88521223381137)) (node (lf 17114325151) (lf 7305766411889671651336) (lf 17114325151) (lf 17114325151)) (lf 69826438324327) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 1053925884748972056) (lf 1138823) (lf 1138823)) (node (lf 15235080355) (lf 1144040759659315302) (lf 15235080355) (lf 15235080355)) (node (lf 1153027619828400288) (lf 6272586616372495335436) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 140203773485231)) (node (node (lf 95118293082253) (lf 12886007872) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611234467) (lf 864791189785149494) (lf 11611234467) (lf 11611234467)) (node (lf 981897982089117834) (lf 12349259798) (lf 981897982089117834) (lf 981897982089117834)) (lf 16712130745)) (node (node (lf 99516339626131) (lf 1080989263955099748) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686381) (lf 13422477384) (lf 16174686381) (lf 16174686381)) (node (lf 16711753881) (lf 8191210149419573297200) (lf 16711753881) (lf 16711753881)) (lf 3277079)) (node (node (lf 14698143899) (lf 1144034162321113112) (lf 14698143899) (lf 14698143899)) (node (lf 106115288719513) (lf 9150621013826612281444) (lf 106115288719513) (lf 106115288719513)) (lf 135805726941383) (lf 3375461))) (node (node (node (lf 2483134469) (lf 125354795655268) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 9150485875051465343020) (lf 125905692565667) (lf 125905692565667)) (node (lf 1459205866317692932) (lf 12349177868) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 132507192107185)) (node (node (lf 1695883) (lf 1035937874518523976) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 1035927976699150390) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 107762474844186) (lf 14027448519) (lf 14027448519)) (lf 141304358756543)) (node (node (lf 30238650343447) (lf 900805697582202904) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170915) (lf 9371999941716876279880) (lf 12148170915) (lf 12148170915)) (node (lf 1144036915530023070) (lf 936857586492899398) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3326247)) (node (node (lf 2080595991) (lf 1053936881274535980) (lf 2080595991) (lf 2080595991)) (node (lf 12819259547) (lf 828743704423596040) (lf 12819259547) (lf 12819259547)) (lf 13355938164155175485482) (lf 3342703))) (node (node (node (lf 73735) (lf 1080958476085460999) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 1144034163663290412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113812943986883) (lf 8191075026037589147668) (lf 113812943986883) (lf 113812943986883)) (lf 1666396739890462770)) (node (node (lf 3288604689) (lf 15704342539) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 9150666024534118629430) (lf 3154468903) (lf 3154468903)) (node (lf 132505178546321) (lf 8191237162221244547104) (lf 132505178546321) (lf 132505178546321)) (lf 3162371)) (node (node (lf 13745439023113) (lf 98966247473176) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973625493) (lf 128658162139236) (lf 101716973625493) (lf 101716973625493)) (node (lf 15772475619) (lf 111063828348996) (lf 15772475619) (lf 15772475619)) (lf 3522869)) (node (node (lf 14966841503) (lf 105563585953856) (lf 14966841503) (lf 14966841503)) (node (lf 11732696719620923834398) (lf 8191102041038283653128) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 15906726117) (lf 3473785))) (node (node (node (lf 13490069641) (lf 1080962874132037643) (lf 13490069641) (lf 13490069641)) (node (lf 12416508041) (lf 125356405981236) (lf 12416508041) (lf 12416508041)) (node (lf 1477224663142154248) (lf 828750302432985110) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 7986798679)) (node (node (lf 1812127763) (lf 125358956118023) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 1026940574693621824) (lf 1450033) (lf 1450033)) (node (lf 1728661) (lf 93469628776486) (lf 1728661) (lf 1728661)) (lf 3178765)) (node (node (lf 10268876937) (lf 9371846792941266337816) (lf 10268876937) (lf 10268876937)) (node (lf 135802102669479) (lf 136354072559702) (lf 135802102669479) (lf 135802102669479)) (lf 129757741859012) (lf 3162439)) (node (node (lf 7084274890716363292816) (lf 16107405424) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1581121) (lf 7453376393276635529224) (lf 1581121) (lf 1581121)) (lf 69826438291503) (lf 126452897726475))))) (node (node (node (node (node (lf 286725) (lf 810731504870522904) (lf 286725) (lf 286725)) (node (lf 864779649611399312) (lf 128653330301014) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 106115691389089) (lf 111059801817096) (lf 106115691389089) (lf 106115691389089)) (lf 132507192090831)) (node (node (lf 221195) (lf 12214919222) (lf 221195) (lf 221195)) (node (lf 828759099600830600) (lf 139650057355316) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027399365) (lf 828753600967917590) (lf 14027399365) (lf 14027399365)) (lf 16712130743)) (node (node (lf 14161191059) (lf 128657491288170) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446929) (lf 8634103152771341254720) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641470487) (lf 108862791794726) (lf 52232641470487) (lf 52232641470487)) (lf 3211535)) (node (node (lf 12416393353) (lf 128653061865496) (lf 12416393353) (lf 12416393353)) (node (lf 135801968320663) (lf 1080992560946430038) (lf 135801968320663) (lf 135801968320663)) (lf 1892455) (lf 3342663))) (node (node (node (lf 1335435) (lf 94568469331979) (lf 1335435) (lf 1335435)) (node (lf 29140078338083) (lf 7379508371979579588652) (lf 29140078338083) (lf 29140078338083)) (node (lf 13356277955) (lf 7453205258689818394636) (lf 13356277955) (lf 13356277955)) (lf 8855513644349823500462)) (node (node (lf 774704907479523466) (lf 119859653468224) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 15771984035) (lf 109963377180726) (lf 15771984035) (lf 15771984035)) (node (lf 1695823) (lf 7674737329858134196246) (lf 1695823) (lf 1695823)) (lf 2089087)) (node (node (lf 10537345173) (lf 1144040758250029158) (lf 10537345173) (lf 10537345173)) (node (lf 16174817457) (lf 131954818023496) (lf 16174817457) (lf 16174817457)) (node (lf 122060489244874) (lf 122057602613296) (lf 122060489244874) (lf 122060489244874)) (lf 3195163)) (node (node (lf 86322065875085) (lf 8634112137980363456536) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526453) (lf 9372026978707803340900) (lf 12953526453) (lf 12953526453)) (lf 1108016365720846502) (lf 3539301))) (node (node (node (lf 10000343173) (lf 136349911933048) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 139649520484396) (lf 12148056197) (lf 12148056197)) (node (lf 13490495621) (lf 7674737324360576057356) (lf 13490495621) (lf 13490495621)) (lf 1153054011731837136)) (node (node (lf 1695903) (lf 704523) (lf 1695903) (lf 1695903)) (node (lf 130304007577741) (lf 1035947773277290550) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 91270202834976) (lf 16040714443) (lf 16040714443)) (lf 1153061708850118846)) (node (node (lf 84023517438318590189256710) (lf 1053928084913078296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466531) (lf 15435874390) (lf 1466531) (lf 1466531)) (node (lf 663585) (lf 13960151120) (lf 663585) (lf 663585)) (lf 3375405)) (node (node (lf 6375858207) (lf 119858848301108) (lf 6375858207) (lf 6375858207)) (node (lf 11946770586) (lf 7305586267904576503816) (lf 11946770586) (lf 11946770586)) (lf 130307900137643) (lf 3482023))) (node (node (node (lf 1237127) (lf 900818890580885556) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 100067638165556) (lf 12282355879) (lf 12282355879)) (node (lf 8486430125394151096454) (lf 96766955749396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1859763)) (node (node (lf 11879456909) (lf 16643981323) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 9150485886046581620800) (lf 11879702699) (lf 11879702699)) (node (lf 1080978823360086160) (lf 114359947362336) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3318163)) (node (node (lf 1261025489527685128) (lf 9371765728147973521432) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 101167217803412) (lf 136354877866086) (lf 101167217803412) (lf 101167217803412)) (node (lf 8634112179769926238370) (lf 122059079008326) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244351)) (node (node (lf 35736342700049) (lf 1080969474155085888) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691372703) (lf 855785093397463048) (lf 106115691372703) (lf 106115691372703)) (lf 1080994218402152620) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 10201653272) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 139652607737982) (lf 3422871587) (lf 3422871587)) (node (lf 106115288670369) (lf 8781650052977196253192) (lf 106115288670369) (lf 106115288670369)) (lf 132507192058031)) (node (node (lf 1269899) (lf 119858982346806) (lf 1269899) (lf 1269899)) (node (lf 101166882275464) (lf 1026940573888315444) (lf 101166882275464) (lf 101166882275464)) (node (lf 936859236700815496) (lf 7674611229068567592982) (lf 936859236700815496) (lf 936859236700815496)) (lf 1144050661371723958)) (node (node (lf 12013756563) (lf 131956025982987) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 8855473088855513284672) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672326) (lf 96768432144426) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326223)) (node (node (lf 87421711769747) (lf 119856968679448) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076626847213796245654) (lf 1117018066544164964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 61029808136231) (lf 3195211))) (node (node (node (lf 1597603) (lf 109961632866376) (lf 1597603) (lf 1597603)) (node (lf 55528894275589) (lf 981884785868062764) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624729795) (lf 7453232280287582666764) (lf 13624729795) (lf 13624729795)) (lf 1974385)) (node (node (lf 1187979) (lf 1116998268757737483) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 125356540198966) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 114359276273686) (lf 7449747535) (lf 7449747535)) (lf 1720444884563509310)) (node (node (lf 99516339626117) (lf 1144050653250650119) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 1117012567778066504) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 999903583229689918) (lf 1826911) (lf 1826911)) (lf 3244321)) (node (node (lf 87971467575436) (lf 9150638986443679940632) (lf 87971467575436) (lf 87971467575436)) (node (lf 16711622837) (lf 9372026979807314968678) (lf 16711622837) (lf 16711622837)) (lf 9076870067985174806694) (lf 3457383))) (node (node (node (lf 11074117765) (lf 11543085067) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 1080958476085805100) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 8781559983183671934988) (lf 1630279) (lf 1630279)) (lf 1153054011731607728)) (node (node (lf 1140957193) (lf 1785995) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693907596) (lf 8634103147273783115830) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8781650092566125297862) (lf 891813892027105312) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17249067257)) (node (node (lf 6715326495144419672198) (lf 94568200896536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1387137825643986964) (lf 15302606948) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7181475939) (lf 15973417070) (lf 7181475939) (lf 7181475939)) (lf 3178801)) (node (node (lf 12819112095) (lf 1026920781068402742) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211743) (lf 828750301493461000) (lf 35738356211743) (lf 35738356211743)) (lf 129207851638955) (lf 3424627))) (node (node (node (lf 9739988966106397196292) (lf 12080021515) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 9371765743541136310324) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 999900282278887444) (lf 1646665) (lf 1646665)) (lf 8523817079)) (node (node (lf 14026940553) (lf 14630838358) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 126456722931776) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 96768029491236) (lf 5839151123) (lf 5839151123)) (lf 3547567)) (node (node (lf 101715094462613) (lf 8855301930079440338968) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512784544503578662) (lf 136355548954736) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 195719848542244) (lf 130855843250256) (lf 195719848542244) (lf 195719848542244)) (lf 3375425)) (node (node (lf 10625612834976808763408) (lf 119860190478408) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12819292319) (lf 999900281473581064) (lf 12819292319) (lf 12819292319)) (lf 62129856929871) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 119856969080856) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 1117018062383415396) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231119024) (lf 7453160222693544607756) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 131407411994831)) (node (node (lf 9887652990688889487364) (lf 1116992772206690358) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90068884478223274941366282) (lf 8486529193584326639668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509461699) (lf 891813891356016662) (lf 129206509461699) (lf 129206509461699)) (lf 25233924214)) (node (node (lf 29138736029715) (lf 139652607565950) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607919) (lf 9150639008433912496192) (lf 132504104607919) (lf 132504104607919)) (node (lf 2040009) (lf 111062083518506) (lf 2040009) (lf 2040009)) (lf 3162391)) (node (node (lf 120407060603027) (lf 1116976278525362200) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 1117024663613931632) (lf 12416639157) (lf 12416639157)) (lf 131407143526599) (lf 3318163))) (node (node (node (lf 2483101701) (lf 1278091) (lf 2483101701) (lf 2483101701)) (node (lf 12148056227) (lf 8412580083304722071596) (lf 12148056227) (lf 12148056227)) (node (lf 15235375299) (lf 96766418878476) (lf 15235375299) (lf 15235375299)) (lf 1657386792661942320)) (node (node (lf 1695889) (lf 109960223178824) (lf 1695889) (lf 1695889)) (node (lf 1351106279510458380) (lf 136351656640566) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731143) (lf 7453250302382673575962) (lf 7449731143) (lf 7449731143)) (lf 141304358953151)) (node (node (lf 6641530511650192507012) (lf 810733705034629144) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691405331) (lf 9371981927318366765128) (lf 3691405331) (lf 3691405331)) (node (lf 139652943790286) (lf 999906881764573252) (lf 139652943790286) (lf 139652943790286)) (lf 3211559)) (node (node (lf 2214846491) (lf 900814493943660588) (lf 2214846491) (lf 2214846491)) (node (lf 16711622809) (lf 9372063014101892137072) (lf 16711622809) (lf 16711622809)) (lf 1630363545429098538) (lf 3441003))) (node (node (node (lf 13221798021) (lf 1026915282100977708) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 1053962171115716652) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 8191029990041315360788) (lf 56630687948871) (lf 56630687948871)) (lf 811091)) (node (node (lf 2214731785) (lf 15301959780) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 9371981917422762115126) (lf 3288719399) (lf 3288719399)) (node (lf 7583965257) (lf 1071957877122252832) (lf 7583965257) (lf 7583965257)) (lf 17249018049)) (node (node (lf 819742003734659206) (lf 8855211858086892765208) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 169328347742228) (lf 16644784248) (lf 169328347742228) (lf 169328347742228)) (node (lf 15772459235) (lf 114361960628286) (lf 15772459235) (lf 15772459235)) (lf 3391797)) (node (node (lf 14966579355) (lf 1116992773615976502) (lf 14966579355) (lf 14966579355)) (node (lf 69823216672815) (lf 90169080578056) (lf 69823216672815) (lf 69823216672815)) (lf 1062978719843958954) (lf 3408249))) (node (node (node (lf 10268778629) (lf 119858848161844) (lf 10268778629) (lf 10268778629)) (node (lf 11208532105) (lf 109963242962996) (lf 11208532105) (lf 11208532105)) (node (lf 44535120437257) (lf 114359142055956) (lf 44535120437257) (lf 44535120437257)) (lf 8523800679)) (node (node (lf 7674638256168252833928) (lf 136348502523990) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 139650862661696) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 8191246171619522560036) (lf 14698569923) (lf 14698569923)) (lf 3227913)) (node (node (lf 12416393367) (lf 8412616101106624823320) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091751) (lf 126458467762262) (lf 105015777091751) (lf 105015777091751)) (lf 130307497681093) (lf 3522881)) (node (node (lf 106113677893785) (lf 15302099044) (lf 106113677893785) (lf 106113677893785)) (node (lf 140200551833775) (lf 8191210127429340741640) (lf 140200551833775) (lf 140200551833775)) (lf 61030076833871) (lf 109960223064075)))) (node (node (node (node (lf 1204359) (lf 1080947482513244184) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 1117021360918298730) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 7231817308207136849932) (lf 1597507) (lf 1597507)) (lf 140203773452495)) (node (node (lf 95118293049477) (lf 12885426187) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204227498147) (lf 981890284097372214) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053955576127045770) (lf 1071957876451164182) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 17249018041)) (node (node (lf 10537312403) (lf 1080989262411497483) (lf 10537312403) (lf 10537312403)) (node (lf 106114751766673) (lf 14631370824) (lf 106114751766673) (lf 106114751766673)) (node (lf 16644636824) (lf 107763951239216) (lf 16644636824) (lf 16644636824)) (lf 3293463)) (node (node (lf 14698111123) (lf 8486529178191163850776) (lf 14698111123) (lf 14698111123)) (node (lf 136902151184567) (lf 9371981942711529554020) (lf 136902151184567) (lf 136902151184567)) (lf 135805726941351) (lf 3391845))) (node (node (node (lf 4630618117) (lf 125354795368459) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436579) (lf 11543429164) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490495683) (lf 7453340366678639755276) (lf 13490495683) (lf 13490495683)) (lf 141303419363505)) (node (node (lf 1302663) (lf 1080973870792310856) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 1053942375477067830) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 122056126218266) (lf 14966989007) (lf 14966989007)) (lf 140204310388959)) (node (node (lf 47830836387863) (lf 10470227992) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170899) (lf 9372026963314640552008) (lf 12148170899) (lf 12148170899)) (node (lf 139652943691934) (lf 999907981276201030) (lf 139652943691934) (lf 139652943691934)) (lf 3195179)) (node (node (lf 4228112411) (lf 1116987276057837612) (lf 4228112411) (lf 4228112411)) (node (lf 12819194011) (lf 7305577260705321746440) (lf 12819194011) (lf 12819194011)) (lf 131407546245347) (lf 3375473))) (node (node (node (lf 188423) (lf 1116987274648551468) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 9371972904725949218860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007083520195) (lf 87970862596116) (lf 127007083520195) (lf 127007083520195)) (lf 2023651)) (node (node (lf 5436088337) (lf 15704612970) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 9372026953419035902006) (lf 4228243499) (lf 4228243499)) (node (lf 131955422773448) (lf 107762877497376) (lf 131955422773448) (lf 131955422773448)) (lf 3187075)) (node (node (lf 18143619768329) (lf 8412526029114077249560) (lf 18143619768329) (lf 18143619768329)) (node (lf 101167217918116) (lf 131956697071716) (lf 101167217918116) (lf 101167217918116)) (node (lf 15504007363) (lf 114362363281476) (lf 15504007363) (lf 15504007363)) (lf 3359031)) (node (node (lf 1318945) (lf 119859653607488) (lf 1318945) (lf 1318945)) (node (lf 12953575607) (lf 91268592222216) (lf 12953575607) (lf 12953575607)) (lf 15906726061) (lf 3506553))) (node (node (node (lf 13490135177) (lf 1116991672695062580) (lf 13490135177) (lf 13490135177)) (node (lf 12416589989) (lf 126455917625396) (lf 12416589989) (lf 12416589989)) (node (lf 13490512069) (lf 7231844335302459260950) (lf 13490512069) (lf 13490512069)) (lf 7986798647)) (node (node (lf 5570224147) (lf 125358956404836) (lf 5570224147) (lf 5570224147)) (node (lf 62125695688749) (lf 1035947773948379200) (lf 62125695688749) (lf 62125695688749)) (node (lf 14161584277) (lf 999900283486847014) (lf 14161584277) (lf 14161584277)) (lf 3195149)) (node (node (lf 12416393365) (lf 10201251864) (lf 12416393365) (lf 12416393365)) (node (lf 105015642841239) (lf 1035953265466703958) (lf 105015642841239) (lf 105015642841239)) (lf 129757741858980) (lf 3211591)) (node (node (lf 725166411895472272) (lf 16644276344) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 175926223028272) (lf 7674737322161552801800) (lf 175926223028272) (lf 175926223028272)) (lf 110621361578709332567638062) (lf 136348502523915))))) (node (node (node (node (node (lf 548869) (lf 819738704125280280) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 131951865233494) (lf 2617548835) (lf 2617548835)) (node (lf 106115691323553) (lf 8191291192222633558024) (lf 106115691323553) (lf 106115691323553)) (lf 132507192090799)) (node (node (lf 352267) (lf 12214255627) (lf 352267) (lf 352267)) (node (lf 101166882275492) (lf 119858847727668) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912455598217) (lf 8191102048734865047574) (lf 114912455598217) (lf 114912455598217)) (lf 17114783975)) (node (node (lf 10403111059) (lf 128657491050507) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 8855464081656258527296) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 47834326425623) (lf 114360350015526) (lf 47834326425623) (lf 47834326425623)) (lf 3244303)) (node (node (lf 6789122479188201341064) (lf 131951596797976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7010591510958326464662) (lf 1144046255204073558) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 61029808365639) (lf 3424585))) (node (node (node (lf 1597579) (lf 98966516588596) (lf 1597579) (lf 1597579)) (node (lf 55528894275619) (lf 98967589650476) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 87970325725196) (lf 13624713411) (lf 13624713411)) (lf 9372026984762365821102)) (node (node (lf 774704907278172292) (lf 1035933476472012864) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8633859947400709554314) (lf 9371846809433940754486) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 8191246163922941165590) (lf 5436465227) (lf 5436465227)) (lf 69826438225983)) (node (node (lf 99516071190661) (lf 1080992560946429959) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174686353) (lf 136352864600136) (lf 16174686353) (lf 16174686353)) (node (lf 122060489244826) (lf 130853695766576) (lf 122060489244826) (lf 122060489244826)) (lf 3244315)) (node (node (lf 88521223348365) (lf 8855473066865280729112) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288703129) (lf 9372063007504822370404) (lf 106115288703129) (lf 106115288703129)) (lf 1071983720075411622) (lf 3359079))) (node (node (node (lf 11074084997) (lf 810742494416699403) (lf 11074084997) (lf 11074084997)) (node (lf 15369412773) (lf 119858310856748) (lf 15369412773) (lf 15369412773)) (node (lf 125907571875973) (lf 108861046964236) (lf 125907571875973) (lf 125907571875973)) (lf 1153054011731837104)) (node (node (lf 1695919) (lf 1785863) (lf 1695919) (lf 1695919)) (node (lf 130303739076749) (lf 1053962171786805302) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 93469226123296) (lf 14966972615) (lf 14966972615)) (lf 1153061708849987774)) (node (node (lf 100615582834835) (lf 1080949682677350424) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466515) (lf 15704342614) (lf 1466515) (lf 1466515)) (node (lf 193520355377184) (lf 1071971072872398928) (lf 193520355377184) (lf 193520355377184)) (lf 3391789)) (node (node (lf 86441664369572614550798358) (lf 1035926880811532340) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 104465551409306) (lf 8191029983444245594120) (lf 104465551409306) (lf 104465551409306)) (lf 131407411962059) (lf 3539313))) (node (node (node (lf 1368199) (lf 900818890849321012) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 819754093999734836) (lf 15503581351) (lf 15503581351)) (node (lf 1035937878814244998) (lf 855785094202769428) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1728691)) (node (node (lf 14026940557) (lf 17046757502) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 12885606464) (lf 11879702695) (lf 11879702695)) (node (lf 131955422724240) (lf 122056528871456) (lf 131955422724240) (lf 131955422724240)) (lf 3449251)) (node (node (lf 1261025489527668744) (lf 105563317338136) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1499191) (lf 131957099724906) (lf 1499191) (lf 1499191)) (node (lf 1876069) (lf 130855172161606) (lf 1876069) (lf 1876069)) (lf 3277119)) (node (node (lf 2214797329) (lf 1116998271174115392) (lf 2214797329) (lf 2214797329)) (node (lf 140200686117047) (lf 882806691161735176) (lf 140200686117047) (lf 140200686117047)) (lf 1957999) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10200743947) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 1035953269090599012) (lf 11208532131) (lf 11208532131)) (node (lf 141300197695649) (lf 130851011411976) (lf 141300197695649) (lf 141300197695649)) (lf 140203907735759)) (node (node (lf 1400971) (lf 1035927978913873974) (lf 1400971) (lf 1400971)) (node (lf 101166882259080) (lf 1035947773143072820) (lf 101166882259080) (lf 101166882259080)) (node (lf 1663051) (lf 96767089967126) (lf 1663051) (lf 1663051)) (lf 2039929)) (node (node (lf 14161240211) (lf 131956026204272) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 9150620994035402981440) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856248672278) (lf 12349423658) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178773)) (node (node (lf 10671595675) (lf 1026904284635775000) (lf 10671595675) (lf 10671595675)) (node (lf 9076653869361651826838) (lf 1144039664308437092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13208400242012121219142) (lf 3244363))) (node (node (node (lf 7158066364012550996100) (lf 1277959) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 9371765739143089799212) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161600707) (lf 91268860657676) (lf 14161600707) (lf 14161600707)) (lf 62129856716849)) (node (node (lf 1187975) (lf 1144019867529101376) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 126456051843126) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 122055857782806) (lf 5302214727) (lf 5302214727)) (lf 1720444884026638398)) (node (node (lf 10537312389) (lf 1144050653854679160) (lf 10537312389) (lf 10537312389)) (node (lf 3691421747) (lf 1144034165542338632) (lf 3691421747) (lf 3691421747)) (node (lf 8523604055) (lf 12752191550) (lf 8523604055) (lf 8523604055)) (lf 3178789)) (node (node (lf 86321998758028) (lf 9150666008041444212760) (lf 86321998758028) (lf 86321998758028)) (node (lf 136901614280857) (lf 9372063008604333998182) (lf 136901614280857) (lf 136901614280857)) (lf 1925227) (lf 3539303))) (node (node (node (lf 13221601413) (lf 94563771711499) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 1144008871808516140) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151028807) (lf 114358605185036) (lf 56630151028807) (lf 56630151028807)) (lf 1153054011597390000)) (node (node (lf 2214731789) (lf 15301640199) (lf 2214731789) (lf 2214731789)) (node (lf 1062944631225090188) (lf 9150611981338590085174) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 936849888300892192) (lf 1712209) (lf 1712209)) (lf 17249067249)) (node (node (lf 711652314142883974) (lf 774702704563159064) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 169328347856932) (lf 15436824678) (lf 169328347856932) (lf 169328347856932)) (node (lf 7181492323) (lf 8191237178713918963774) (lf 7181492323) (lf 7181492323)) (lf 3211569)) (node (node (lf 14966595743) (lf 1035927980323160118) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956087) (lf 7305631303900850290696) (lf 69823350956087) (lf 69823350956087)) (lf 1071986469458690250) (lf 3506547))) (node (node (node (lf 79791760533807327459983364) (lf 12080734260) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 7379562419573154644020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 12349243412) (lf 44535120453701) (lf 44535120453701)) (lf 8121147495)) (node (node (lf 11879587985) (lf 125353386082390) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 128655746220096) (lf 12819226795) (lf 12819226795)) (node (lf 1794259) (lf 999900283352629284) (lf 1794259) (lf 1794259)) (lf 3383707)) (node (node (lf 10268893333) (lf 9371810764144247308312) (lf 10268893333) (lf 10268893333)) (node (lf 11437512784544503578646) (lf 139654083887216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1603336999258325028) (lf 130856782774366) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408193)) (node (node (lf 88521357631641) (lf 1117002669220626504) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325175) (lf 12349145096) (lf 17114325175) (lf 17114325175)) (lf 62129856929839) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 1026904286984699928) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 1053968767111741542) (lf 11476983971) (lf 11476983971)) (node (lf 1153027620231119008) (lf 7674521151578461880332) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 131407411994799)) (node (node (lf 1206973497100812292) (lf 1144014369970962486) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 10994736874783047434250) (lf 7379562420672666271798) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 129207314800843) (lf 936849887629803542) (lf 129207314800843) (lf 129207314800843)) (lf 3080313)) (node (node (lf 1243006692703223812) (lf 1053967664244621323) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953460909) (lf 9150666030031676768320) (lf 12953460909) (lf 12953460909)) (node (lf 1646745) (lf 999900284157935664) (lf 1646745) (lf 1646745)) (lf 3211543)) (node (node (lf 14698127515) (lf 1143997876692238360) (lf 14698127515) (lf 14698127515)) (node (lf 101717107974297) (lf 1144046261378203760) (lf 101717107974297) (lf 101717107974297)) (lf 131407143526567) (lf 3490145))) (node (node (node (lf 4630585349) (lf 10470088790) (lf 4630585349) (lf 4630585349)) (node (lf 15369281699) (lf 8855301941074556616748) (lf 15369281699) (lf 15369281699)) (node (lf 8338874188302428700867) (lf 909828289194442764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 202317723467824)) (node (node (lf 1302667) (lf 119860190306376) (lf 1302667) (lf 1302667)) (node (lf 1351104630041640972) (lf 139650191573046) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449862223) (lf 909828290133966874) (lf 7449862223) (lf 7449862223)) (lf 141304358887647)) (node (node (lf 1237015) (lf 819740904289386520) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 8855491107652069310536) (lf 12282405043) (lf 12282405043)) (node (lf 122610177917086) (lf 13154844740) (lf 122610177917086) (lf 122610177917086)) (lf 3227943)) (node (node (lf 2214846487) (lf 11544002604) (lf 2214846487) (lf 2214846487)) (node (lf 9150449853405433594008) (lf 7453115184498247565320) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1630363545428901930) (lf 3457387))) (node (node (node (lf 7231862348606289805445) (lf 1026915279751708683) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540137507) (lf 1080983768879988780) (lf 56628540137507) (lf 56628540137507)) (node (lf 98530627489893313900199942) (lf 82473304375316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 811059)) (node (node (lf 3288473609) (lf 15436144742) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 8855491097756464660534) (lf 4228259887) (lf 4228259887)) (node (lf 5436416017) (lf 8191210140623480274976) (lf 5436416017) (lf 5436416017)) (lf 17248952513)) (node (node (lf 1253401) (lf 9371720692151699734552) (lf 1253401) (lf 1253401)) (node (lf 101716973740181) (lf 17047437438) (lf 101716973740181) (lf 101716973740181)) (node (lf 15369789635) (lf 8781650082664010203198) (lf 15369789635) (lf 15369789635)) (lf 3424565)) (node (node (lf 12819095703) (lf 900825489059938368) (lf 12819095703) (lf 12819095703)) (node (lf 69823216672799) (lf 828753600028393480) (lf 69823216672799) (lf 69823216672799)) (lf 1071985919098699946) (lf 3424633))) (node (node (node (lf 13490004101) (lf 1026919680147488820) (lf 13490004101) (lf 13490004101)) (node (lf 12416589991) (lf 12080300084) (lf 12416589991) (lf 12416589991)) (node (lf 1477224663142154308) (lf 8781650059574266019860) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 8523800663)) (node (node (lf 1543675923) (lf 139647037456470) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 119859653034048) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 108862657576996) (lf 14698569875) (lf 14698569875)) (lf 3260681)) (node (node (lf 88520954912905) (lf 8486403077401597247512) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015777091735) (lf 128657491050582) (lf 105015777091735) (lf 105015777091735)) (lf 125909316706469) (lf 3547567)) (node (node (lf 106113677893777) (lf 15436316774) (lf 106113677893777) (lf 106113677893777)) (node (lf 140200551833759) (lf 104462731952136) (lf 140200551833759) (lf 140200551833759)) (lf 61030076833839) (lf 1105931)))) (node (node (node (node (lf 1335431) (lf 1116976279532273688) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 1117024659453182064) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 7305604284502109274124) (lf 4765294659) (lf 4765294659)) (lf 140203773452463)) (node (node (lf 6346382602072256233604) (lf 12886040640) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15772000427) (lf 8633941017687197483062) (lf 15772000427) (lf 15772000427)) (node (lf 1053962173398212746) (lf 8191210135125922136086) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 140754200477880)) (node (node (lf 12147925139) (lf 1117018060974129252) (lf 12147925139) (lf 12147925139)) (node (lf 132504104607917) (lf 125357748158536) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610245066907) (lf 8191246178216592326704) (lf 122610245066907) (lf 122610245066907)) (lf 3408153)) (node (node (lf 8043492070650799079562) (lf 8634103130781108699160) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416639129) (lf 9150639028225121796196) (lf 12416639129) (lf 12416639129)) (lf 131407143297191) (lf 3424613))) (node (node (node (lf 2483200005) (lf 126454307283046) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 14631141420) (lf 12148121765) (lf 12148121765)) (node (lf 125907571876035) (lf 8191210129628363997196) (lf 125907571876035) (lf 125907571876035)) (lf 132507191877809)) (node (node (lf 1433735) (lf 1117002667811340360) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 1116992771199778870) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 90170691190816) (lf 16040730831) (lf 16040730831)) (lf 140204310257855)) (node (node (lf 47832447000599) (lf 85772108218392) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499315) (lf 9372062992111659581512) (lf 1499315) (lf 1499315)) (node (lf 778321) (lf 13289062470) (lf 778321) (lf 778321)) (lf 3244331)) (node (node (lf 6375596059) (lf 819754098697355316) (lf 6375596059) (lf 6375596059)) (node (lf 12752142506) (lf 8191020976244990836744) (lf 12752142506) (lf 12752142506)) (lf 131407546245323) (lf 3408241))) (node (node (node (lf 319495) (lf 1144008872412823596) (lf 319495) (lf 319495)) (node (lf 11745419427) (lf 9150666019036560490540) (lf 11745419427) (lf 11745419427)) (node (lf 127007486189767) (lf 90169885884436) (lf 127007486189767) (lf 127007486189767)) (lf 2023635)) (node (node (lf 5436219409) (lf 16107233392) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 9372062982216054931510) (lf 4228243495) (lf 4228243495)) (node (lf 114912791167120) (lf 8191246169420499304480) (lf 114912791167120) (lf 114912791167120)) (lf 3195139)) (node (node (lf 18143619751945) (lf 100065759117336) (lf 18143619751945) (lf 18143619751945)) (node (lf 101167217918100) (lf 136354743648356) (lf 101167217918100) (lf 101167217918100)) (node (lf 15504007331) (lf 130855037943876) (lf 15504007331) (lf 15504007331)) (lf 3424567)) (node (node (lf 35736342749209) (lf 1026926278626541632) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 7305676339897124077576) (lf 12953575599) (lf 12953575599)) (lf 16175177957) (lf 3539321))) (node (node (node (lf 7379382255801213173892) (lf 1144013270459334708) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879620745) (lf 128654940913716) (lf 11879620745) (lf 11879620745)) (node (lf 14027399367) (lf 8191075027137100775446) (lf 14027399367) (lf 14027399367)) (lf 7986667575)) (node (node (lf 10134659219) (lf 125358956118027) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605713) (lf 1053962172457893952) (lf 35737416605713) (lf 35737416605713)) (node (lf 1613973) (lf 12349390886) (lf 1613973) (lf 1613973)) (lf 3244301)) (node (node (lf 101715631349897) (lf 14630977560) (lf 101715631349897) (lf 101715631349897)) (node (lf 100617327796375) (lf 1080989262411497558) (lf 100617327796375) (lf 100617327796375)) (lf 125909249589412) (lf 3227975)) (node (node (lf 864779649745649816) (lf 17046929534) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 175926223028256) (lf 8191246156226359771144) (lf 175926223028256) (lf 175926223028256)) (lf 110621361578709332299202606) (lf 139647037456395))))) (node (node (node (node (node (lf 286739) (lf 864774700399067160) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 125358956576868) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744817) (lf 114358336749576) (lf 141300197744817) (lf 141300197744817)) (lf 140203907735783)) (node (node (lf 614411) (lf 100064618528822) (lf 614411) (lf 614411)) (node (lf 96768164659336) (lf 1035926877187522612) (lf 96768164659336) (lf 96768164659336)) (node (lf 13490495625) (lf 91269531746326) (lf 13490495625) (lf 13490495625)) (lf 17114783927)) (node (node (lf 12013723795) (lf 128657491320938) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 9150611986836148224064) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641372183) (lf 122056931524646) (lf 52232641372183) (lf 52232641372183)) (lf 3260687)) (node (node (lf 1270031589404983306) (lf 136349643374616) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 9076653869361651925158) (lf 1035953273251348580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 61029808365607) (lf 3457353))) (node (node (node (lf 1335443) (lf 100066028216374) (lf 1335443) (lf 1335443)) (node (lf 29140078338053) (lf 981883686356418604) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161584323) (lf 90169349013516) (lf 14161584323) (lf 14161584323)) (lf 9372026984762097385646)) (node (node (lf 139271) (lf 1116998268757737479) (lf 139271) (lf 139271)) (node (lf 1417261) (lf 12214517814) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 108861718052886) (lf 5436465223) (lf 5436465223)) (lf 1720444884563640414)) (node (node (lf 10268876933) (lf 1080992560946429963) (lf 10268876933) (lf 10268876933)) (node (lf 132504104607889) (lf 139651399532616) (lf 132504104607889) (lf 132504104607889)) (node (lf 122060489179290) (lf 882809992917844030) (lf 122060489179290) (lf 122060489179290)) (lf 3293467)) (node (node (lf 720662262378037388) (lf 9371981900930087698456) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 136902151184565) (lf 9150639029324633423974) (lf 136902151184565) (lf 136902151184565)) (lf 1108012517094375590) (lf 3408231))) (node (node (node (lf 13221568645) (lf 819749693805658123) (lf 13221568645) (lf 13221568645)) (node (lf 15369281669) (lf 1026915279752052780) (lf 15369281669) (lf 15369281669)) (node (lf 15369543813) (lf 8191264172823892541452) (lf 15369543813) (lf 15369543813)) (lf 1085498367919390896)) (node (node (lf 7600842271574581133446) (lf 1785991) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 792728653582860428) (lf 1080983769551077430) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 96767761055776) (lf 16040714439) (lf 16040714439)) (lf 1153061708313116862)) (node (node (lf 100615985504407) (lf 1116978479696379928) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482805) (lf 16107044950) (lf 1482805) (lf 1482805)) (node (lf 1859683) (lf 14899675230) (lf 1859683) (lf 1859683)) (lf 3440941)) (node (node (lf 10805829787) (lf 864791194482769974) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 82472499068936) (lf 1564735) (lf 1564735)) (lf 131407411962027) (lf 3359091))) (node (node (node (lf 1630343) (lf 12080021511) (lf 1630343) (lf 1630343)) (node (lf 15503646887) (lf 981884786404933684) (lf 15503646887) (lf 15503646887)) (node (lf 1035941177416278150) (lf 891813891221798932) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 135255098540210)) (node (node (lf 10805715081) (lf 17046683659) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 14631305280) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 130852622024736) (lf 1728595) (lf 1728595)) (lf 3482023)) (node (node (lf 88520954929301) (lf 8412580072309605793816) (lf 88520954929301) (lf 88520954929301)) (node (lf 30239992635415) (lf 136355146301546) (lf 30239992635415) (lf 30239992635415)) (node (lf 55531981545509) (lf 122059750096976) (lf 55531981545509) (lf 55531981545509)) (lf 3309887)) (node (node (lf 4362346521) (lf 1144019868938387520) (lf 4362346521) (lf 4362346521)) (node (lf 140200686117039) (lf 891813890416492552) (lf 140200686117039) (lf 140200686117039)) (lf 62129856929895) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 10201686040) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 1053967667600113764) (lf 11476967587) (lf 11476967587)) (node (lf 141300197630113) (lf 81373255860236) (lf 141300197630113) (lf 141300197630113)) (lf 140203907735727)) (node (node (lf 1663115) (lf 1080963975187660854) (lf 1663115) (lf 1663115)) (node (lf 1400875) (lf 1080983769416859700) (lf 1400875) (lf 1400875)) (node (lf 1486230763019452426) (lf 855785094336987158) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 25233924214)) (node (node (lf 7748434236364146507923) (lf 136354072682616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 9371981922920320254016) (lf 12953460911) (lf 12953460911)) (node (lf 12618104419007622332438) (lf 107763548586026) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195157)) (node (node (lf 120407194837147) (lf 1053925882802651160) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 1144040763820064870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13208400242012121219110) (lf 3359063))) (node (node (node (lf 872488965) (lf 1278087) (lf 872488965) (lf 872488965)) (node (lf 10773348923200854310916) (lf 105564659515436) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 7453250294686092181516) (lf 15235342531) (lf 15235342531)) (lf 202317723713616)) (node (node (lf 1302673) (lf 13422878792) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 128655075131446) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 8781650060673777647638) (lf 7449731147) (lf 7449731147)) (lf 141304358953199)) (node (node (lf 12147990677) (lf 1144050653250650123) (lf 12147990677) (lf 12147990677)) (node (lf 3557187619) (lf 8634112164368642523208) (lf 3557187619) (lf 3557187619)) (node (lf 140202699612367) (lf 891820490707484740) (lf 140202699612367) (lf 140202699612367)) (lf 3309861)) (node (node (lf 87971467526284) (lf 9372062965723380514840) (lf 87971467526284) (lf 87971467526284)) (node (lf 12953526425) (lf 9150666053121420951658) (lf 12953526425) (lf 12953526425)) (lf 61030076604459) (lf 3359083))) (node (node (node (lf 11074183301) (lf 119858310512651) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 1026940573351444524) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687899719) (lf 130851279847436) (lf 56630687899719) (lf 56630687899719)) (lf 974947)) (node (node (lf 3288473613) (lf 15301927012) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693858444) (lf 8855473083357955145782) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465225) (lf 999900283084193824) (lf 5436465225) (lf 5436465225)) (lf 17249067201)) (node (node (lf 819738705199775878) (lf 8412490000317058220056) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 169328347856916) (lf 15705260138) (lf 169328347856916) (lf 169328347856916)) (node (lf 7181459523) (lf 8191246185913173721150) (lf 7181459523) (lf 7181459523)) (lf 3244337)) (node (node (lf 10671579287) (lf 1053942378832674870) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956079) (lf 8191075019440519381000) (lf 69823350956079) (lf 69823350956079)) (lf 1071986469458690218) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 98965106901044) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 105565196386356) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 8191246162823429537812) (lf 40136939708425) (lf 40136939708425)) (lf 8121147479)) (node (node (lf 14027071633) (lf 126452897726550) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 131954281152576) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 12349374500) (lf 1728707) (lf 1728707)) (lf 3178761)) (node (node (lf 88520954929289) (lf 109961363914776) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512780695877238806) (lf 139654620758136) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1603336999258325028) (lf 3440961)) (node (node (lf 106113677910173) (lf 1278038) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325167) (lf 1071957875511640072) (lf 17114325167) (lf 17114325167)) (lf 69826572574823) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 1035911486239457304) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 1117019161895043174) (lf 12013854883) (lf 12013854883)) (node (lf 1153027620231053472) (lf 82472767504396) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 140203773485263)) (node (node (lf 9887652990688889487364) (lf 900825487650652224) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745468587) (lf 105565330604086) (lf 11745468587) (lf 11745468587)) (node (lf 129207314768067) (lf 999900282413105174) (lf 129207314768067) (lf 129207314768067)) (lf 17249018103)) (node (node (lf 10268876947) (lf 1080989262411497479) (lf 10268876947) (lf 10268876947)) (node (lf 11879686289) (lf 9372062987713613070400) (lf 11879686289) (lf 11879686289)) (node (lf 2039961) (lf 12349472816) (lf 2039961) (lf 2039961)) (lf 3227927)) (node (node (lf 10671579283) (lf 1026940572009267224) (lf 10671579283) (lf 10671579283)) (node (lf 12953526455) (lf 1144050659424714872) (lf 12953526455) (lf 12953526455)) (lf 127008828350631) (lf 3514795))) (node (node (node (lf 1409392645) (lf 14631010443) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499043) (lf 109962706092076) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 999900281742016524) (lf 1613893) (lf 1613893)) (lf 132507192107217)) (node (node (lf 1433739) (lf 1026930675263766600) (lf 1433739) (lf 1433739)) (node (lf 1351106279510409228) (lf 119858981945398) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448523) (lf 12349292570) (lf 14027448523) (lf 14027448523)) (lf 141304358887615)) (node (node (lf 47830433718291) (lf 864776900563173400) (lf 47830433718291) (lf 47830433718291)) (node (lf 1482931) (lf 9150639012831959007304) (lf 1482931) (lf 1482931)) (node (lf 139652943790238) (lf 1071964475802632260) (lf 139652943790238) (lf 139652943790238)) (lf 3309863)) (node (node (lf 6375612447) (lf 119858311430188) (lf 6375612447) (lf 6375612447)) (node (lf 12819259563) (lf 76974940848136) (lf 12819259563) (lf 12819259563)) (lf 1630361895557480490) (lf 3285391))) (node (node (node (lf 1105927) (lf 1053936877918584843) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 1117012565899018284) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 828750302298767380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 679987)) (node (node (lf 5435957257) (lf 15435874315) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 9150639002936354357302) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595529) (lf 7305793446681575456800) (lf 132505178595529) (lf 132505178595529)) (lf 1157564758855909568)) (node (node (lf 18143619768341) (lf 6715425574329711493144) (lf 18143619768341) (lf 18143619768341)) (node (lf 99517816152213) (lf 126459138850916) (lf 99517816152213) (lf 99517816152213)) (node (lf 15369789603) (lf 108864805060676) (lf 15369789603) (lf 15369789603)) (lf 3473717)) (node (node (lf 14966579351) (lf 12886179904) (lf 14966579351) (lf 14966579351)) (node (lf 11732417495893667069982) (lf 7305658325498614562824) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 16175177963) (lf 3449251))) (node (node (node (lf 10268844169) (lf 1035926879670681652) (lf 10268844169) (lf 10268844169)) (node (lf 11879637129) (lf 14631206964) (lf 11879637129) (lf 11879637129)) (node (lf 1477220814650114056) (lf 130851816718356) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 8523800631)) (node (node (lf 1812111379) (lf 139646433148939) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 1144019866924793920) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728709) (lf 114360215797796) (lf 1728709) (lf 1728709)) (lf 3293449)) (node (node (lf 10805780629) (lf 8855337958876459368472) (lf 10805780629) (lf 10805780629)) (node (lf 135802505339063) (lf 131956025983062) (lf 135802505339063) (lf 135802505339063)) (lf 130307497435301) (lf 3227973)) (node (node (lf 106113677861009) (lf 15704752234) (lf 106113677861009) (lf 106113677861009)) (node (lf 9371810785588483047582) (lf 107761266884616) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 69826438291535) (lf 9060401163)))) (node (node (node (node (lf 1597575) (lf 1143997877296545816) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 1144046257217454192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 7453178237092054122508) (lf 5033730115) (lf 5033730115)) (lf 9372026984762366017742)) (node (node (lf 702640716170477700) (lf 105562176667712) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745452195) (lf 9150449851752004452406) (lf 11745452195) (lf 11745452195)) (node (lf 1053962173196812426) (lf 104463671476246) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2105581)) (node (node (lf 86321931657349) (lf 1144039658134208523) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030833297) (lf 126457259802696) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245001371) (lf 108863462883376) (lf 122610245001371) (lf 122610245001371)) (lf 3424537)) (node (node (lf 88521223397525) (lf 8855464059666025971736) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622839) (lf 9371999957110039068772) (lf 16711622839) (lf 16711622839)) (lf 135805189808295) (lf 3457381))) (node (node (node (lf 4630814725) (lf 128653330300939) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 128654404042796) (lf 11611185285) (lf 11611185285)) (node (lf 15369543875) (lf 107761535320076) (lf 15369543875) (lf 15369543875)) (lf 132507057660081)) (node (node (lf 1695879) (lf 1144024265575612488) (lf 1695879) (lf 1695879)) (node (lf 130303739125925) (lf 1144014369366655030) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893198023) (lf 828753601639006240) (lf 13893198023) (lf 13893198023)) (lf 140203773386943)) (node (node (lf 47832447049751) (lf 1026906487148806168) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388643) (lf 1785942) (lf 12282388643) (lf 12282388643)) (node (lf 778273) (lf 1071965575314260038) (lf 778273) (lf 778273)) (lf 3260715)) (node (node (lf 4228112407) (lf 864790094971142196) (lf 4228112407) (lf 4228112407)) (node (lf 12752142490) (lf 81372987424776) (lf 12752142490) (lf 12752142490)) (lf 131407546245291) (lf 3441009))) (node (node (node (lf 581639) (lf 819754097288069172) (lf 581639) (lf 581639)) (node (lf 12282290339) (lf 7084369478396991160372) (lf 12282290339) (lf 12282290339)) (node (lf 127007486173379) (lf 8191102047635353419796) (lf 127007486173379) (lf 127007486173379)) (lf 2023603)) (node (node (lf 9731940489) (lf 16107044875) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 109964048269376) (lf 7449468967) (lf 7449468967)) (node (lf 1080978823360086160) (lf 108862389141536) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3227907)) (node (node (lf 1261025489527685140) (lf 8412535036313332006936) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 828761849185206420) (lf 139653278580836) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15772442819) (lf 111063962566726) (lf 15772442819) (lf 15772442819)) (lf 3473719)) (node (node (lf 2214846489) (lf 1035933477881299008) (lf 2214846489) (lf 2214846489)) (node (lf 12953575583) (lf 93467615510536) (lf 12953575583) (lf 12953575583)) (lf 16175177901) (lf 3187075))) (node (node (node (lf 1138699) (lf 864791193073483830) (lf 1138699) (lf 1138699)) (node (lf 12416491657) (lf 131953475846196) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614601) (lf 87970996813846) (lf 114912455614601) (lf 114912455614601)) (lf 17114800375)) (node (node (lf 10403094675) (lf 125358956437604) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 1080983770222166080) (lf 62126769446957) (lf 62126769446957)) (node (lf 14094467220) (lf 8191210143922015158310) (lf 14094467220) (lf 14094467220)) (lf 3293453)) (node (node (lf 10805780617) (lf 125354526933016) (lf 10805780617) (lf 10805780617)) (node (lf 105015642742935) (lf 1144039658134208598) (lf 105015642742935) (lf 105015642742935)) (lf 1062975421309026468) (lf 3260743)) (node (node (lf 864779649745649808) (lf 125354795368534) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 175926222913568) (lf 108860778528776) (lf 175926222913568) (lf 175926222913568)) (lf 132507192090855) (lf 85772108619800))))))
set_option maxRecDepth 524288 in
private def p27779 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4a0c4c0830311115e02f845681270204049445580be11520a1c05b0285123e043848e812b020404a4295810a0a523d4c7d70f951e763eb87a88f0b1f5c3c2475d8fae1d7238fc7d70e3d1e5e3eb879c8e8b1f8c3a246df8f9e1b7a3bac7df1c611b663ef86d88ee71dd43b947598eea1d620e2c79703891e563cb87948f231e5c3c847898f2e1e223d5c7c30f691e963e187aa8f0f1f0c3c3479f8f861e7a370c7e70dc11e4e3f387ae8ed31f9c3d2472f8ed21ee2394c7930e5d1b763f086dc8cb31f3432c46e18f8e19620e2c72903890036370800c8dbf1b7c00646dd8dba003236cc6d9001907ae069805903d5082602e82089b7702346dd42eb811a0baa6d6c04f1b5912660478498814b0224052449b811e126a24fc08f093d09b6032826c854b0234152446380ce118a0a5c06302950546031815082a7018c0a9407d80c201f204ec0890139028e04480a2829f018c0a7414d80c60532086c08b02190676045819c88cb019c232446780ce119a6cec42b1b39080e02382029ae701946b9409f834a027a729c6f10e1f1f8438781149ca3155421a41eb83d601aa727c55f0059393636b86a08e931f0c3a44e09809238123a6c0d51c111cee3a6873a9c97010406f8e04813f0224070809e88d3019c2344e498c02391e36686c69c8b03bc26f4e438a5a2912713c081019e0abc01c80928e6f00347138736828303d40ab81409c8305140874d8d808e363271fc2ef0c51096e02e825a9c7b010406f8e069c7703c4398c4bb018d025e39880969c730c3c06347b78622031a388c7b70e2138de3bc86ee9c6b0e741c3420985b208223c5c7e10f150c7e18f80c69c1703b40fd40a98152382c0a144a1811e1282003c369000d1c2e38580a88e0302a438087df0dde01ba719c05902b6050a718c701015137d66fa825a9c5f04bc27f47c98fc61f2432c4e2d809e0d640bd81329bff01646ff4e118de61d3a6ffc03300d51c6e0ad80d305a6001a37bc0591be1001e02c86f70f261cdc12c8007000637fa37bc0590dee1c6c70847658f6e1d92392c7170e49380600680a91c021b723a0c7930e811e0e06284e28eef018c0eb814c830f06ec04181868ecf1f3c3bb47278ed21e0a0c3c3d7030e1d9c3c987268e631cc405447038e0602a2395ce2907fd07ae39581ea852302141484e2b89fa122a37fc7410f261bfa714c7d50edd389e3c986e08fab1f5c3ea47098e1202a23f7c7910f2e1fba712c157069d388e6f4834c9c4319d429686aa9c3f1f746bd4e1d9c2e0d323f2c7e70fca37ba70dc4bd018d1b8e06f86e29c33018c0ea837502951cd63e787348e571cac379c7cf0de5382602e8e089c2f37a43484175808605d2704c03100d51bee3f086fa8e971d2c18340a1811202826fdcd7f0f311e0632c8dfb0f31028607280a0893b023c24e47318e021f7c37c46e38112010404e46db8e621cdc36d86e30dde1e0470447058e0a02a2704ce0900dd1df605484570e0a1f3c3be4e158e6e1e4c3c04e1381de0802708c06b00020502707c6fb0e9b1f843a64e0d811e12dc06347078e0e02a238bc7cf0e2d382e38b87cf0e091c1e38387190281382600284569c0f022405047138fbe1c4a6f8c06b015237c43774e058112027a701c7df0e611c8e3f087228ef31f7c3bc4e018fc21c0a6ffc14100d637f638987df0ddd37ee3f387c69bf31b8c39b4df78fd21ec63f187b09beb1cdc05486e30e11082610482589be70c143a5c0a90e9637c63ef87008f830e7c34e46e78dce1f026c0c66b1b011d8636686070d851bae37587608433085c10c866686970444110834a8ddb1bb43f24def8cd61aaa6f6c6931bd70d3c6f4c7d30ea71f8c3a946e58faa1b943b783fa8ddb1bb43e886929bcf0be41fd4de581de07fa6f1c679089e142a6f0c33506b9377e062853a9bbb04441a74ddb8da21a726ecc66b0d25375e33b86aa875b04841d64dd583ce0ff26e9c3fd06da1dae3b5875b8fce1d6a1d6c337075a0d726e8c1f11b9f048c0d447558eaa0ff4372876e9b9b1f943f387509b970ea46e34dc9865a0d3a6e3c33702520d726e2c13d06d91f2e3e586589b8719fc36147218216199a374c6e90e413706372875d06d91e3e3f3878e9b7f0efc1e0834305490c9e3eb875486270c9c18980c69b7b009c01485629b77087417782a49b7319f409e850c85d70bac1524db78d4e18bc272c7e50fce1eea26dc4db016613926dac6cb0d3936ce33b83cd06d536c61df83c3011a083c17682a49b5f0f841df4dad86ae04040994d8b8856362a6d5c08f097e10ac2504da987460d6a6d3c0fd0265369636786a09b4702cc06181fa88c3019c230417580c2039c0ba807c8e331edc38c4da1866e0d6a6cfc0b9017e00b2108c2110426199a6cec067097e11826cdc67f0a653666321864d05d2365e26480c69b2b073429a420381ce01840bf848700f907f610180af03f9364e06081fe9b2303b41944d8f85d2189a6c5c08f097e126229bc08f084a362a299c537018614ca6c6c06101d6121403e4d8b896e12626c4c24f047600b26c3c6910ad636163e9879b8fc61e6a6c1c6650cba073c0e883889b031a4435487d11aff1f9c3f24d7d8cde1a4a086c10d033935ee33886929af313bc278802c9aef1a4c328834c9aeb0bfc31a4d73842a0bac1364d7185fe0ac26b7c44f08e9) (q (ReplayFast.packedGroup 6 0x341405d8517015a19fc7c582011f8b01845e84fc38ea60d3a7e0c22105f20a1a7d5c6d91f561dd27dfc80903ce225a682c517015a19fc7d98f8b073e02fc28984dd1a093ef60f3889e9aa7019c03286070b51341605d80ad0402019c03280631ace34146b08cab19c6056c4028faf06d216a435f8d529f77113c5e14fb987c2105a7dbc06500c60fb47dac33d071d3ece33f8db49f63019c031806119262f9c0ad8cca9f5f205c404844f10213eb60328063066a0e2a7d5c3c906d53ea603380651bc715442d346598cf219646f14dd380ca018c1f28384800b1bd43bf847108aa001403645cb8b92172c2d047b585a61ed236dc6db04b506ee0dc81bb1ba53e9e3308665043d3e9619e83be8f1b0b7c12d47678082037c03e44a5894a10e624784390ece1e327d1c5590ba93a1e3668e869f43030c059817104013e7e30985590b413e7621284989f371a1c361464b8866199a0b3c1670299191e323869f0c951c96084815281f306e407c81570e493e660f38ec79d8e1a522e2c4c30b8a10cc24d47938f261d42010c063029a00840634f978fa61e6c2b44f958c0e1a143604f938cda1a3a7c8c65506a13e3e2a585689f1b0e546f04f4f8d0e0f947a74f1f83963c7a7c5c3b11ef139fe0d58e7f03513e262a885789de3152c77885b09f0f0cec08e83609f0b179c2a685b09f0710f4222802c9f030f341fe4f7f809a0292732c08f011a39927bec41305f218c27bdc6811ef31b4c34e4f778a963dd62b58eeb9dd61e8a7b9c089011a178412582cc9ee308f41634f6f817202dc047808d0cb61a0433f8f5e8ec31a143b04f6d878e1b0a7b5c08f0116149a0f5c1b303d53da67a885349ecf1a0434e4f65827a325a7b1cf51106d3d866bf86a89cef175c73b4f5f8ba617542eb86269ebb17943544f5b8bfe19127acc56b1eaf1e7c3ab4f558112022c0d64f538a9615aa6e2c67d1b893d46047808b1d253d3e36786c49e9b176c6d24f4b8bbe0b2a73bc08f011a39da7a4c6711e9137066e087ea9e930db434986eb0fb93d1e044808b035508763d487ea8437086c10e86669e8b199c10e83c29e87021416887088db3017410286d89e830b740e187049e7f19cc3544f3d8396031a076c0ed1e7707340634f39898e119a79bcc39006e31b279ac7d51aed3cce022807c8fcb1f943e84f318a96361a797c5711b0b36143484f2d847a0a1a795c54b0add3ca63188f278dce1f62792cec71af53a8675084549e4712642ea4e0f8b3a09b201cc0391c1d3c8606b8dfe9e3f023417680c68153016c0544f1d80a600b278dc55b0e771a24333430585a20c1439d82909c1f0abc0498e0f060d3c660e7810502a53c5e26284669e2b16cc789c3c7051e0ef2788c3b91cdd3c3e16180e31c0d3c36193876e9e170f6c784c33d07793c1e2648d8e9e0b15242b54f038b1e1da43cc4f01862a106277fc3ab06b93bf6090835c9df708f41ad4ef98da61a8277bc5e90d513bd617683f69de7175c3504ef18ad21e5c3d94eef8da21a82776c5dd0c993bae3ac834c9dd30cdc1e14ee789da13fa772c3a506c53b8e0ca81ac9dc31b5419186449dbf0cb41e6836c8e871e4c3a14edd853a0f0a76dc5e90b693b662a985cc9daf1b5419184189dab1b543504ed3825a13fa768c5570aaa00b2767c4ed0a453b361f08412863f021c04285b4861b0c3418f4ecb8c1e031a764c6931d8f38a41fe4ec5825e0d82761c2ff05653b062768ebf832a149275ec29d0b9d3aee14e83bc9d73083c1524eb7810e02147574eb58faa1eca759c31508253ac635e83be9d5f152c2db4ead811203840634eab884611ec2304ea981ca38de0268e048ef71bec3bd445788ae38dc0374ea7839a03bc3984713806e016c066809302821be638986f89d4b15642e64ea3806a11bc22b8ea19c6e01b2620cc4b0b16310274fc51d02193a762ac86249d3705341ce81529d33108c72b4e9781a200ec0494e5d8bb2397274ac6ef00dd396e0268e069c9f189c72d86248b33158472745938b2616643334e9389da14a2748c0c104013a3e17383289d1b10bc21686669d17103c3504e89880e1a82743c60d0d813a1619a835a9d07120403e4e81898a11a273fc0491c0d39f60eb814a9cf7154c2bc4e798bae39de30085d08c83190431f86a09ceb031426e4e73839a07fa738c70d022939be1fb8e6d867a0f0a735c5df059939a61ef80c69ccf0b9c0ec8e3a9b2f07646cb4e658ab2174a731c41d08a9398630180c69cbf03f40a941eb805e07aa718c4c91c610e061c0837b0ccd365e17a8d969cbb154c2e94e5b8ab2169a72cc5d70ba5395e26284609c631afc7184293855a0a4a72ac34d0ea61db41fd42c5858a1a82719c02b089138c617a86269c2b009c128472582861c940c4421184220942379c6f300dd37d607082008fcf00c472947e38dc21d423f0c18104011f7e0ea80fd02951f5e35f82f507ed1f3e0e582008f23038470346598f2219623e6c0311ca601aa37fc5db05950a4e01c820701261bfc14947cb81de07ea3e3c77307f9109e21484270ccd1ade17a86b707ed1f0e07784dc813f012404f438d8e6a09621c2c3850cbe0e323dcce1508ad025e04080968f6b01746fa46db80be1b6a0a0c1b502811ebe0da8e328e3706d438d406f80b201ba035c05900d501b602c806c84b3017412c4293810a) (ReplayFast.packedGroup 6 0x2fc00f800f19ca112204bc20505a62eec04b86fd02720e323f3c4e30fce06047e287e7015234762358fdb00c2301a681c5ff0b492fd628f819c85230a443a08f4297e31dd473847e7891e001c22b84e3030205545f880d300621f9c0354bf188e2338a394c6cd0d41138e271800708d602fc056847117e108be394822e97e313746a147cd88121a8238ac5071021001e03380071a791c3e38787148a8338a434a400788d6115c2a087cd1fb62fd45f88159000e100c2fd400797e2019c0328d031ac2347c6a882d301ae001a679c2ff07fd30066ab84731ac12fe613d857a97eb102c2fd47cd80ce337c05487cc97e3019c0318ca68f9b123c2a0845700c6019c65180f502ba034c3e647e781ea05743f34bdd819a02525e6c4371dcd2f262bc85fd8cc213fa2a0c48f00c2019c5fd8be70bfa06045e680a98a8202a22fec06100ce11ac05d80ad0a36002c7ed8bfb0a823f5c5e6445788d602fc05684dd08ae17f4033806117fe23765fb846d180d1c0e793862e8bfb237423985fd0e052eee157809291bb17f422b80671aad19663ec86948bfb11c4237845708d6196222bc46b017e02b446e84fd0bfa13f422b48dd89fa019c63848d5840a09623fcc1a11c091f962f7858c837f17bc1e68f3e800f06fc003444d8fca376204bc2d3040a0abc04b8093089a1bf439a825a8fef19c43f0ce171b911e2e0ca8fa48e9b1a1c7db472f999a11c466545fd88e217f2385c68f0dc21f42383c5510af51c0e23580bf015a019c26e8d608cb33f6c6ad45fd89ba31ca2d4c75306a516962d4865b0b4917ee05d80ad0fc113560178df0899f11bc698448f88d63f6a054c06700c21fdc0548be71fe63fd405480670fee01845f38063192613540ac803101ea394c030806717ce00c40318c9302b201aa054c7f700ce018c054848f194902a63fb84cf00ce31c426a87f701521fe40aa80f5091e01940338d010062045438886f51bfe1d34679827b1a39123e23584d3099e02fc05d85350a7613b427f801f001e237422486cd091d133e0bd87f8891f1a842ee88dc86cf056465342d99f2e1a5207cc66b0d4d02a626987f700c2019c5fe87f500ca2f5c0318bc3099e135405f80bb00ae007c3fc815502f606045dd8bcd01ea06d4054853b0d4603e438387030e160d9c1b4878b0e5e2fc435f8c010bf617f42d6854d0cb213a4247849b17f103e6032806700c22f5c16f82dd18021afc5f840a980c2019c0318bc3036a03d40328bd701520b6416e8bdd17e20eec07c8bc88ff311ac005851a8f6b08143da47f789a6237423884cf09aa01845f6800b1fda0184032847117b63f8c23580bf017614ec28d815502f606045df8fc501ea06d46a987f717ea1afc606858b11a91fde02b836905ba1c1c3fb844f0ff1354e3428d529f9f0f843614fcd817e007c6da485b90b621ec114891c9f931d4c1a64fbf8a9215a27dec2290ae13ebe05d80ad02aa080462b4db58bae126a3fbc7f7015130167f98be689c701845f6445780c22efa005cfaf09c6002c22b813d0a2622041cf8fca88af138c6da400b89c602ec7e780ad1f5e05541008c0500c631fa001c00b0006115a6dac513116530162898fbe89c702ec7e780ad1f5e055410084e3017e3fb4602853b1b6a3f347e28fbd1fc604f41cf8fc89fc7018c0308bc69f9b019c0318471194e056c66f4faf9ff60ecc7fe84e31f9a3fb4602846b1f9e02ec05682011fc6354c7d780670a86337a7fec4e31f9a3fb405f80bb0a753fee2718fcd1fda02fc05d8fb30a753f367e780bf017a02ec7fe8fb31f960fdc7ff88bf1ff63f3444b4fff81763f3c05e83f7017e1464403853b103e20141e68d2a9ffb0ecc7f2c51310113f3e1d88fe50da6145c2898fcf10113fee402851911013fe62ee85789fef0c7420c4c5780c6018462b4ff589fa319a7f9c47108e634ba7f2cfef0a263f927f8c5e11b493fbe341839b1ef13f963698fe507623f3a7f6c06700c23fac6b14fcf89c6018434e8c051f9e3fae2388c089fcf11c469d4fe591023f947f34fe98bc21a827f3c0631f160ec46028c969fcb04f44594fe389a6206a72ac32d1ca93a8e20e8ea28fc71f8c1a64fe19dd63c12708ce11060d301605f80bb18093a762d38e9d0b513f7e33985ef1b6d301633f853a89c702fc05d84e30a76301262bcc5118ae2ee403180611fb3055c5e04c5780c631440308bca98a3315c0ad815d18a1315e62b8d0582b231e2672c5d9093530166828155017602b47ef8fd71a0a144c0308ce51fb63012672cfd902b633927efc5131fb635027eec15b199d3f6e05f80ad09b93f660318cac977b018c0308bc5177a2f3a7ebc3b104012ef60ab8bbc9fab2fac64b815918d5341e6838fd39ac6162c6b64d058a2e34127e7c0671a75341627180bf017634147e58fcf1ef219747e8c53b10263afc3ff4fcf900a138c40f80bf017a02ec40383f71f9b0f3429d8d2a9f97019403186831f8f0cf41c54d0589c6207c34c8d049f830f346eb83fb1f771dcc3f84d0580ca01841d58f8b073e200c4038805065a0f3433b86ab0fd21fc43a98773069a3f041fd44e38a2e202c7e381e70cfe3ecc7c5839f1f8e3f2468284e3114a019c03180610a26227c44b813d1f75138e7d9867f1f160e7c7e38fc91aa602fc05680630a26227c271813d19553f260f3887e9f8f))) (q (q (ReplayFast.packedGroup 6 0x43fe1e68d7b20c61f4429f8d7f1bad3fd62ef86a10d9a424476089fd067a177c276808f091a20bc8108ff513e943f676089c09feb1a24844866709361574059802d1fea417c87dc4ed21f3014c87bc04f09fd43d62ee9052a1e717c48538df71e7d42ae2ee90aaa1e30cf43418666a1cf439c15246ed8bbe1bb2372c6e50d2143962ee90e4a1df0fdc1de50ed867a0f12851c3cd1ca936166c28f8ea04340848534a4da14e37dc85144a18d9a0f843638fd70986183c52684a09e133c2455450eba1120fdc1de90e98cbe1682873c55720654396829849e9e130f1c78450a38be219cc353470b865a1c2a841c2672145293601582a4945b28b4526813d12a9420619e83c321020672802c19d21060f02800cffd200a130c8004fed9f9a177c34f808f0d8e3f5c261860f1fda031a2e2c67f202e40ec360849b0b8a10c429283b90ccd438e1f08fd6a1c30c8c32350df867a3c2c1ed868307360bac1c350dd8a5a1a9a86bc44f21ad436e0cc83f10a4a197436250d7a1ae1a4a86cc7690fa1435e3ec87a50b1943562a4866d1b0d434e196867b0dc14346192864ca19f09d434e50cd8ea61ec483d834ea1970f1c6f350c98646104a863c33d218b1a241c5509b8d12426a861c0c103f143061148e239c4635ea70ec229065a387284ec28f213942fe36887c0a17b0bbc1de47b7864a1eda3e0c6830f8142ee1338e34a17319fc360456f9dd615ba850d0532142126a85bc04b014942d617c8646a16727f485389f4a16308a4857c32d069942b6218864aa1571b4432150a98e0e16941378646a14f15342f885b0a14b0cf41ed83bea1471a247db50a1896e130c321509f8096381284ecf031d5d426e13385a6a1330c64842509781ca381257bc66f15ed1e4e3c985b6a12b08841a65093851a392c1674649896e130c324509189ea066c292508f8cbe36ba846c4b70935422e1f686870d89422619e8f1aa10f10ac25f849a8f8f1f1c3f8508584820b22811c4252045420e0ce8e6e9faf3f5c3625081867a0fac1de507f878641f61de81d10339388e1968e228b5316a4349507b8caa16da83cc11b005941de0c881ac9bd337a434a5075827a3d22839c1171c8141c618c864696e314b45b8506b802e1094835506f872e0e12836c7b30f2e3e3a835c4ff0a2e41a607f8132a0cf1b2c80b48bd800e22f2832c007112d418e1e68f24a0c30f1c1b5472b8e561a4a82fc319059d417633b83cd0d5107b60f680c6a0b706340d5505787da415a82cc54d0cda1c2a82bc6870d91415634285aaa0a710cc2128578a0a340fc814d0290fd5413e2f78d80a09b0e24825c1cf020a0672824ce230d2940661f09018a08f130c31250458faa1a52821c55120794106269862ea07f19cc2f786a6a07b1a042d04b318bd217c45984c9b827a326a2a0c54107fd16a62d487d2a07719fc743503986360b3a80cc6cf203140de227858ca06b17a438a5033841e15fa59ac315059d2cbe5978b34a06317a46c0502f9db617a4816c7ab0fda1aa2815c24d0afd40a63ea8dd8a04f17bc79f5025838e031a376c31d0dd9408e120857e90c7001c43150219d6a3e4a80fc2410b0140761778646a0373ad476d493383ce24ca80cc6c70d8a1a1436d447d88fa169280bc67f0d8940561778624a027075c0a947e58ce61f92002c0d70009129620f84a49e8301747a04c01899a300222bc5db08ad34160ae8d04a023073429d462183a618825fac1d317e92f7601b8bdc9fef1b547fb41678392059a707c2f31c1d403e1e68dd68faf07643eb414180b605027a1c6cf1e853e3619b83bc9db3176476c412182423e327cac6cd1f2940360e98e9e9b77171c6dd4dc38d96370a7face05009a3fd2805c5c30582400a3a1c5dd0c561d0c46850039fda400c703500980960942803c49d093613b421284fea00b127424d84311d7d400e00a8017054a031424d50018d3e1b04363865d077614927ffc58b00053ff60ca8ffb8a4a19941e14ff5802e0124773849e9fdb02c405982a50056126a7f1c4c91fb70bbc0634fd78cbe0ef27e2c22905691d0e7e28081010a237c42585d70452236415a87431d6d3f162ef88de9f6f0cf41c34f978d023e2a7a1c3e51f353c0e75a86929ce3198c2d34e538aa617642bd4e298c6a3c9c34a4e1781aa000a6fecdfd00d937fe19b83be8db7130c17785c90c45000e00186da9aa319e43378675175934c6782856b0a962d82600c471180134765978b330bce2ce2597c5ef0bd22cba672c68917b715442d04bbb87860ae46d84bb7903e360440e48dd840a0b7412c480b89da14923f3c667084e1e362ae802c8e2b19ac05446ed8daa1922175c21505d51886260851f0a71187e0ea83f689c70834136448f8c3e03143104457853a0b22206c5491e0a17bc781440b809a02721c6c66d0a923e5c34840978b161e32003c097000e0e3404b8fe2871b018c238848f1955025e3f38457012e05641c64097800e025c23580611fb6237204bc09708ae102c0ac8d1c88171f9c1c6c007071a1c54005438d8fce11ac28d40a98dda1a9a04bc0a9000e11c423584e3012e3f140568061003e003c1c684490d4217847038bb6812f001c3f3845709c600dc235801f001e10342fd838d08161a84405844901a211c4032806100ae15dc5ed8be1012e2f4a206c4711f890e3620685fa8273) (ReplayFast.packedGroup 6 0x439c1e381d907c214d40a980b309462b9c46480410222048c887913880830d1c887913317e20ed410081af1c0e25f402081e71a092fc6887913302aa2d4c55486711af63d2479287d30fa21f7402d80f503d207843a9875b0ee642bc1b583fb007a0b4c5f8503381521ca481984ff0222046c091812d226e19fc83390192236231c1e383ef2256199c1958ae722730d3c3a9876d07fa079c4be5137815240cc89ace9b2269423e847911aa26b13fc088910f22670d3c3ac87dd16a635ec554511f87c21052887c32d155142562698d74a06702a474d865d0cc2446c8199095078e2b9c554897d03ce0ff488f876c9a0b34145e54df5835237d40d650958cca1974887503381523a6c28b90329ba3048c0d682ed1ba20054703503396a62aa433886930fa61d4c33090949d370cf41f6868721c20ef40c69133054a086c74d9032a2670fb419e83bd018a0bbc29a9056a2630bfc1fd512f85c60a92896cd950a6a3d1c874c1d321d144ae2aa85511b3e188a887d10f0d9144a636783e11b7e0f04893c2ef0d85449621a802ca2470cf41f68687219a0e3a873c6650cba0ef41df81d30a6a031426490e70d3e1b0a74dc4f10cca19741f690e1077a074c175838f1d363eda890c3bd1b76199a88fc753212b0cb484a510f877a0bbc887511b8d9e0f8436250338cca198484583ed0d3e40cc1de510f8cca197436283bd0d3e439a394c5dd0e5102a605490f589da3cfe7a88ec1032a14a426090e90a753c26212849a9ad337341a740f98bd203e2054c5330151231e1a185570ccd02a65aa80a908823cfc5a78f0909b6111c220843f16a62d4446388cb163617a42698b3f0a5a35a424784f70aa21a0488787e69e7f02a42238441087e3cfc5a78b51163617a48724f3f969e177476a866b15ce231c87f869315521f4c3e8833d21ea1ec46bf8b4d179315342f88f151e7d02a60548f0916a22d3c2f48b3f0a5a19d435387ed0dce2d4c5e4869f223618cc269911d8a262c6a88dca3d05f20bfc5738f8b0762197432f865b083213fc2be819f1b612f2646588c7179204b483c85789e1344445a940a99e1219ac5a78b510bd202a488cc52d167d445e0fa8416a22b1a2413385510b45377627386571bb93c262ee8ed521fa2d3c3358ae7169a15342f886930fa61f443d88d7f0b661aa482e828f1e11444e195834ca223177477750bb8d1242ea83cc6610aae155483c84fea12b42542be4f299e523762887c3450ccd44262f7862ea1eb0cf42ee87070aa21a246d88667011635e413490eb8b4e168c2638460a1d303040ec8dbea1cb134c381c7031bb1438e0888dec9bbb377427f43a18d060cf41de83bf05d606340c883a085671d1c3b783fb07fe0f1c0ed83bd035e0a3c04882b2a1c30cf41f683bea19f0cf41f683bc8fcf00b41a187e6a1732d9c28b89829b6f134c33985ef0a5a36da855c2291f9319ac7e450a9827a0ec464b506b884a127a80cc6cb21713fb680c86cf21c5395617f82291ca937a66f483529f9337646c387d30caa3f226d5c19f033912862508b4f1d8212844fb45c58bbe1a82250c5c50942127424f8513096e130c85584331b5640f481d848d16962d5459f8b1b1fda2d322e2c4a10da2171476084a109da14948359087093612dc26190a90da21a042d290cf0c8d42a6276852509423b04835849b096e130c8558513091a3b044f98ec113fa27a44f78fed13e90e861c78fb707420532781c3cd1c41128678184a116a54276091851aa0431a242ae866689433c0c250849d0986408472383c707c2127c2128431138613fc0918ae71f3225f2810cf03093a130c25b90e109423c0c24f84330862127426180c3018a36ac24690a916aa19ac84e9020a15343942508f03093a130c25b8dab0bbe12345aa8a8b0cd642a48848a8ca1cb1284781849f086610c4015849d0986030c0628dab091a0a94810cb55204243ac54650cd85d60ef2840c33d210242ce07f83c2a00b43a4176c3c3077e0bb415244a19e06401424e84b709861bb4250849f0056127406284b709861bb41528f0b084a10c487284ff02221bb48598b550cd616a434982290fa61d4c1a7832d145542ce5af866b0fc22b02802cf03093a127c2188425200a1b348458e870986391c1e38669091a1ca42ef8ae709fe044434985a9219a1f4c3ee87530ee60d3c1fd832d055228aa802cf03093e10942198431093a030c062848d21ea401427f8111221e177c85986690cd619c4333833d1569443e5aa8a3d0cd608a42d450058052443c1479004a1eb3c0c87a849ea16713fc08890cd0b520a3c11090b3059943d687a8b4aa21f27f433590cca21b04442d450cd89fe044434990cd0fa542ce27f811103461a4c1e187d306563f0a853c66307793c0e7818ec113f53fb633a854b0be2429c22787b30f3a1632781cfed1e05428621b8d849fdb3b047f689c09feb01442244fed89da14940cc8ed51fda17742ef8ec113e627f4335854b136a08a46c34fed87c23fb2781cec113f63fd476090870bba123482990a109361b3425b84c313fa42a43358f032165442e2ab82350af5442678190a6a20b04d40f3815ea1fb17747c44ff59d8227ec7fa8ec1220a43f2883c39d210544164f9854b136a27bc114866f1b0d440e08884fe9feb3b044fd8ec11fea275c2ef86a10d9a3b044fe91019392)) (q (ReplayFast.packedGroup 6 0x25f23e2c3a11e8a2d52356c22922f9129678c814f004e0eb61a282ec807701047a28b4b11a600ec1d08f4515ce2d5459f8a3d14ee2d4429682290da237343e08aa8856f04440af403b87423d141d68ae716aa2d3c53b8b3f147a152c2f482290cea14b417f86a70fd21fb43cd87450f621b9c79582b70b6218cc820803a875b3d1457383ad1e8a0e845aa8a3d169e1f1459f86750d5900ee01d84a48d5b0cdc17f85e90d5a1a9c31987f10a861dcc67947c585fe14b429e8b750bd218cc3e287731eed2dde2968b769eef0bfc8a1898a9b9b403c6e690ae931714b44c54f75a05a3d662a585b29e8b0e8487a4eff9e8a0bb251fc2291eed234e19b812f1dfd22766ea8f0d069d1c763a9871c90db1b2c6e184c9202d1c7e260853487430e84251819521d10e8644e83a100822d2c38f8aab11a606542768ec1065a2d04294852f0a6219f48038517022225fc06f886d069d22768bd83a10d1a227453e8a3f217208a48c286531eb1227636586a107421c7c44e8f75032a400429785311ea213b42949087200e126c28b8111005610cc06f82ed078e1afc1959005069e1d5c3a9879f0eda37544a58981230f08a47824f758a962aa451e8a2f865a08a47ba489d8d961a841d08ae7113a2a5c0ca900109da0cb457285310a5219f428b8a2f01be2594436c751078e04f43ad836c8e3f1b2c350917b074229dc5378a6310da065480084ed14ea14bc2988529200e145c08880df12b20f1c0f3813d07fa057c38f876ea1732d3c55791851d821d445a2852b0f1e36e485c5185947e42c45574e93832a3a4a517ca2f21622a5a8c1c3b31f6546060ca9002a2ff109c224517d865a3f828bdc3ab1f6545e67468468a2ef178c3505175816614ea800c1952002149a8b9c0c309b945c62648534a2df1b3c29a86c6a2db04240a7516b8d0a1b0a8b4c0ef0402030c2705167866e3bf61d48efca2cb09142be51638bd23ca28b0cd7f1791457e095824f06c145761d88ed6a2b714b481f51598f22455e02681aca2ab17a482e4ef587863bd41df515385fe18c28a8c4450af90e861f683a08ed31da43dd4f1585c60ef2356c7bd0f761ec46bf86a70d5a193c78a44a387c2128a8a7c4c10935453614785b2a297183426b8642a25f083c89751498aa215f28a3c5dd0e0d45162ee8580a287079c1ff479183521e440d651418bd218ba89fc047050d1cee2a8873aa27b091c2c0513585fe1b92894c32d0ce20daa821c08b003241e272fc0a1077937ae23085a49947022c01182ec8ae719ac338866d15a501060208447088210fc2b98337025e3d541b0823b115e37aa2b9c0410ae613b476081950a520ace2608f088153134c5394041a26a02a415991350e52144c26d85171b3619fc020857309da3d4476081950a6213fc29491291cbe421c06f86bf208629fc53a8a7312b2298c53d84d3027a113c65150e98cfe0f8488d8dc3099214d405a90e8a277127489cc4c10986406289ad135226f0cdc097824506c144d6159857309da3d4476081950a5e14c427f852921c2048c28d849b210e00ac00f855505da197c89483b501be0fbc35f80c70afa168427180790516399c245507594ea256483a8a62a26715342f385b2a25b19c43378a64a257427427f42b3a1ea0aca891c4c10a750ace159857301530cdc097835d09fe3d541b083a709de13c41278d89015a17ec0544a9195222a162968a8485670104159812f14ed439e0308067015a02fc873510f882a09ec20b4573808229da159c2b30a3613fc27884ef0cc23d542b980410afa29dc11d824f1b12367c0308067015a439e270848aa00737d41df8a99839606a2159c4ff0cc213c42778f5500820acc2be4573808217742bc85810cc2198c2ab855509fe36c408d812d025e022c438802c856729dc1278dc71b12060405680a99c0e06ba020c0a900820acc2768ec1032a14bc784852885670104223843f01521ca415986cb0cfe1a842b984f70cce13f446383451eaa2a646cf8deb1b2a400c80c5079877e0f0404680a085670acc02084410a3540ce045808d0781400e05e8fa90c453d1e2648d9485670acc054804102462b9c36783e103e606bc20b80e31cb50ace0208447087e02a41fc82b30cfe3ecc27b84fd118e3d5454c85fb1bd50ace02084410566146a74dc0ab016a08047a34deb814200b46e8c19105d9366e870819121c2448c682c18d02992fc63388aa895d702cc29a42b382463d54020843f0882111c45780a11ba20644159802c915f001c45742b3808213dc054872902460d0c463866916a61a4c3ea8b51147a0bfc1594a999eaa06bc0d48e5b032202b401640a186860d14016404181521ca402084ed1ea23b040ca852f0a6213fc29490e10222048c096848d0936421c015801f05da0cac32f912901be0f1c3eb80a120862a641a787570f562bac5768f8515dd2a661a787570ea61eac3b683fd03ce26144c18f8513010286870851b014237ac57886930ce219bc54c40df9b7e0f040589003040206aa050c3c707de031c1a787530eda0ff40ed81ab0142037c2454041a06614ac0208d9b00162fc4463912d09fe04b408d80b9098213146cf907908692fc605480410a2e40cc33090e703b20f8429a80b309f208040d78e07009615f2020c041226a02a2251c3c1077e023432f9128808340cc0548e9b09e2) (ReplayFast.packedGroup 6 0x386a8fcc23d1b4147de2ee857a9d97183476551f5882647ce17480eca073026481c51f1816202cc31251ef8182030c31251eda31e06ba8f5c38904e20e3a8f4c0b50a763daa8ebc1450715470632e865f021d410e045808d016a02dc7379042a367177488591d704820c6484c87070b0215ec167808d0aaa154c0268099238246cc00d91aaa3cf1a2413390eaa3cb155421f8578a3c71774223913ca3c3155c11a825f067e087a8efc38504de15ec8eec6630cb60e228edc25f043d470636a91c08e471c8c378459b8b36199a8ecc6890b4d475e2ee803b0aa615e42bd8247046a10fc76a91d5115e46ae05091aaa3ab3d540918e9aa35735e48d5802ca3a7155c11c857aa39b02c47484fd98396069a78dc02d032241e25c0cd51170131460e58ef4823306bc0d5811923992f2e19a8f1a977331445e58fd91771474621f84ef09fd473e2ff85cea39b022c0164d37811602341e14d279a4e34cc3528d36a397468432351bb811e46ea8e4c5390c42471e0ec83bea38b12ec29d50238326408a8e1c2e305d2173a8b9c0af22e547068cf91a10c89073e0e7814ca37f014c2bc51bd866e0d720a5c1cf020a052a8ddc4250059050e07a8142a3730e2c1c381d502991d563aa834ca0eb1994331907481ef0b6c07b51b7a24614a28dac2f50c51062e0c581a90392043a76fc6771dbd1cbe3978bcaa367367c01684dd017a46628d7c4f5032646bc8d8d14f0a5146be29185250936064c6cf51ad832a13b429d8524a357046c0c8810f035205c4801519f8c9a467c32251a98d12467433351a78716469608486669fd7358c7f58d66a34715ec33185550aae0d8408c802c86730ce419d802ca33b0cfc8ce51a1816202cc314519f897a13728cec3410059466e25d84dca33318a43235189a31237d268accfb17d6345464b871b199d2de62968b78a32f3e1c1b083390059444e3a99112a32b19941c351938d16199a0c7c18f0a5146463ae87ea82071a0c8c541018202040c33347c58cd61f128c7c0b3018608028c6c181035d462e1a0838683db07c40f65189839a06a2893c0990355408e27a8524970319b45c04ffb8aa6176c14e85cf224e408c0ca8ffb07820bd435f81d91cdd46162698b1aa24f154c2ed829d0b9e174c261808f221a449c32f9023032a3fec1e08ed51b2e3ea47185023853a154c2ed85d30b9e130c81184989cd30f74734517d831a0f02893c08f07860ef40c6819507ba031c00f8498a21b026418d82caa08341041ad5005a00a3bda87ac3cd1b01437e21b8f8e95b719ac3388adaa19b065429450c9816202bc1fb50a184420a0a83ac4350141412621184648b63152c2d850378ae61a3a814c3a31dad408617383f6a00b3c4c7ac4fc984523cfe82486550cb13746854835a9b370f341fd4abd878e3c92529c3e1082e18e43614a3f8bce40da3e2c6750cee2af2252c3cd0f8e41720c3c3f1031a0efa06fc3ef0c1e1b0a020c3ef224e0ef201dc0df008200ec25281871695129606f804121be2d2a01dc04101be2d2c01d80df008213b40ca90df1d7e4384294832b0a5e401c08884a5069e1d643ee8d7b155512962768dd101be010453c403b8082037c01d8b5c830f199479f40df81be129419e81870f8a28fc56290c114a528fe19e832b0cca065475f85290982401c0888ded0cde19c455d47c581be00ec5b3418781be129419b8a7c81ef03dc0c340df947e129419e866501be3f246cd84a5066e199406f8fc914ed037e06f8a3f094a0cf43e280df094a0cdc53b40df947e152c252833d0686198c1958665032a3cfc75f85290a5e1234803811101be0d3c3ab87590f561f742d88f930bca421c8028d7b1559037e252833d066e19940ca8f3f1d7e14bc2949007024614c47a88a3f0656037c1e390749f9306542518f3e947f28fc01d8a40947f3f24252832b147d3f26252833700762a023c6c55b0f193cae810802c9dd706541df4e43844219623f7c675027a403c3f7850c8cb319642b54e1d85aa03746f94def872e34126cdceeb1479341636a90c8994740a471044a59c3a43342528d9b0cd6437c6518e4314a61a4c3e987d10f6235fc5e48def14a20f1c3448267077e0e3c71a8d049947328c1148d9b1f9243326cdd0df1c3a366c5aa4eeba1822aa270ecca3219a437c3e2c7c514792fc685084fe8f8b2fc411490f51c3a152c3e284e70cae13fc21b8eeb1e5538765f88e1d15891f163e28aa8a1eb2fc48864ca39946437c53b4d7585fe35d42a183fea19b43340ca803b16a5433601d90cd16a543a60f3813d18f1437e0ca90cd877e13b47608f3f0d7a3bfa651cefd21d204bc1ae8393025e0d846d8819506ba1294651803b21be19c487a8903219943d6097836104423cc286fc88b21bd43a601d812f06c236c40ca8b52a1bf0ea4866c243046642a46bc84ff217310ec28d50a98466090c016506d8d12099c2ad845b0b4d41066d8819f06b940b61108da8a02f0bd417885a4a0031b343038f950c8a399c32146598f3e19627bbc2a91eb10b468368f5885230b44148470b8ce21c2a7b0c28f0bca16ca6cdc3ed0d0e366c1ce87e29e8b183429a4dd1832a37fc19b8eff0d7a3afa5bacf610f751f8e19e90cd1f6d1f1619687e2894b009c6e843a18d96405c4368534807700ec3e28f45074214cc59f90df0a2e12942968aa92152)))) (q (q (q (ReplayFast.packedGroup 6 0x2407a80bf017614ec005806d015a019445e80570a2a207410081e71981015e00480f5001622f428a8421001203d40f480bf017614ec005892d00da21ec3fd80ad00c6018402b881d0402079c5e78c7d199e0564913813d026e0ed462c87e90d120ddc27e87531242335466c835308a200d439b41e9801203d400588f281eb002407a88f30cfe0716003921a81eb1084004806d017602b403180f5242a1a1c44981c503c3207410083b521d1071607a8009022b145445e40f588420024036867f000e486428c86830a5a19fc44a80bb015a018c100921f03ce04f434c8c7880db22a4005867f115a14b444f4009884201b444f842100da03d4403886100121a34334852d115a1a1c43f83b5065a438c7d740f588422044036c0f5000e01b4434881280db002407a81150cd201b434987dd0ee61a34210806500c205540f383ff05f20ed47d78111214216a208ac687244503d6004853f001214ac07a81150cba143a08ac0090a5a220c34388e481eb0024036853d0cd2001c295865d06ca0cb46f6811109fe03d475f882a81eb1a3421080bb015a145410083b509063332036c0090a5619744388ebf104900262c48421017e02ec00486870a7622641b286690d261f743b9806500c6018403683fd07f6076c17c8d1506ee33fc5f9871b193901b60328063078e0e741c24009800e162400485151101002641480090d0a19a434987d11afe001c2c4900f0a2a22fa004c6690d261f6c41488050fa21e3c3ad87d30ea6001c2c48155106a218c44088b90fe60cb48578ded01ea002403687dd0ee61f6c3ca81e90a8a03741ff400983c204fc1e58009038903d607a84eb0a1901b601e800700ce01940308057022a1c3438886f500da22842858bd709d21b62450c45308a23eaa437c2570b1d20d628a85889053162421088118a2a4192402c8350b111ff644f83cd110d1dfe64b8fdd17d516262c480bb0efe108405682010cd2001c05f86a3017614ec033806500c21f8441491ad11411f86226871505c2079c6608cdd179e1cac259922b1c2d1dfe2c486a30cba02fc05d8fd08b131a3421085890efe0ed43f08faf10211f862c4877f0cd2044443787e1110d1dfe34388f48b13108405680bb040219a405f806700ca018c03085890d121a1c49188ad0a7621f43fe881f03ce001c63e8cc119ba2f3c395813708a2056406a80331bd116263bf8421015a02ec100868d017e0ed42c488ad0a76207c0f38cce8b1319a421080ad0176080432f85891006201419687ff1bda04448c045898d0a1a341da865f0036003c62b8133116a162435e8eea800b12cc1028004916b018c43090e910bd1dfe21080ad0176080434680bf00c614d448986850d0e0ed42c4885f192e04f4401458980ce01940318061192e34ec67d8beb199e14140ad88170b122012210c77f116a244c45a8421243a019c03287150bca169438a89010bde17c4484890311df1b5477948b3800e22ca45ac77f11ca4874346877f116a1a2c210844d078e02fc05d877f0a761974291865f00ce019400f83bd0b4a23ae2e4849a916b108490e806500c641bc1e3844c905f07cc09181848eff1dfc05d80bf0a6a20bc32f865d219a147c6d7480980ce01845fe858b18151dfe36786850176006c84783e11fae1b1c7e6819d017e02f435085bf0c46171401d4421a43a10843bf88090a56001c7e688698a2a22d241ac0070a2a22ca404c6850a56197443488eb106a48d4007801b026604f40038817101213fc21b8441071a2052475c65f0176006c0ce8dae90d31a1c2958869111614ac43488eb027a204a434c65d1d7d1dfe43488c0884310843bf88698a5a23923bfc4210cba488c295850f8a4a065441a442190d248742878687110e0cb434288ef0d9e1a8c29583f90cd2019c03186931e921f643e883c70f4a1d6c363836f0bca095c2108589194d10860e180070ca648cc258842108aa1dfc3b283d8a46719a42c6450f8d0a14ac2878fcd1201143e90e852b10d219a491986930fa21d6c3c7850f246e0cb41b785898b121c2a91bc687111648d6343865d1d7e209a919d21d0a56194c32b85011f9a1a1c33480bf0176222c6be8f490fb20f1c3d2916f0bca16327e6c6cf0cba148c3508fcd1fd948c629e862ea45f1454431522d8bca1c52915c58b0e2948a60318369192d489e33486ab0d4e0da42c588930d122482912c46f1ab5488e489852d11d548860039218a43f207c2968810a43b001c470800b0cfe486e2899219916614b445f4ee180c20c8c0328287001e007477092070bba094290bc31505054856496852d11e5484e443852d112948463188f279e4e1a42907c15902ae2f4274ac6630cb60e2a019c0330db23a52906c0d701b6058a000c5070001482e3668f9aa4133d64110828f0591481e2ef86d5063a1912902c4411ff1474e033806500c61a248ec8663071d473e3448fac8bfb17842fe857ea23f3af414e90a69d7b176c75e4ea1886e133424547b988823e2239bc2050e6e2372206c67308191ebe367911e8e33175c8e740df8d9a037a18dc5e1203d06ee2f091d282cf03f40b34009836606ea002c58b0f72025a000c15b000a11c438c87af00120004750430b86360c2c06352038ab61182900c04300f947fe342861d0d8547f67ca86070ec2399c32251fb8af2442c7c14e1b81de) (ReplayFast.packedGroup 6 0x188c26486c4920712e42334901872e239613382848c6b3eec7c042db9e4e18d2149c2db0525230617a86249173009c09948b589823e7226fc0af0186137a456c4b71e11223e009888e9153075c0a848a580a600b421f8824914302140418c18913f15d44124897840e0aa4182488f80521122446c94103ce277a43fcdf5039206a20e7c105039d21f60218da690f7039c100487582a2053c057801300f921c625f842b08d121a6296886193b2079c49e485f93ce079c4a44717900e14a429282b30af904e62ec81388dbf016c02e836e82871c5c36f84e9028505ae0b5885b81fa053a41ac1d502a120be06a8e1100dd20ae35085d7007520a61108e22904b014c1284819875609141ad865f0cc61a7434f857a88ff11fc1454813866e36a2408c5dd08821602404c12f1bc1201e33085250a5210cc8a7421d843a1aaa402c4c10931200e2f78f050e221e6c1e387bd1ef91fee2a884410af91fd613386890fe715642d146498c92180c2e647e18952070c70e479f87c610423b1c3c704a60e1a39bc7a50fd91cc61108f048e37125c29146f38de618c2242c3230daa451c32686450af6160425e85530c5246841798285050e0ebc023848500f91c468138dfb1e091c367cb83b11fde35cc1424701873207cc20846f98722378237ac3911d091bce06e84a91be517ee2a5879f0f5648242b545b58daa105a2c4c053237516162ef8ed48adf018c83c81050059143633b8dc11bad1086150829700750f6602c8700873703ac03081d90e6107a65ee86f9028107862e490148273154c2e7406d8732374a02bc6010c8900ce30085ce8037018c030882e8013230402b8003003600242898862801301b409e86cb0012002c29586c5078e19f4003832d06da1d743b785132236375444b401b80ae0d940198803103a35f43e9875300360ed4857822100ca0184144401b806620746be87d30f621e6c28d80091026006c0338065088204e440a85470a92169c40b401b89da000c36780090036003c27f813307c21a8486681950d8612342de83c10bca206414785b4827310dc2208569102900ce28d805700061a8c0048139006621ec6be87d30fa21e6c3c7911b0a5636e432981e1086e11042b4887483c307846d2416381aa01ba019c0030d46015c09c86cf0a360024196803302c61a840f0c06100ce122c87386371dc1058e21b8441123a07840b1856e83c3019c03285470a92169c490416380ca0184110885b062a0a1a019c057065a000c35181390d9e04f433e8007001235f47a487d10fb60f1c3ad878f0dd21e54362836f0a5636e427584e903c2058c2a280d71c461fd401941e180c601846f6815d178d04e609e8365000e02ec056806500c6018410083b518ae22d463c8bc1190613f419681e703be079464888a9006a3d2416e83d90de61d8a036c0071fc9015e001874d1105000e004806500c601b44608d7d0fa235fc09c887d1c420f1c0018fb510bd000e09c80bf017614ec03688c110fa48bc401852d1afa1f443c78d7f00ae000c32b8db88273230403680bf017614ec09c81e1084207a40aa817b03020e74909839b112907a603688c1001204e40f084211afa1f446bf868d017e02ec29d88e50a5a40fc0f48715111e0ed42f28ee0884335f43ee8773017e02ec29d8421072e0e742fd850d103e248c45681e707fa143e1e391d28a1b001c337806700ca018429687150bca071445287e1102d10869098895111a1c542f281c4880711042f08f8883d335f43e88d7f0cde019c03280630a5a388438a83c70bca0e3c1958fd303d10e6e916800700ca018c030852d0e2a100c6428cc117b20e6c62f440380ce018c2c5880919ba3294637839b81a605040188dfc83c301b446081391afa1f446bf832d11ca3c0c0f0800283d3019c03280631a0232142c285050dc107861d78810800701b4460852d0e2a17941b28d7d0fa235fc003868d017e02ec29d806700c601841da8003038a205c81f8ee11035071603380650b49000e6be87d11afe38841e9852d0e2a1f6c3ca86e90eb619bc09e836f178a329491584b3000648340f28544827335f43e88d7f017e02ec29d813900ae239209cc0bf017614ec4728d7d0fa235fc033806500c614b471087151a7633ec1e385e524560e142d2888c80af019429680571c4103d62ac8ebc80db01b447981c5001501b6003806d2436002a036c06d01ea04f405f80bb0a76018c90a8cac81eb078403680bf017614ec00480630272485444981e901ea0e6c1cb8c96873701840ac839717d503d61cd806500c603d42018fb48737018c5de839b18b2056c629439b82b2057463e41e982aa02ec0568063040222a45de81e718b2056463e4139817e02ec29d800b2446484c09c839f1f5d04e6032806307360e2c33285231df2144c09c84fe83c307840e2921483c3006c007806d02aa04cc05f80bb0a76002c760890e822b19d46e08e2081eb018c07a8f65112503d643d892d00ca018c1c2838b078e0cac6b48e2080db01b408a800b0a324882036c81d243e002a02bd22919f50026210800900da03d400581e900ae1a1c45e851503c1114632f865d032a3ac475f41e1912602ec056806303c1015e02b8421001203d405f80bb0a76002c036806708a233740f381151039114607a8067017e02ec29d8057084217ec69d40578842)) (q (ReplayFast.packedGroup 6 0x1f92930c5d30b9a0bbc313525f96ea18ba65fc13d06dd320e151821e97ab32fc641815b17a94976178826c9f2307441fb4f5d9c7a06123b5c76b06d53b361f08bd797ae446a2cfc5d90b3d3b1e3678ecc9cb3113429f8ec69bfb08a47c84c5d84521e6c3a98dfd0ad5193e2a3864f1eba173a2dac3130b69309e2cc8e5883d3317465e8c2703d23202892c12d09fa449292dc63b0c721a8292cc6d11f992f5e367841508262f5c36152579d1a1182861c0b1218549562f48f58a4a718047a152518d0a1b12927c4b7093149360d58049035146d6027804b035941fe14e8e851ff641fa71fce3f236a0ef2795c33517963caa925c0ff0339425e0249096a48f03fc0e3819c8e3b057c38e8dc8a48b3a3423251fb874646f26c4c4f509e636228c2d18516a147ce2e984c31f39477e0bc90e2a2a307643b0513d9da215f288cc5db053a0b327c8c79b0ea63e442b54c118256304282fc5df047e417a7c1c6010d853cee2eb891d0e32362c2e54dc18d9a0c446e04e61a3f6442c7688f8322790c7636a85df063a1932302c6051cc13a2e2be866306c10e562a8915086bf1bd402786f8824b0cd41ca812506bd3226095836098cb3d5c2b64c618d2a057c37487da986708f44904c1184924882607ce43050d302e014801702652e5604784c11e750ab61568c33184e0aa461842938d3e104a068cb9512fa03449258bb9248e4912068cb950e3e3d3c7f7851b12fa0e1463a84ff0906121c8358bb91f3a16b40d084c31a0a302c34f85c3082609bc6348cef182203440ac8bec81a3303c0688c6105263192608cbc701ae32246088293191d31a664a8c6902b22fa2605cbb91d1644646058b511ace18b46915119a2322d525cacb95033e47cc20a838508221b547f7851b09fa099c1908871091612dc2704bf58a5a2dca5cad1f301fe25f47f78385033a2fd40e38f4f08221dfc20a869f04de0c548ef86f51522282450389b72156282a5bbcb77172947ce1c2924b033e47ca925c38523e649260e38bfca48f030c63a8f9d09fd1c7e0e9871ea48b06740148da3093132be6d1853a98eb19743328388981732bc605815918e9490e18e841297e313b43358bf0a4830cf4891523f8bc215fa91ec5e502711c5e7298716a47717641518f831cf548e606c874aa16b37641e687dd1b021dcc2f290b507f548de14e87188907120c27f52358daa20aa919c5d9245f178401d51239d7e3a4c0dc9122a45b076429d522b8bb60a742e95229826243ec910522781ca02726d5c1c7237a03fc6d5521d8cc6196c1c34f3d8bc209043834e8385ea3cf2685c0d9243933a60218e82855b33a468582ad19d533a615782ab19d13f660e88fd8a447123c31384c30ba500060698000a4430cdc1b04e039c06096290ec2d70e09167e2a9857e82e305c40a6459b8bb60b3a2cbc5970b3e199a2cac5950b35486e360865b0b99485600b807ca41b083c15c82a4a41311b473151fd898e11a28fac1d502a547ce13b8410a34b041c8d24f1d82e21dda36dc4271e3918a617784c30b9218a436d849b0d9a00ac2e282a4a3d31b342e2417382e6052a8e3c3250c9a03ac14647e38d0e1b341f686c30c021f8a8d6ce07034d4656271828ca30310b427f4fe59fca0b32876c1991bfd1fce2ff87f2a1d30f0c873c1d10779438e0759200a143175c8e186050c8941ce2eb8eeea0cb11c42368bf6837b179426681bc9e97099c14548378022008c1288fe51e950f16047808d1cb10466047808d01160f1433285288033006404480250022008c7a88873023220da465cf51119539ae044808d1cd53f9600880231fc9225e06e8896a05704bc7aa46358c6a403a7ffc089011a1bfa7f2c31904a13f7605c91e89fa30224046869f05993f3618c86449ccb176c7324fa3811e02347d14fb58cbe198c2d04f4b811202347a54cc99992056c6474faf82b231927b4c0b9016a3da2736c08d011639b27d5c5dd1da93e0628984dc9efb13dc3334f6d890e1602738c65f1ce13d96046808b07da43b27afc0b9016e023c0468f5e9e93009400884489e4f1a2413385a70cc60e1a774c08d01163ba2652c6850ab23292770c5df1ddd3ac6016819b20f13a162a98029053a0d1475e8e5d0786130c0cd84989c6702340478e5c9c431784223902a9c3b0a7422b82cd1c2f038c7024e1181ce3cca105c20504160d326fec655069937ee0ca90a48ddb1bb401d4df5853a3c2a3c0c7810ad137ce169825a9bdb15248694dc18c1e19124ccc0e3035d262e4c589989b531a241c74da799fa32641b48d2c9ad3071c7054d15839a071c8474d0187c221b48338dc30d9e47d43d74cff8ab218442e74cdd81320b3a2fdc2f90bf533661c3838b03aa469c0a64cd58d9e0f947594ccd87f617947b64cc185320f0a652c6110b4132762f28f42992300547194c8585e211f263ec6111e8531be346851a98bf440c1a84c598482314e2f0857a97fb039c0fd4bd98d9a181c2ee91fd0c852f5e26491f2837b177432141b983a6471a0d9c1b9036606f463e4bc380b2016c02f8bc2979f00ac011801d002a397a5e2c4ed067a066c8394bbda032399c6e1492d8bd216ca085c5db053a0f041de866302162fd42e94923809e36b4099819b077d1c662ac871892430e4c742491d8bfe3a92489c65d2329243e2598ffe9213032c0374623891e) (ReplayFast.packedGroup 6 0x22640f38827017602b4031820118fd1516110824521aa205228cc01d107a22bc28988430cda209c00485190442091486a88388a33209c3ff889900ca01840f385448a1f3b141fbc66509fd007600e8067904e146400483ab11c1007e11e8ec4803b007400f8d5300ca019c2d285e511ea36041e391d30ff9007e032806711320fdc34285a70a8e3ea400f88ec87ef019403385a50bca02fc05e8e4f0d12221c87a88f4803f22cc03280670b4a179447886950fa61f643cd86e70ad10076003806700ca01846be87d90dce16942f2801d0a1e22fc6a9868511763ea42d388b70a8e18c417c8c0e803b0194033801d1aa61a147d485a70a8e007c3a683f68ad3019c03085691d4218ba1fbc3c7113235f43ee877300ca01841fb8de7050d0fde41385190d1a0ed444c823d1c8624648988852803f019403386850b4e151c3308fa920aa354c2d285e51ce2146444c8d7d0fb21b9c346882700c2474c1da801f103618c417f82f91e5a200200fc8270a321a341da88990cde02ec056806500c208040f383f7003e10dc27f83590a8b1cac143401f8a5619bc0338063003e31ec2838cd6803f02fc00f84fd09360d8476782211e5e23ea1fbc8991afa1f6c3ca87d30f36019c0308545099a122c21b8569119d007603280670b4a179434688270a3200745db8d8107ee0e4c00443f7817a02ec03183f7112a04f464f401d817a02fc03280670b4a217431285190d1a209c00e83c723a60ed47c682a5047a23ca42ec06500ce16942f28e710a3222646be87d11afe1f64373866f0d1a209c05f80bd0176007c62b85591c9e476432e83b507ee217487a86a70a56222c7c688eb0a45217649491531d7621722a2c1e70a89143e03280670b4a1794003889921ea3604287888098af019c0328d0291e70c640328061050d146641380090a32224e09791bc8a3314643ff88278a2a22ba28cc51902aa002235ec3371dd514660aa80bb015a080428c8899017e02ec032806300c2315c7d8812f03ce31e441388f3027a141c449877f070a3eb435e853a904f018c0f38c7900c201945ea921f104e0e147d683c70cd23b2290fc3691e49484e0978fcb89fe19941ae45199f96226405e80bb015a019403180611f660fdc94f800b2426146490f820103ce2f54664836918f14a7e05e80bb1f660fdc00388811b4f01940318da6a53b179c317529b888239ea82ac06700ca15643089054a24f07d489352998cca2f2c94bc2a30785455e0289156a42f176c14e8edd0782198c19e81d90d421adc75e4ecd89da043245ec3e120663b32424d225075e018403285150a2e000c6e9800710c622f444088b71c464304110921710914a563378671110d48961d78dc6a0cb14bc4054c019802301c9128d60980330048328bfe9ebb3c647ae5025915220d48334d6b9ad63ce46b04fe387da2422000cd471a7a12c469e8cd11a8632640008bec9b07022c812471399c631343898c72983f02040438c1e8967022c6c18cb124950b5e16b84b2972f19bc5cb477d9af213fa259c05f09661df2658c667179713d4279802c836710c45e54135826a06d40d981c119613ebe91584c31d793a5e5f0862d180d37c62ed85610536173a5f1cfaf17c51bfe14e86fe89ab056426a48eb898623aa66ac19b121f13d4087477b99aa1dec74b40d5811a3f8a02cc0d500b20b5c2598df08197032c487529387c20ef275acf931d6a44ca6acc4a11d9d343e6ae8d0f0b5e3562933c55f092e17522e0c6610b8214a2751c0a11de9365e05c84950a4e14a46cb86610ba901ae2598ea2806300c4069815d00d5499693392649f731b3c7dc40578d9a015a948c66509de13c48548ec48f8f1f1c813528f8cbe198c2d14e41868239023b5c76b07f94a362618498a517090418c91451dda3aa4167528981120b1a943c231047e00b2923cc5b241e31fa904c671156946361208e52a1bb09048a24b978ce219ac55f4b798f8a19f456e412796f22e5a08bc117024e00b26dfd0331b7d3a0e0778e82a00319d486e44858bba1212324c5d70c913e0e013918c99d340043b04cd5894e4822484c6cd1f0521f60bc8ce882e307240b8416982d221f244fc39719a9084e109889e805f00bc48441e189860782019c5d70065410e012904297031a345c051df8912477a8e4c19f248d39ee2ec8e7a923b175c48e48a1810222828d7c4c12391469e1a091a694a71a7c52950d78cde435a01cc0cf0071463600991aea303048c8c65041866e4102800cd532001410e0089042970319ac5c0514b8d9a452a86dc53121b542662f09098965b108c8c04b29965214b45964fdb8b9a174c2638fdaa32b465414547f981c238da38fc0e10ff1147e28f871e9a7301342128448980b301469c52858cb6198c9225283825a046c3c649e19286079c4f052818bca44526d7c6650cba446c28e8daea4ff0e5c5eb527d827a318293dc32103ea106293cc67f1f1549de2978e86a4eb1a0438382711bc532be0e68cae9f773eec355527387de0f02938c4c90c4949be133906ea4db17bc339925e9d0712f4741472b85f21caa842c5e1062a4212921c6d5248549ae92e8d73077949a61148fe0a4cf499c5d485f1175d499e2f485ef174d49965d68bb30bce2ec2664ccc917c51356040805901961352713c7330df6389a931c1950f211cde2a4903f0e6e))) (q (q (ReplayFast.packedGroup 6 0x1e2a0c9c193121d187630e861b018d3a961ad803a9d470f8c0a64ea1890e13fa741c11b005939fe87d82109cf3073c6d44e6987b60e5c8414e6781fa0e2a730d1d91d1a479a092c2430249397e29687149cb70cdc1d18efa982304bc8fd46bd866e304476e8191103d02fe0ca83370d7a02fc0ec8ef49c9f125c2e64d01a056340208ac13d0229184e3098615018d39263098f9f097e3a92721c33d03a60efa71dc88f000502b630085d71212392432f865b015a0efa376c6ed0d9a47a441589e880cf1b340334e398c02190a70dc6cd1c1b171441546ed8dda27a26dec3af1d65188e31186c29b2b1a1445e4d9389fe0fdc27884ef049208dc0164c5786120c5c06348d38162364a38ec1c902a1006e69e8c391a8e350c64c801b1a6907e605980c303f11bb638e83e120661bb4469430b831a0c2a479c1f503de365406a81950781234e38e86cf0d42315c2f188f311a642740d748f387c240cc36786a111a63ee40718f0f1cfe396c096818d09fe23cc32e86170d85315e38e8c571b5f0c547dc4c578e3a234e0f9851a85870f8416182c11f7206841e047219b7a1c82414c6c51e8e1b0a38ecadf164636bc36586a10e3a178c4148b1d11a6145c539896f146e2a8c0f390b11e1a33ca469c8d31b5d1c766d7867f18ae145c539896f1632079c58d81951bce43840888aa3027a1c7262bc337025e315c9104daf9c1a2c7470d8daf1649386e8b3851a9c1b146c0918b1b1bcf06547608e9320ca485c8034dd3886e1c2e6ee870a803f0cdc00f4dd191060e2a6e1cb2d1ce136be5398fc9146d36ae1308fa69b4f0a24142804701d303a403e487f839e21fa6ccc14b10fd2a660e88a9898af40ac0978249046e45fc00146ed8762315a324c3e120661b3c20b91170c9207bc22888bf0d8519261f090330d9e105c88b81ef117e36648b786c70cb612ec32486ec9b330f84367911b22e21b0a6cbcdaf1fda148a6a9c3e10746354c76387af21da0c840fd4d89a066360e19088f29af340340ce83452241354e1f08dff074636ac3d7477d81c6028a001c0030ef9035600180d49a07000c6c144b3800612ca658c00319612f2e0018bca917b000c45e4d0180064a4266bc003250d045e0018116993f000c6cb4c7b80063a8a62dc0031fb5315e0018d00984f000c9414c0f80063a0a5ebc00317ad1ede00187b697b3000c6134bd5800644925dec00324752ede001913c972b000c6c44a5380062e523c6c0030f1928fe0018f2a8b6b000c2da460580061812494c0031c191b6e00186da8b13000c2c44919800646a247dc0031d6123d60018ed091e7000c71c48f180062f62476c0031779229600188a491c3000c72f430b80060c2a467c0031c3522fe0018eca9177000c73048b780063c6a0f6c00303d922ce0019074915f000c8d14899800646aa44ac0032375222e0018e688673000c19c48878006465a441c0032339220600190a88143000c05047e780061f9a431c0031e3d03b600180ec861b000c186485d80063ab2429c0031d4d21260018e669087000c71d431380060c4a420c0031b31031e00180c6805b000c016483d800635e2033c601053a019a41cc6cd0d0e0fb4845878b1e8a1b0a3d3c7b10f4d019e03386c090530fb486785bf1b850e260e78388904f0cdc1d48efa903f0b7c75e481d8d9a3bca40dc2211ea520561ba8834900b1a1c00183e524fd17ee37385fb0c6120062ef925880cf39e403380328fff000c2eb86010d9a190c02b8e7724361734733865b12111ff614e90a724551e5600181951d26125c83c477b814a3dfc02484fe8e371994866451982224882095c003032a146475f812b253116663de91528a3f000c5e5871b005914669108337032a46d476e8790880b0fb4883435b8cce0b7e0018598838b184407a40bf9822007205ec0031ba102ee00182332152157c65840ad8a3e173204ec3ef0c321b0a033c55f1009019604c86fe80c70a3c91e40578bae015a030c5db0d4100760018ffd1d7e0a645e5401b8a0e1dea007c0fd0299002e8d2814c800f1b4c1ad865f0d39000e00e8003076200740338827000602ec0568513001646f409781fb000e1ebc90c40098a9a28fa001c8af003a000c1d18800800722bc4008815003a0c5400780ad1c0e000c09786f9035e10146d388828007000c004801d0746205419180bf017a006c28c91cf0c4e352c00d801d00ca018c83783a3102a10141e391cf0a32003c0568815003a0c5404e832300061e5403081c5000e3ec461c80cb17d90716032806300c22f52065c2df0195006e42192950d261f64373800300361ffa036c41d0009006e001801d074602b405d806500c601840fd8bd51f62205400e832305f2210431885e50b16071441e4003803a0ebc00d8843000604a43fe40038a2a206c00e806500c2000c003886300da2204414828890370ebc00e4815902a019a40bc6d51dd9205600e806500c20e8c14548018a2a00223fec01d1dca091442443a5874a46f40bb87ae8f2b207440d881f209e205a1fbc3f706c1143e097850e8ad3294c76a4519803a0e446e9401d8a32019c097801c8a8b179c8a94067904e002200ec01d104e15a440b8067066e15141b0474d878e3baa2b4c89903ce209c28c874d0ad202ec056820100c2483c62d4455894e11523a6c12f00111cae11e92208ad3) (ReplayFast.packedGroup 6 0x1a148918aa8805f00644df8c6f04b604dc34683b508d62a744b08acb1576079c79f8221005e2b6a09bc68d076a11ac53e912d14be29944ab81e714ce13b401784ff086e11046c28a68805f334434a87db0dd204440d2819f18c2059461c8cb7026e04ec01787230311096e4df825b0a9f3cf401d425b84b600642c18b97119a153a5cbce2304421fdc0888c6f00321a341da89bf15b747545a78ee70876110c2438f83005a09841444a3f90b6366212dc019147e00642c1825b12b528fe53e86950fa61e6c7c7843714ee3b9c0888a7514de2564502c1e724f9044e01e875b065a1b7c08949c793ba079c49f49bf803231bc34683b503fa334434a87d30ea626fc22091490442270485789c8937f278449089b993e623344e381e71269248649989be919b1a543e987530f36152c6e98f8e904f26e47e48a0e867734d469e846d1a85049642d814f06760d7200cc019104e049223ec4350cba169a092c019047a488472d83371dd230cc7c38131025e1e346d586670cd21a1434887dd0ee6049417c89fd13ae366c4e44125803208f419b922102623ba47c3878d1b56199c33486851cb631bc34887d30f6204bc619847d051e0a64765843b08b610d424681250bbe0b3c72590970915049609289fd1db627da26cd0e921dd11f672d833718660ef47b890c91c090dd65a78f8f169504863b382ce8033006412285512396459200cc01902420dd200ccdcb124200641d18323205234140e58da1066e41046d88ecd070f07ec07380ef1e5e0a2a00cc68d0a36248401d8387066e0d1c00c8b970d1e1f446bf803b13fa27244eb905d216a179426c847d09ae098413282eb018e439c17643878d0a27cc4e48f611af5006605580b504020062092cadb0d221f446bf8ab1140a23344f141218726368477483931bc208cc19a868904ce3ab40928121147e1e3425982ec86eb0cd4344839304ce0e1c1c581d506e924866e5892118dd33363ee87730fb21b9c17f8ccd22a54a7e765888106c5494636b9176a05b151c331902d0ad53a8e1f881b924a1248601d8921244a4a7c1d18689066a099c37c838707160474751529f924248941d18da11aa608845cb89f31e6227da05ec3a30cca13c427780bc92434a7c774906d07263784490811d11014a7e34685e3139227cc35086710dae1a443428f618fa61e6c3d889f7066e3ba47a9854b044248847c381310f1a199c41e8261043e3d842d15299886e27244f986711b0a27da15bc2b7127d4a0e1208315051940061f08622943f098494148cd9e06287a2a7c97f04b719c434987d116822d6453c88d1119a0cb471187f7007a044e089825a85bb17a480042b7827a27740f38a07056e3b9a12dc75b027a37141b7820505ba096c39986dd0a9e13a437052958bd243d2948c23311314a2e4938eb712354a1e3c68fa8872b054441a81c90829093e1278394a5070a6410f4dab9b5620f293fc6cf07c2494292cc441063536ae14c8daa8d6f04bc6c98443087608f444341d183a21ada921c515026600b421d8002a0bf026c82f523d833214a291dc1b91de92ae63368ab8a47308848d5d1ab13910eb60cd83ac99ab0d1466a4fdb86460a3414584e305e60bc47ed5213825e484c1ae921f888610ec19c521b8f1a169a7c8c3371b42486c7c88db0a4370cdc6d08eb90779486606082a5240f0f7c7c652039e8a191a80fc5f121e93e860ca9158957319bc3388ab890c7064445b81ad078606a4087809908123e84431501d8bbe0c6480f82411fee0b3c366901c9fef177c94542c99fee0b228fec729236547ee6e0826ca3af10fc0164f5d875e3d728e9d1b313d1473e01d89e8a39713f49104d7983a635e27aec12303e606bc7ae81a8a37705ec27f51ab9c462702354c66b0d5146a61e68f74a0c735ec3ee877321ea12d48318d9b036e48e28d2c881244105de0bb817b0829468e19e8666a33b075c362519787da47aa8bfc5751ef945d60e791eaa2e302cc1944e81a3fa3a04360516f8096013c0d7516783da06ba89fc5511bc6108c875513d8d0e0e3c131862287e70fcc307920aa24b0914490509f848a427a883c4ef09e2429a866cbcb0a4542a619e8bc8a14f091c11a802ca13f232c84ec57d1d1615542ab8eca84d3154434488cb2292111c21f8268a0f303fc1df501d9d5241e2171c2a505c64072841c6031f3941e671b80e32395051e0a383eb07090f8e1cc83e3028e0e12135c6890c1609ac2d15075a29e12826f2d1731bc93fde84f82ca981f232c2c0857b088e23d218ecff71196481c18e8c0f2485205e1918816a0cb177487e914700a6154434488cb20c907fe05980c303fd41968f28269a1d609a47a3505596ae2f245ac504d8976190a806c31908ad37be1ed8deea00f059c1c24fdb8daa0a4c3224fb1815e45d27d6c04d035d0fd61fa83f31e893ea627686669e8f20f448c4f4589ae13640634f2f8b2a191a796c29905913cae1f483eb018d3c7e0e78dfe86eb0cd41ba814d01fa0d72424c8490c853b2e0988eca9e3714ec0e9852887130cf41c483be9e1b16942d184c524053bb6029913e9dd7121c0014e7f89da39fa772c43b00593b5619e83db209a4292769c39110113b462218ed29d9704740164ec9872e0c842084eb187b6105251fc68904ce0e747568125147d3ab61a091d69d4f073c1c7490f87da)) (q (ReplayFast.packedGroup 6 0x156c2ae885d9d960d72419cf171e724062417cb311675209e7f9846d17c9093e7f38d4084771104127914906b208ea3f3c2bf0d411e1e27c86668be72cbc59c44afa1b21a4221cc4ed0be61094294441f9d5e3d6420f84af08710f2634383c88e9b1a1c13381139f2a181c786402f805e044c55746b785e61b0a2fac2211e7d00be089802f0bea272455481230d6d17d6089802f1392048c553866f15523b9c21b8d85155508ee11d80028227044c2fa803b13ed17d62fa811313ed1ace0888bcc8beb00bc09186710bea1a443e88d7f02261acc6f38b4e8d672da47818b448beb044c5764567811a022416645198bbe02340448fe505950f2636686c4856f39ac1868cdd018d079645b83c90059044e0898dcb005d059679e901c8227044c0f2802f1382048c8e885f514ed044e0b281e5005e146408989f90a2a27a44f786710d224a544fe87d90f4a00244fa86850ce21a443e987531b9204448e8883313e213b477385f3088e066c3f341138a3219c40b2869103ca388c1108811228e27a415b89f50d9a15344f1843713de19c434887d90f4a15343c381128a3319c434887d30ea6372408881e51c46088419687d10eb61a348e88567007617842fe91d5088e1a8428c88990dae231c14c86b3179d159e01781e50a2a47f21b6c1231a6e1d3408b41e586da27cc0f2803a86db0794466803b13810796017856714f20594017856703ca27ca09fc3cb027e0db20f2cb4b0ce21a443e987531b92044487f81e48acf19c434887d30ea636142b389c1024619c44668d85179a29da3f0c237110d05960b289d68e9b0d0c14c83c321d2492a398c02b0632335c2ef8f2c82cb00bc0b2812315ce1ade8e885f5832a17ce27691b11015059657486711e6236140b28221086e143a28cc83d0cca266c14c825320c20ef2229c14f17710f66096811b11e90f260c88a9918f50c6e2f49163206203e43f0862e85cb134c94e42b793fa407c4fa41e59bce2d7a0afcf730bc215ec331815e83c7430c42e41dd85ca09b20dec099018d05862ee815fa2be22ba09bc1511e32216c05781c92359044e2278d6f037a1632017c113139200bc0b08c6e805f044c557802f02262722017c137022600bc55c868f0fa61e6c0ef84371f1e2aaa09bc137022626f40fe868d076a26e4668413782be044c5558113005e2ab40178ab90d1e1f4c3cd8f8f086e044c3a981371bba4164195895d15521d347cc4137822604dc637415f952e044e637815f02260586220831b0075044e0af802f15721a3c3e9879b022605840f181dd03bd078e089816102ca2ba20eec4371f1e2ba20b2c8cd14dd044e0af803b02c2057c637802f15721a3451f91d50d6e0ed40f281650d1e1f4c3cd84371f1e1f44089854d14f2434c23d8c990a0a34f20b2c1e508d61a3c3ed86e90fb21e943e987b10f360adc2a683ff02ca278c0ee895b1516078c77341dd9ea63e3c75b803f14ee3b9c08881dd12b10ade34787d10226233453d41e58d1e1f4c3cd81e5086e3e3c5a041e58d1e297c2a689e314e905860af81610075077e6808e2e82c3057c637802f15721a3c3e987530d1a28fc8ea8b450d6e0ed453e8c99027a268c4ce85670719057e637802f02be05844eb8ab90d1e27bc22081df127615340fe84410d1a278c0f283b5126633420f2c441048a3a2c0f1c1111409077e0fe868d111a33441da824514ca3a2a0b0c15f0d1a07f450189e119a20ed4122894282bf31bc0178ab91282057c0ef89d915d21a3c3ec87a502ca0ffc23587db0dd21f4c3d8879b1ea63e3c75b803f086e058449b41df82be2504637802f15721a3c3ed86e913de077c94c82b683bf2ae434787d90f4a05941ff846b0fb61ba43e987b10ea61e6c7a98f8f1d6e088401f84370ace24ec0ee81e302223b9c4e1415f941e00bc55c815f1406209c53e89410d1e1f4c3cd89e10e62250a0afc9f30d1a00bc6378941137e057c1da8ab90d1e1f4c3a9879b1f1e159c0fe892119a1057e0af89d682c304f44ed8ee7022249f40b081e503be0f620afc23d02be0f2449f8f87029e04f40fe89c718fd0f2655c868f0fb21e940b2823d07fe11ac3ed86e90fa61ec43cd8f531f1e3adc01f893b03c714640eec13d24fa05840ee81e307b105962a685f308a616320afc23d08d62ae44ff82a70d1e1f4c3cd8f531f1e00fc3ec87a50fba1dcc3ed86e9127a2184910811102be0f240b243ff8a9a17d443743c98a9a3e641ff83c906d220bc2f3858e937f26fc34683b503fa278466849bf847a280c4f08943937e250a4a0c02f157228544e28a01141a1a3c3e9879b1ea6088428c894094cb04444a0c88d24fa25024cdc83d05323e9a089c8d71336044c5494a5f950e23345bd418b829e0544083818a93c71f4c3a987d11bba434a089ce2302261fda4e2c9c5119a2832385c1e713c5159e71184370ace1c2a4dfc51924f925861f58e428d7b3ba435e43a5874a354a00ecf6b003904ae7b5812a92af19bc5bc48fba056484a470c0291f051c8e0418c1e8dc313e45ea414381f6050a2b7d1f30b9d153e0468bbc84b7046447d41a58bb638720c4d0330add04ee81988e0801319e4004402f937e153c00c89bf18de096c09b802f0d1a0ed455591d50d2a1f4c3cd854b1f1e3d4c21b86950fa61d4c3e88ddd154e19bc370832b069231b427c8c270cce) (ReplayFast.packedGroup 6 0x16fc10f882a874b01641aa8359105e3ba41d2859712af10ec76545978ab225ca1d2c9571dd201641aa83590ab220bc035859713560a1c13089d9023a13e41d28eca93b33ba422d8eca8b2f3ba42ac848b08b613e476585971905175694285d4938b031413649ab81e23a3c78a832892eb108c0358ee91056165c3c68461043e0a7c8b8828692e709846414957866e3ba42ac823d08ae3af414e831721d2184a47dc04709fd21be4ba8973177d20be02c83ab0752146a415cee91d964692413c12f2441204e79c89030c851f7e767898a8f9b011c03e4787808e3634868807c824b158416f8125011a266a02cc89300b11a5e06288c121791a2e0ca84f3092e14a22e3c5bf0d4116ee8c790108b2b09142cf455b816202cc3134125891e0b7c2e385bb016e04921b1ce3d02fe06ba02ccdc700b1077614681dd05110d762698b2486af19847af883c80b30d8c1ae8da1048608f4119806b0a263ba419b91bd107a047402c848904fa191c1ab8f9105c60bd41de435785be17fc8c94059a37a13f46d0824304663ba441e8ecb066e0d5c03583630a260d7411e90b7138a122c320828b24d621bc1328595086a3d147c88497235e06c402c83c70ab6262c4fd844d12da217c79289628ab707f43bf812709c3276c8808a0a896f2dc45c6405983fa12dc664898b1a9a2fcc61e8d191a9e355401a808100b112de4ed8a0b079a27221aecda10486091411e823306c601ac28986d7066e0d7408e84f909fa12dc24082731dd21a8476585e305be199c23e868a896f0cdc1ae84fd09f2047403583630a261b5c6d08245047a08cc77486a11d96178c4e2855f09160e9621a84b7092e1384057838686c73ba48fc83a50d2e01ac19b8f911b4202c41b183110466156c935828a8d2f0e9403583371b4246f47c88233048a047476580c1018a0e1c3c390ad0bc61a8434b86d68f0f14ec767455b8ab61e1a325c02f13f5156e340851a886703148b843a5a3f20e942eb8eef0a350e966d0823304860ce42af8029107a01ac19b91bd0cce0e941b180af1f62147c1c343a58052157c41e83a5092e48f428f853b098a13f421a43a580520e1c06083a30a361a048ca43a3818202bc1944387833a3bd21abc14b0fbe0efa035c007074623ec1d2806a85af49946a4406ba44a0e8c8de812f00d507ae9338e310a3d04d68038410824b157c4cd8d9f0c4d01ae03583db1dd204744098243047a08cc1d1888704de07aa035c813047a01ac36a882b074601ac6828ed703960c8c4098ee906ae090c1198007107a07ec49f838700f24652035cc1100d502f68db852480d7001c28989fb00d6001c289868b023a3ba4409823307464a7c05e864b06ae08f412181251f5210cc29181eb0a560f1c4ec412586b620ba035c11d1dd2204c11983a3253e001c22d80bd0876090c3c684351ef6160c092864b06ae091411e846b00d607ac1e383df026a067424b855b0bc609cc3e6848b138613344d58827135904d620d83c31b62170c0f08493092e1f34916888b024e03246918cad1ac632ec6b6813501060b5a0f5c4111f1a255c657893f0a3e0a92035c11d1dd2204c11983a3253e001c22d80bd0876090c3c684350b0604943258357047a0fe400c8493092e14cc85b895707be222c92583c3019201e42e181e10f9a270c4c581eb1ada30240358d6292af255c20849d9848a40dc22687d30f3640b45af464b90263ba411982430746192c19c49c397da33440ad8c9893272fd45c7464b800e204c121802908763ba405e826f06420c3c13e83570a26271424589c30d16264c325920d05be10d24c9c813000e144c774832104de02f421d835704fa271424589c30d16091411e8f8d0cce264c74449c588b610bc8c949c38b4a12f427049af93ee27e44fd916313f9264e2af85e292f32f8c647497789fa30024bad24702ba056c62a48cd8aa6176462d45bd8b7a2f1a1d3c5d70c99001e00388cd074e224a003c3a3000d25ce9078bc6905f20bc10d8eff240e492a4abd1c91bfd20be19b82ed2432492a2deccab08e632822adc55b05ea169223ec47d0b7a1692003d225000e0d8c19080e71326146a003c82f11de001c4664887a14a0f6c40cc1cf0709001e41792250da6001c7bc8f7b10323fbc7d988870d42088412182330cba196c7b781251f9626bc19c811d061e0c844ab85c30926481c0634957886a119c78b8da30a3e25cc594877f12ad25ce26d893292af25dc4ba8973100625e22eacd9d0ba9221e7bc865f09fa0d7242ec159192520be912851b105e3dec4ab482fa44a221c28d45f3905e17ca19cc33910b926fe2698984937b14cc4c58d469373134c5bb49af8da63fbc7cb89408bab3ce42ea49a3a446173a40ac8151e3d26764cd8d8f2446157c6cf499b8b9e174404782de93270e9c4adc6d30831001e1d3800692af3fbc7ed41eb99b632e461f81eb17ed250e6958c9706d233ea49fc0b1018207ea49bc93f1a1e11bc49b455b8ab61694823843485730ae4897482f9a3a20ba4a0c28b24ba104a49fcc0317be16bc606493d9d2e303249bcd651abe16bc68849339a862fb42398d3486c73ccc03e813106c5209e4c989af12ae17a492f44cf980a209c2678be8924308147138df2919b489428d48af97da350c2388d3c8f0f3ba419b91bd10de1e1a443ce5b1032178c77c486f8cc6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20241ab8ee9237a3b2c08e82a921020ccc28d435590320efa199c2331d96157c4ab83330516157c2408489086a1724323433384fa175c320925b091621c42e642ab83ca07ac121823302c202ec0288335025601ac139880906ae3ba48de8339023a07f42af86670706270c4de82a98bae087c28f8497247a180c29d42658c0a173a11dc3eb21d908b6016849717b1087e4cd808d05be393c01641eb825636820f2c12b1b8d077e1dd81ea82531c443b1840c8177014419a812b01761a2413380190ab233640948de081770144095880900d605846d091bd044202ec840828f17021a3c3e9874513f2276c6b889b4817704ac6d0822102c20144404833500d602ec0ef866d0cd628620efc68f0fa61f643e887b10dce35fc0ef905516122e6c5d18a5b0a8a2e7a0efc68f0fa61e6c7988f05142902ee09591bd1dd236841198ecb048620f408e822102c2014440482df0176147c24b86690a561a3c3e88d7f03be2d7c506903f1421077e34787d10f1e1f4c3cd852b0cb215c47828653086e10d4225850b168505860288335025636846e38160817f3d4405f41618d0e43841f6917481770cd477480ba8297132493041318bde454a095c39300a301ac017868d003e2074028812b2442090c11983371dfa3ba403581df21722262095c12f00a304c40288dc7025627e2098c9f900a20ea4095c12b03ce1a543ee877319e626d2095c935126219c434887d90fba1b9c3b98d7480a301ac4eb403f83ce279200fc03f003e014201fc3371dd200fc028812b048a0582095c051007601440358059066e3ba401f83ab0bae04ac762812f03be0884119824303ca10dc2148427084a19a42e685e516a61a4c3e9879b0ae21a4c3e88d7f16be2b9c82e8ac080a3014402c83ab13f5014603580510ae61a4c3e88d7f026217944eb89fd20ba2722098c059075601ac325882f00b23ba401f813106b208cc121827b0c8e20f42414131905e4884028806b00b20eac0a58130832f0bb409f924a817f0b7c7d4405180d6016477483ab00a200bc0cb821f017e2d4a10fc197007e01ac0288337043e182c26c8eb91d89087e035833700a2087c2d2819700b2209c1ac8b2d070d065e035805907560144325413f81820a948744051807e01641d58719123a17fc150882f027e065c02889fa832f016401f891d0bfe1c64150882f104e04fe19b8ee904f609c432385a51e8a116c92781b921222202028c03f00d6247438c82a31dd24884765849709c100fe01f822d00a100fe01f824524420cdc02c83ab00d604fc0178197162a2ecc56c8baf091e49945d4905d0a9a1fa43d8823b229a0f5211dd05d0fe21dcc3f487b1079a2ebc52e85b3051e0fec1e182a9055628740d18c2880a308ec0284197807e44dc0cb423ba26e00fa0cbc197027e01ac0178059075628820cbcee9007e09140cb8441213908b601f8ee9047601620cbc197007e0914035813f005e01641d5805124ca099421f8f8710560ccc1aa84a504590d560178a1686670a641ea4265a13e00fa116d0270fda1b9c8a98a4080a300fc1229221066e04fc02c83a900d6452479e8051043e10fc7c3826509f637ac2d280b300fa25d20cbc06b027e01641d5802f15e104fe035803f0b2a09149108553066e0d840288e33023a475a01fc19700d60d540178059075649941d483a507aa0a3c01f8baf17522e8458a8ad9176619cc8d4403f80d601641d583a9105e065c1aa83a507aa0a3c153802f24ca11ac1a383d317622eb44978ba512562c5c56e854d1eb20b4433d87b30f621e5c3ae879d0f7a3c141ff858d0b1e4a74318803f083a129c1028303045a1cb43bc86d90eea1154199813e87a701ac02c83ab0752065c1aa83a507aa0a3c1538337005e49941e9845d08fa007c24384a5879a274a243c6731eea286a23ecad1174e19dc8d4445d973a2e64566854d22aa37dc49643d5847a488419b806b09b20f0c0588309058e068c70443d3805e2c4c5868b07153e229c45583d30fd21fb43cd87b10dce3c14899929d112e18c21e9cbc9204e40fc3d883d507a61ef4379929c874b00bc93283a5135a2c5456c8bb307ef079c25243a5805e2dbc01783a50076285c50d89d3137645542728544874b00bc01d89e486ab20bc0358ee9066e0d540ef8ec50876110c948412b866e065491d812a870f48841218233066e3ba40358881116e06448648ef51c0e3f621aac059032e20bc1d5814b06aa28220a5c06b00b20ea419b814b1dd20e1c9108ee719aa10ec440438789da48a419b8ee900b20eac08e82df23250d8664182a304ba13621aac059075601ac0cb83a9066e052c098922104fe08840fe886f132e43545a64131866e3ba408e8131070e0b7c87482a306a9052e0a58ef503aa0efa1aac83d2325065e1aa823d066e3b1403580590756065c325435580d6065c02c83ab24a1099634b91ef208e49c47678386843f099417584d8832f065c10f882f00d63ba491082330486077c21d8898832f087c4178197047a39941b0921f07ed065e417821f00d601641d583a9066e488413f827b04e242dc40a86d703fa065c30a85c709b1065e2ac8337244208cc7748243107a199c2d2845b08ba22048e08cd5032e3c8c15080c7090603ca10fc12f00b20d541ac8559105e0eac03583a500f209e408e848710fa1b5c2d286a108fa) (ReplayFast.packedGroup 6 0x27ca2aec52f13e1155e27d851f0aae227c34a87d30f3627244f887f71e9a04444fb90df1dcd155e28584fa8a3f01044f989fd09f60fe46ec87d30fb21f443738d7f0a3e27e42a282a7062a20c4416831b08ae27da2a2c79b13e226d46fe86b31f79147e27d85851bb21f4c3cd851f139212cc4da918713e9147e86089b48a173f244da44fb80322702272c39704ce49bc8c5877689c317bc86b44b38646240201cc2d30071129671988cc8903008c398424b8aba12020afc24b02bd122633284b2880310046c44487899223ca0a1c11b0dc1016e02d8142890b3d548b3421180320842240c343143d11f61a2907888bb3dac28f44558166327a225c90f248111160e3880a86af0a740858fd6834b176c22b91192072022404d830b11163ebc33182df03223b72024c29d034a0d5c0248013002e3b9c21a866320fa3b7221ad22b1f5e1262214c3bb035510360dc853a86170a743fe83c1223e130c18543ab8bb60a7475e90e90c26268a1d4c3c70bca447a1c9c6d51c1909a67ab8fbc840b30040c1833a8083010408b87fb04d1065e7a884ed123105be44a90cc822f05bc22083ab022d05be020816f022e0e4c10291d51fd2065c223843f219e0a641d44245848a0352102c2050076045a102c3930b3e154c0208e3304090e4e08b816f00820e4c206803a8727045c0b7868d23660e4a206c5e1067a410c3508197088e10fc1d485570532476a172c33d1d4e0efa102c6870819045e1728205022e10a402089f107da3d9419e868709da3ea44638807039e066c89e82a90d3e111c2c042e5822e1a543ec86e7085227dc4fc82e50a2a27a208bc68d1022146c02082050d1a20443668687067a3d941f6908b24162584264853509da2f147d488c70552155422381168853010410286871c66167c2a9840d888e10fc4418f7c840b103472986950fb21b9c4fb820513f10b9617289f4881b394c7b191f7081a451208bcee7022e146a206c44711ea27c41ecc19b087105ee2a985d90ba6420c09c416d82da05ec8ee42e983e610620b7c2e902de11041d5c57d11960e6633083d909fd0ba602083db02de11048a488111ca6010417486cf0d0e3d0c31182ef1e150ba60b788111ca6010434682e905f226ba174c397051a0a4c7b6416f82de0c541748e5300750ba6174826900810ba60b78e5300820e641d586cf07ca1a1c7a182e90c450eae729839902de0be434689ae86ab0cf41ed8f0b05d60d521ccc32302df0e641d5816e873301040b785e1059e0f6c1cb84110ff2027c2fe416f8082394c1cc816e86c705e41b1416f867a0f6c78582eb06aa05bc1414399872e01020b7c399082205bc83743ff83ae202a1f3c1ef0f3d0f561f2868717ad01067298041005e0eac729803b00810f4e222843d116d0eae2f086a11fa2065c21f844707520a6484243a9814220f401684fd10c50e96151889887271b5c1c34285832245620cbd23f07b217f205dc6010271010605d80410bc23cf418a8b351c9642146b98286808302ec02091450bba451c24286d506463704408910b04da065c1d78284808327e40208e5307263764904868e87271f6437389f7040b27f481a85e9246101064fc86950176394c3ec86e713ee27c4102804113ea0b944f440418d9e0102102cf510aa21a148a482051f510106220857d0cc6196c2ab8041054a4a4a1c5c6cf070f1764350438387c21b3c2ec85530f5e2fe420b4361853a15ba1abc1a5009a446219cc1d3018d0cce2a98e210349081621f84470141025e1028e27012d0ade71f830d0c8d0aae600848b0dd90aa647a8cb0848b02bc5754243897a12ec363423b81e622fa033c29d06c2019a119d1b50f21077e30c8617018d0476815812f1b26110c21d87e1005901662ef82b6803f1b3c1f391fe8033016419b801907261a2413390c51bc203f40ef4019803e45ec119812f00b2007c342823300320cdc774805924520474943401980322822119c3572379077e0b691b882a7054c8fa919c832f1e1c14340598666224c02c406b815601f202cc333032e077c1558059047646f400c8dc7001e01ac85f89fa80d701ac1998dc703fa065c6d08ee9066e3bec6d8819b11020aac02c8245237a178c35086d70d060e2c746851304e6136c4bb89c31271077e15583331b42090c7748233032e2f2c8de811d06720aa40cb83331b42090c774823317960ce424b85291b8e46f408e8337055601640ef835504a60ccc6d08233048646f41c182ab003209141108a1d142628842068b62855745ec1554197866646f46d0823304860cdc77d819705560e0e19b8ee9023a20f416f866721e219fc00f4333866604bc1ab435984da497435b435786ae0ea440a8ee907563b9c85c835886c3196c0194359a44233544404357875600645a941eb9cfa07aa199c3ab055700644fd423d88863b9a0f5ce190d89058645486c48257074c362401980d60064619802f047a04ac19b92211dba068c88c412b803201ac619802f047a04ac024c1a500924462095c72b003101464df896e8033006489280508177394c0174019825602ec0b080190bfe175c7d18ce900b2079634482670fe50586095805101761f8c5c08161066a3684110868f0fa61f443d88d7f03ca41545af41e58d1e1f4c3cd8f311e0a2d820b0c1e503d6090c119816101760144095868d0556)) (q (ReplayFast.packedGroup 6 0x27a21bfc1fd04ce146c34183d51dce043c5dc837f07110f5626d904905af22bc4f442d59f66146a12dc1af035a071c43d410f8a66136c028898b1a8103fe25e862681ef01d41cb888680eb02f412f826701ee09cc3ca8075022e394c7f783970882204441e8003176e0f5408780ff0e2d03de05e8795072e4a0c2208e7b06a9034671388d4817b02f41cb80d104ee221a036ccfb19da352469d806d1a6503461cb8795017a03441ed8397082203dc1cb841124924292068c0751dd6097c0c98ea0817b20143ca8397017a1a241338f4b05d20c5414486db04a102f61cb888704b602f412f8795072e42941ed8389039e196c068818d05a903461cb831506aa0f6c85283231ad23ac434f82d701860664068926085af0c8c6c1924b092a1cb216ac12d09fa046c016830f06420e5c6c1800f08b247740a189290915096e12f8795072e42941ed83890cba096c0c884ff1da23b9212dc3db09fe110c21d825b13e1064e32e86e8817b0f6c05e41679f922a0a087c48f0a66049c16b40bd872e0a2c1cb8411017a0f9c22289f0817b1e541cb8411017a03dc6d18c0b0f9611a471540bd82ce0e5c20880bd18ea0a3411f84ff087611ec66b8883021e1c7c26a81930a660b5226accaf05ab34b468b8bed1a7a351c61c8c9918da0b5425881c309a9059e1cb80bd18ea097c3ba828c81ef067c85240bd872e073c20881c9029a042405e801302ce097c1fc828d04a227c40d682bd06ca34b46868c6d01ee32da00dcd1719de30e4157801a8f4f009c00982508f3f412449947959fde146a3c7c533091e17cc5948d48873311041cc85788e271c4c65547878cc2388441e41038dc2040a216cf1710e21194216852287573d141d545b38f4e16ca272c68711790f8e3c38f4f07ca1a1c1f184e48f0f1a242a8911504ce47642638787061e189489f8e7a8f0f099c2a88689222a469c8ec84c711ca429c2118e7b0af2230414947798d061a7434f8f890e0e15441338de3234e108c85347778d060ba4379877584a2209487b4605a386267207ec68901f90eae2eb86050c850b7e6058b2c84cb0cf418c85df0dfe3aec76e829d01320fac16f826480cb0cf475d86971dba0fa416f83ab062e01922afc00f10fd040e3418267070a040c90e85a323de053216fc55f03220b7c66b809b22311d8e0968fac8e6342b424f4445995e1112396c14b1d9d1cae096915709fd1c460e780bc847b04b411e46f38d061ba6330866519b10ffe0e783ff0cd11b8634182670ab20cf466c43f58d0e24242eb83f505851b6e1338689002601d422191b90512199487b464f96ea454a1f1c26707c63d0c1f2864f0c391ade19e8eba86171a1c185435d86ba2daa34bc33d07da3aea334c4ed0179194e02782508c9f07dc764464b8d0e0fb41c440fda18a03f48dc46418cd62bda288c289051a098c1948d9113310dbe2648646867f0a645e7431b99ae370c36d430b87da3eda182c08d2511015604d823f00ea110c096805485d3009c19f825f23710b0e3668e388297052c2e6400580320012118c83d06b5069618586fe814f44344454005814e001432586950fa61ec43cd86cf0a8a1a340d28315046236942ed83e11f720b0c0ed82e9060a3d4c7c782210456146c163846b051e107a182c983168a49f45a781111dc50ba63d8879b15622abc7a98221058e0a3c7ac8eb50bca45ac5564231875e0ba20d2c0050c961a543e980a718ba15142b28da50bc60f8432c8a3c814f192c00286950fa61ec43cd86cf0a8a369405383150bb629f42a58f53044229fc1f082c3058e0a3c2d98eb50bca45ac53d40a78a8a00146d2864b0aca178c1f08668800b001434b85450d2a1f4c3cd875311d22a0c55a8671014e0c145b440a78bb6069414e82310442443444586410ad500162a286971bb21f4c3e8878f0eb635fc3cd866b054e0fe435b831b014e193c557832d0dc211ac28a8983168a397c09e852d1b720dbc288865309d200142b546e18d1a2d3c21cc19509da10e4895431b8a8a0fe434b82a71bb21f4c3ec86e70d6e1f446bf879b10ce21ac18d864f14f91ade2a2864b0d2e37643e987d11afe1d4c3cd866b14fe2ac4327830516c9193e18a8fff0bb6069414e864f04610c162a58dd31b0908c618a81a5053a1bfc75d87fd047e08c41e083450b12068c00140a79bb21f446bf87d90dce1f4c3d8866b22c63cc475b9255044a0c6c05383048c9f08841e3864f0ad51a5e35b8697078e1514226852b1d821acc54246b795063f2452146978a8a00ec32c86970d673f2451e46978a8a00ec334c65914ed17262e488b68cb306543ca812d22ae3b9a325c6d50b8a48d42a246418a8e3eba30acc2d0b1631122fec29d09b11726151813a8a8b00642a24557805206722a2d2390091142e27f8349809e3854099416d99222092024c049008227ca024c0190a8a155c4e0804902da0cf44fe89f70a161a1c1f683bd051e47a44fc8eb513ea101413382e482db3cfc19e866b1bb21f4c3e889d713ee1d4c3d88d7f0a96361421b8bc91bba27d43e4826706921a246ec87db0dd227c472c8bf11f520f1c0b68da9220a24ea024c0490a17142c4e045c78d0e3f8a2cfc6ed164d165e75d90cb08ad16561e382f90dc915162ab8019005e27044e486710d221f4c02485448ae70cb43c0456f8bae3d6a2abc0410aae) (ReplayFast.packedGroup 6 0x1d67f789fb00ea0e5c19e8d37100a39a46f78f0b054237d40a381b91e0e210c6c184c50efa147c137827d19fa22bc5f68d4b1a7a032c61c4147872e351a03ac01b072e42941ed852b00ea09bc1c289130a46412a03ac33d1a6e20147f7851f13f501ce330865b0a463b5200dc397067a34dc4028def1e1642941ed8fef03c2188400d80731a8e01245108d4b0d4a34b2039c33d1a6e00641ed8075214a064478582a3067a34dc0c68d83092600b425f82a1064224a44028445081e37ec3b18621003203dc1cb8073091604da00dc4451e160a8c6fa90a5003606442c48147081e45bc0fbce7b05ad051e00d833d1a6e00641ed80758e0203da00dd0a5067a34dc1cb80191e160a841ed81470822006c837807503ee340c24a89f080373c2c19e8d37100a0a84852904b0a42125400d81f71a05051e1cb833d1a6e42941ed826f110e0e140a3904b092a360a222cf0b0b861a82022c04523ed110e883866686673fec199442d8cee0dac8c88dd688571b2c7f44423872e13921f3c37f1c450f561208040878b45740bf8fda875731742cc438f878e1ada1bfc22100810bce2ac891d1b3a40f2139c6a514b105c628b817084b729841148a2882e319748c7838f06fe13bc27884ed0cca198427b851321d6495c2d082f3075605c43e1825b1dde189212dc1c90dda21ec6004171a31e495c2d0817103fa18442ff86a10d36096c13943ab85e619748c7866524ae07f434f869d035a071c6818e0d119e21ec60086ed23e216fc1de837309b10e3e28b84f703fa3e2473d922e86ff02d40558517040101ae008806a86fb1a446ec866d16650d8e126823900590d5e1a989c086771a9c4fe42d98aa648120c7c2d311a9012e1d391988043012c0f286890096079419d8021031e0b6427f812d2112246216cc33b0096079427782d91e8e417c01d42d9809613c4240803a831f008402581e504ce0cec2d184f700960794133833b23b2131c02581e50676099c8ec908706ae063c21b82d90a962d3a1abc26723b2108c3db8eed1231008602581e504ce0cec2d1860723b2131c13580190aca022c04680ab016a20dc2598e6f00420d5c23d8f488043199471a8021071d0d5e7a8859309fe0cac08886950fa63f0c439433b8032012c2b2833b106e39ac01d433b8cc2309c27f84370a8e0b6218dcc2709fd0796002802e8097079402585d70ab20f14674891d0bfe1c642b2868d053a146c6ce85a11f6a1974895912306c634e429b88b5230204de457837e809700642eb8559078a33a42ff891d0e320a8c14e80050d1a156402585a11f6a1974768851522460e9409b83b50a6610ec64c8d3d1a8e000c548850702221fdc553404b8856362c11e83a4808b0c6c16b804f00963b8c022805305d2023401d8421067613fc28a81af0cba19948da918f1e7645e40e38f4509150cee2eb808d0daa0cec0d383bb031a16d47a286030c850cee36a81ef03ea0eaa18dc2e9011a0c2e2ee839885d347f4107803b003240243298ee305ae005c1748421011a45bc8da81c7077602b418d830b0c06121428d430b841e0eec0e382d7008a00ec00c8653104a175c323826f04f60c2c2e68d8b0c42300427f8b2912261c944a18aa8863700642eb924f119e1734185c6610ee90ba63688e0c85af083c00c8250834b1b3c1f081a506ad0b5676e866324550a0e2f385fa849f32c47ce41c9839607348334169a31e156c748862682433a34740410f8c7a23b2081d0ad211903f68c787c281af31441df40d1a15a126204fd18f1c89024e0588e7480df119c23280b3242901b616980d080370724388400f8d961f02000c00f00020c2a007c0010a361a0c85f800f0dc2040c00d80fd0cc639c494790eb08be230200dc68305d21bcc27f8da70eee223c18d400f8002146c34180f7001e006c036876704b5006e007851b0d06000400d81690086302c6e8401b8a361bcc34184ff067a223c8dc400f81ee000428d8683001e006c036c11b067a46e200dc6f310fe024a007c0f70002146c379806f217e1a0c0fe809f003613f460580d7001e335c6d68e66801f14cc14184db021e133c594806d0efe363c061800e81af1a0c17490bf0ca60a0c1d1800f1f8d027e1ff80939d2a43c200dc0f70002146c379801b00df4a14878401ba17e006a000c001217e146a000c0010c96146c341869d0d3e0484133851b0d06136c15380f7049e0b5427e84f9025a046c499844b09b614cc087878f16520d6c5f58d331a820df401a80d700de1dfc378809f0df6024c61b424f89b603dc12784fd07a9093e26d824f085a0b5a127c4db049e1e7c00d42d590fe09cc13bc4ed089509ce26d8533021e31a47ea826393722ca200dc1fd09b614cc087801b16522fac635815d199d048613b82730241093e0fe853319a22ca45f58c6b02ba25c200dc53303fa1cbc42f8869049e2faa000c2670a3603dc16a80010ece006c12d812d023613e4341833d1d49006e3b3827304ee136c1318c0b02d213f4021846500fa3ec400d42638a361a0c26d82631dce13fc2998665248a0cec1bfcb291a8d098e28d8683008e112419e84268003099c28d84db04c6097c1bf83e70ca60a341d18d910652157c0598fb108ce00021f3c6830d3a1a7c133826304be144443f8775046631d401d86610776268a1bfc4db06fe302c7fa83d59266))) (q (q (ReplayFast.packedGroup 6 0xcfe19f803a8593073416445a391160efa232c0b10f0509a613490b0885310a4163446188ca119c01589c485bf0b7c23045a182ea13fa03ec8fb00f9091634390e107da433c84581d3048a1b0a0e4c1c91c2516660e4887a8b2724c40f389b08af7014c1084521a53600ba1ecc3e120023ee436180b1090e07ea0fccf5314f9078681581e0838f071c0d081f8876b00641da43a5873e0064289800086fb1544290436184420382126c4ed1d263afc0ca8425229e485c8ac41e39c6609320e3c1c703c50d5600d835485a703bc8cd42c38aa2314a13dc5d70585023604683a482df3dac0b7420b8bb60d82092c5590249058e08a86570fdd00d65518b1d0af6164c01a8b25067a058c69b834700820f5411a8db1032222920b1cb250082091c11a89eb07b210fc7a8802c806b2c7455185930af60cf401a857d0442091c11a8d371632058c6a8800302220d4c2d487570ea22cf459b8b630f5645820b1c68904ce398201ac57b23a600d40208b24806b15442c9848f0be615ec12080351a9609ec6924035891e17cc5918d4b072e09fc138859906fa35746068d090fa600d40b182d30ea61bbc1058e028b332b8c17f8a388b27006c2bd85d923a639322bdc33d0d0615ec729917f1cf515ee1cf833d0f8234dc3bc869f217e15ec2c08c0f07b21e3a2bdc241239d09f617f827c8abf1b547f4454189b632aa257c7e90f6212ba29bc67b0bde147a234c6810bb2392423445218d0244fc2be451f879a193a288c39f0ef1143e85b877d050d0ba634887d30fb21d1437380639ae2018c8a940bb86160ba405d43998bba0e648d942d985b246ca208c5e50fe90cee308868506750d763679117082e073430e40f7889e03da149c3ed067a448474f90e081c30c5422b8fef214a39a46f783db113e0e5c1498411166a03840d081c703f6123c28a804909b60d749328d44849b09341994485873a146a1fac5ef1e510e3630a8c4e8613429c02041e38342078a129ccdf19b611bc5e8424b83be207a0a5c51316a5015628a8513130e14540a580551309052e28a814b10220884902801912b237a4088845e829714544bf85150296001434a87d30fa235fc4bd896512ba3c0c4c4801923d2256462e894a8297052c34a85150496008401d91e913060cf43e88d7f0fa61ec44c08bc91311092e34a87d30f3601241108f531305052e28a814b0496171c4a4424b8d2a1f4c0a58515049639dc1fa424b804220844d38b810a920e346c384370442143c4ac8c5d04ca25520a5c515127614544bd8ca3078e1e2c4be40558a2a01540a5824b2536006434a87d90fba1b9c3b989591e7e388c4af86970036253c6ba896684971a54110824b0a2a01044bf424b8442145402a84e512ca00644ac87d318ba252c22b82f904f9052e1258055090a18ac28a89a71f261f4c3ee879b0ee6094c4d08f05044200644ac8c5d12aa139422b896d05f20c241fd83c70295094e94d805484970064242851513121a1402a85590c22168c28a824b078e099c2a2865912f9092e28a89590d0a01542ac86110b46094c288866f0d1e1f443ad912904ce257202ac51512f61454337868f0fa61ec402a824b130224ec4be8f85091a3a4a125c5151305015633784850a3e145434787d30f36203c4bf8983131207947a980190442256462e8049129641b402a83ed049622da28fc515080600ec49d44858a2a19ac34787d11afe121428882dd1305121694d84848a2314544bd44858a2a25ec288866b0d1e1f446bf851505ba456c28f89830a2a26042ac8485000a257478189648a3f14544be45118a2a25fa283c7690c5d0bce2ff82f289f30a3c78544e58036001226cc88b1e5600ba26ad1bf0af512fe2a685b30b190eb601383ac8967006425044af832a17a492a85b1051e123438d83c287af070c1eb4161906a05820c5c85b22da062a252c1cb127e2ff48ca40cf8c2603d2066c0cd019e331a126c553245608e41268e85092e00b224cc29707ba0f02249c01b14f91216344833d1f5112062f4870288d315442bc8eab24e9117e330857509fd116633684af0b1d1116015801704a1103e4e885ef13990f8e0e58bfc86771b3c7e742f59e3614ca16bc6d11ecd0b2626480c682f305e490042a98442394a150c39707c5085e0ca829d042d09f671485430a8109ce11c824d055108060e4820084df0bfc85142638e162512116c18103f9085e90b8ffc83c304bc6c9417b82f639ea085c5db053a447c3fe810b1fda130c2ad8d8f0591052e2ed8ebb053a198c4d14147833608b209bc5fd1d760bd435e40f782aa11ac07b806f209211944818029029e16f207bc155194e1c740b5887519be31c40ae8bfe81ab097410b84d88197006453b4075802a22e2039c03b00374294039818d032237ec19e8d37100a37bc00d83971cd2006478582a11bea0f6c03a84151d92104434f82f9019603545c085331a5a351c5bb8a91096e48447e4827281ab154c25281171db222ec0a5827d01fe04da065cfef067a34dc402839700e637ec09385331a8d01d619e80191a6e01cc0f980f680e70cf469b88051bde006c1cb8e6900323c2c15082a31bea42941ed807505261044065851f01aa3b642e6825123ba01cc0098f1c81ab0e5c20881c70bca03fc2ad80d503f62e0434887d11afe0cec6a18ecf0a2a098a065cfef13f5) (ReplayFast.packedGroup 6 0x6cc0438085124e0a6e2a685b6836700740ad83f9005e0f2490589610bca20e441f8087010a06ca11bc0d10fa600740ad83f9005e0a6c19e823711f90a6e00e815b07f200bc14d90e1003a056c1fc802f067a1cec867807f11e21d140408085066a14744858ec3109e0a643c34335803a056c1fc802f067a1cec03f87b120ae179419a803b067e1e1a19ac31f107d0a6e00e815b07f20fb4017423781a21f4c3d8801d02b60fe40178687010e02142768fa90e76151c2db891483db376448f41a79f26235a0adc01d02b61a520d1c0870102021462488eb1861056e44d87d30f62056c0d181ed0032161446887b10e8a00740408085000a3adc0d38fc5092507b600e891b09ca4a2a0d1c0190fa61ec43a981a31f56007443c81ed1121068e00d8def10f2249c0d18221010e021483d834c836715342dc415b9136056c00e8005036623420f6c37f215d06ce00e83d5036507960408085056906ce42587d30e8a021404082b504420074002804111a1068e020801c82b700743e987b11136056c75b81a31f92006424941a391361f4c3cd815b0f623adc0d381a3003a006c53e83611e7d068e03f8083010e02041af8391066a1bd437c823704423c142b588d70a8e1a2433381b3196a30d40d1848883671a2408081b30059069e00e84e510ad056e3e9815b034e006c46c41cd848203820d3c7b1003a021475a831f2502235a0adc7b1003624540a1831f193a247a0a1c01d010e021480d8dd881a31a5400ec83111c607944648195003a00ec345807f01a219fc36586a10b8213b41ee8fa881a3007401d807f07bd007628b81cd003a056c0a1867f227244ec068829d03da0ee4450414382b6050c0e6801d05363f640d388a107720cdc24e80d10dfe1a0c8104337803a47b20d3c3bb053a069c8c7849c853700740e6815b028607b4835833683db01fc37f829d223e2284261829a82b700740408143039a021c0428c2f0e460eec0c683a123da007404080870e46021461783bb1876063414e81cd1dc2056a0a1c1cd003a021c040808503da30bc39183bb053a063461d8ee102860e840adc081010e021461790150a72312c62386a511cd050e00e87231dc2021c04081cd010a30bc1dd8191031a0a6414e807f016621b40a1812d116d050e0408087010a30bc03f801702861e3421788d7091e31046158d73073e30d20a1c08701021c8c8e48c2300fe05342998c13188e262c0ad8bb510fa050a0f6c1cd003a07b41c681aa8537063462b41ed8106020404291c9231e306414e849c839b007403f80830102021477081951dc6085c39181ab18320a6414b88e1210e30740f6918f22d23c246108c1b039a11b4289842b0dd907b60f6811f0922367a0e6c1ab10160734334401d80fe0e3414d86cb082e026404d90db0d420074160852f07820fbc063441780fe026c04c83ff0d96020c0438085227632cc16086a087ff3b7414e834507820fc4125429b9dc223241c688df013601fc10b88e1100e16cc27990f11136239c043808511b2221433b83cd205d049604c809b042e06340c8829d08ae033c14d81250c090e360ca88c8866f13fc77384ef093d08f67d780a78bb60a7405341e5919208f44718ef90032145c1ff8fef10d6144c3a181e4863b235c18e8081010a30c4314838c863b021c0408c48847b49e447141e5810e0204042888511be203446188b109b6134c09e8ca9182a402c64541d18a8a059c0f281d101c615943468a3d09da1a2c0ca912b0e5611220e8c54501c6079400285650d1a018408e912b111e32440978d390b124462097c29d0bb61ff416a81d10ba1047633084ed09de10d2071c00501c607942a2823d15cd038e0f28545000a08f45548545000a07940b380e3023a35f43e987d10ea61d6c18e829d025d047651d8515053a25ec1e081e71579038e002854503ca08f459f8545032219c400281e5047a059c6be87d10fba28f46bf8773023a3c0c53b80e316a904be11e83370f2204440978dc9144d0cde0968ed10cca1454801431d87820f0c1e3832b1b8a015211ed1d50119038e0f285450bea0a742ed84572232165c2b382f901c6026c1a286e504960f1c8be4137866e04da046c23d0d16065404680a10785059e00c8417063a059a20bc2a7082e001403985b4882f105c2dad0ab09f513e61da828c882f006418e90ab20860a9c01d8a7707bf13b4345819522460f7639580a0849b093477343a7872e0d5218ecfc900321a543ec87dd0dce1dcc27d831d1aea386c53f431d863a0064537431d8d2a00147e48019063a29fc7a185e50fa61f643cd87b10dce18c41d38c7d07ba435443b880487bb08840028f43003217947e487d30f361ec418e8a7f0fb21b9c31883a70c320be41f28f4f0d9e012420b911711960b221d3ca7d1eee07e218ec0051f923d0c2f2801924a629f434a87d30f6213e47ac4261903a00ba0fdc3dd127e105a077c3230daa05546f78ec71dae34141ef80ef102e0c741d38647007607ec5fe91a105160a347cb82610b3a2094267848b0b6903be68283df1dae03bc1c981fa8b7b438c6c684fe8b6b1514592403f876a07f46688545007d155e09d855707810a6e01585db0ac20a6c2d845b3805a028466040d381a603645f043758d2a1f4c3cd837481db03b40d545b18b9e4a342e9403f807e251a2d4cde914ed)) (q (ReplayFast.packedGroup 6 0x3cd200ec01d20c5069600e8d0a8347007437b405b803a016a0d0c01d1c01061600e87b482ff007436c4161803a3d020adc01d0db9051e00e870482870074384400d803a0032089c01d0e9504162a886891196041413391a71bc6116c853410b977206144c34105a29211ec2a8909a81ef02a453f40db9ece1a7c38340678d46019c3658e0d13e1021616b82750109034e8a88f94810b19fc089406d89ba466c81d40678a2e25f40658b551f660ec41cf806716a22d54365867f01a62bd455b832d00da02140ac8829078e2272069c39f16a201b409e8aa880db007c5aa81550d9619fc0b0846b09a61502033c39f16aa05545a8801f08d60ec403387670b3209fc1408279204a021403680d3027a079c54d40d39902321c60b8c8d1242160c07b406d98fe309465e8cc3198e04f40364085803e11ac57a84d303ce136c67140678762055400f8b5108d62d548128bc7010a04f40338af4810b05542358a9b00cf134c0f38c07013e2f4200fcb55003e019c0428b930a262c8a042cb55003e019c042814b0dd9034668a8fb8810b2c6c042830b13e10216289891080cf021403389f106461922042c067010a00140688b88810b2434402406780ce2c6c04280d316a20fb42ee83c92296258429a40d3805e207404280d18082088400c80d0810b00640428261151e29545c490c1158d021600c80cf169600640428167144d02162e38fc90109033e5478a551f922e22033c0d3019e074401780671711034e067804104420064017806701a32a3c7118ac6819f09143668b50803f007c06783d516aa007c0678b4b0dda038c34b837501963cfc11580e30d2a1f4c3d890cf051e107c5a7408187c202040e2810a819f44740a58b2a803f2d5488e801f019e2cac069929b01a1034e88e8a5716020bfc0658b8b0452034c564832d2162395493487570ea60f1c5b187490dce1db46b88cf3051e036c2f285430c65036e34286c30d3e33fc06840d394ae08a417f90cf051e35c43a387490f2e1dc4782914316c610144c340d180762822067cb55003e032c51e8fc901a2034c06d8041044204140178611019d0416343833d07da47ac8678dbb05de199c75c81090a9d034e06986871eca0cf41f68f9b0d3e43840a18041117604148f541439f92036e13e8af881a73f2401785ad01a62be4560801d0ce20bfc7e488f91c461b943fb869124220b6c11182e1079604443e987dd09561d143b98cf303b6036c3848741052a3b0c04881af140d034e01780411db208846c58ca5019f388c54d80cf05d1034613e8ae0819f19bc3368b72810b00ec4db401f96aa032c88e801f0dda1b3c35085d9007627aa00fcb55010a052c1f09033100a1b3c0208221046a091c8878d1501a2155c147838b054a388c00f80cf1d6a2b0a068d03307a639ec01d40cf958a241c402408596aa2d2c211800515920cb452b822912221b3c8588fe10eae2d8c3d5868506762e441f08d952236128c36184c903a617942008f5906ba0a3c042403180621bc437d8bdc819b07dc75c40bf803202f205dc6d31e0202ec05f8315019a1c3416340cd82fe039c2898f32817f3de432f86d3017605fc75983e30d42068416083c281773fbc7bd86d3062a46544a0825d0515021e25d8338810b0674009855681070a740a38edc81030f8436781a5053a3f5c88f80990782074c0ef407f853a1564067823d22f9014e0938d0716c500b606980cd1849007600e802d0fa61a52016c053005a020c00e807f0d2e3764348866f11ed01fe016801d0d260074338866f1111014e00c808700a600b43a2801d00fe0204348866f109902060ad8081010a3b0c43c8229123501fe3a2807e810f1d1400e80410442006403fc1e5005a1d4c00e8d771089014e016801d034e006403f886b003a208c0b3883b228e014c87e407f80fe00b4041801d010e20740f64087803a3e4c01088d680ff020c00e807f05b202ec020402d803221ac3a28081010a02fc0168221056a212a016c0d1017e00743a28081010a0104024802d010e23f2016c08300fe3b9c0ca868b025a046c05092970059034605f801d0e8a0204042805300822344043cfc51095014e21b83470ea61d14041807f0442084c0298353069a42bc088832b028603442ec843f0366021c85b926322b217241dd85b0810f110421f80870102068c6248c391b3a339418e837922fd06ce0f2884682871d4c1a686550f3615b2068c1e510a902fe041875302b6007406885db0fa235fc1fc807f0286085c3508049044243ec1a686550656194476e8ebb03360f1c05f881f0d5e17943548d87123d050e0ad87dd0ee61d4c04181430442165c332832b0cc60d3c10591028287020c3a980d111fa3cfc00e40d1866608841a6832b03c641fa041c8d9010600740a18eb6810700740ad83f9005e0344041833d122a01fc0208905107e06543c588e1007632dc1bb827281a300740688143a08a1eca068c0d1003a056c1fc802f0366235c11b8143063e4a0448f42378366235c46f88d1003a056c1fc802f0d12021c04080850aa2451c135833d046e1cc46898c49057a3ae211bc5dd0aa2135487e9147003a056c1fc802f0d1201fc0438085067a1cec2138cb1172a41d41078d128367021c042829a81a300740ad83f9005e0fb411b88d701a21f4c3d8801d010a06cc75a88d88367) (ReplayFast.packedGroup 6 0x63c58e86ed02ee060c59180910762001c34f8191154a096c4014191831e2c741969269146d063e0c285d9164106160bb8183164602447cb85ad07623ecc68e848f1546145c58c81770d3e25bc1ca8c9a8307001c0488f97076203bc1e2896e82ef3fbc048c177163a061404891ce82ef2c9404886950fa235fc3e987b10ea61e6c2b286ed00322c844f48a731f1e10dc6ee81771646008458f905906562f2421c8b5482ef2c9434a87d30f363e3c21b89e90faa15943768b19225619bc33284ed16aa17a40bd4091964a02443768b1d02ee059c0c186d700c228da0c1c4e5163905de0488b2502ee02445928183031e2c9400c8b1d14e63cfc110900d1365063e592809103062c7437684e5146e410c132418d8a3209920c1c1671639024659285650032060c1b2818f01222c8c40e803514e5024634a87d90dce1f4c3a2809100820884031818c831f060c1b285531c6615940c78035164a1a543e987530d0e0104110834d0656110a0c7cb2500320f54511418d803629b20c4c1bf028506161ea8b2483072c9400c8aa303061f4c3a98041044242bc5394183964a35ec551417b8f661fac802417783a22c720a5cceb05022f4a08cc2470081045e1a19296815b02b4068c29d0bb6045c16686ff062e08fc06882d5011e0ffa068c29d0bb6045c166823f0dfe0c5c04580d0822f022404c809b07fe03460c8818d04950036117800c815b0204017409d810249e404e81f313f5027693c8081013a02b41f086cf2236121c361409da4f20272056c4510296146a04ec9fb010302b41ea80ad01a21b3c1f0903322361b0c040803b013a0e0c0fa82c8810302b406886cf07c21b0c88d80811af20e1c25140d1815a020400c80d10082044411085a881a31a1432e80ad0d9e045c27f85770d4102b6056800501022d2a056c6950fb21b9c7a185e507ca02043678397100a341420982f90c622432040c6cf07c20204056803b01a23f5c36382ef1d720122068c081015a00ec0bd817707c2046434686cf003214bc0688d8303f61a8428d85e30092480c35d8e7e815b0f8408c8805000a05dc36780ad0d8611444f940ad82f602041f0811902ee1b3c00c86171b06077c88b80ad0d7639fc02440ad87c202b46cb417b8a62066484740d1875e05ec68a87ae81030f8436780810d86197c22883bd0fce0122040c3e102320344300808081a30f8436783151b7a060c06886cf0b0a365c35d83d8830705dc1f08119100a001418a927f06ba27ca0bdc3af1b063b1a0bbc04102ee3fc4367801907c21a842bb85d91dce00ec491417780821b3c1f086a10aee05dc7734045808a05ea0b7c15509fa114a02cc01900a705bc8f48053017217840dc8f3d21ba426418c8241052e0b3c02c836f056d016625d80591d5105be3318c58817302d405c853a82cb187c0c4405380a63162054d09102dd014e0b2866300a634dc2aa81bb20be22da029c0531c1a3fdc029d1e900a6198425086d10a4602a431d84bd098e06148fe851b07aa049c4f68feb23fa17840c182412125061612088108153128402980a9097241c2054c4cb09ae47f40b240538cc634dc2a8865b0cc212848f481bb0abe178471f9179030a1b44291818f061a191c02983e91e563d1407282cf059615d41dd80a880a700bc029418f9c7e34dc05783eb09b2014e9358052830b15448f486631c7e17847e64087810e074c42041098d9a191436188490d8102a619e82390a361e1c084836d0151050e82e900f096a0f3419687730eb21bac1fd83fd215e36cc06c81b7030903be1d880ee81bb0374254814282c317bc2a483650d2a116482883f521aa36043ec818f0f4a1b9c39a87e52212129c06e8160832f04ec36680c7117e191417386c282771b34306904d1d0d04e61f0813a821313bc728410584ce42ec73c40a99c820d8a04ac6650656317a012c6950fa61d4c0208221004a0d34195873b09de13c446590a6804b00640128403144a1544012920514fe01043dc869f020a08843448695012a0e5c5374095999a04e45414025803202a453f8095004a01041108109150629bc09cc66b05fe0ba48b18a7c82133cf400c8a248153025400c855100821a242ee90fd23ca135489f8197152214cc6a3837122fd009600c802520ca29fa012c62b0aa20a8401291e6812b006434a87d90dce1d3488a8a7f0bca02a43174091808200de01b81af041e1a1c2a98e33048e024485388830cce04248cb40918d0e38cc014833d046100de11081a70e8e1efc03182a7046a091c00d8037051e0ac415a80910c5a025457987150a56117457340958036088432086910fa61d4c1a981110129024600d8247046a176411081a70f7e18bc2f291150122087c57340918122069c3df86410d221f4c3a98353022204e4884907713cd04e683b89de812b006c4eb8191046500de11081a70e8e1efc031801b06ca04e42f2863105f60c0432086910fa61d4c1a68353065e06cc15a8037012a1bf439a82591a1a09c467c41b38442069c3a387bf00c6397409c85e5038a18c417d81b2838b176482941b38036091c11a85531c6616b411081a70fd60d9432086910fa61f643a987a5069a195419782950e7a1cfc39a87650412163c0d986a907ae1c520d9cf47161d06be09c8e5d0d0e130c2a985d91c6608d412385790b120d0412741a7864e)))) (q (q (q (ReplayFast.packedGroup 6 0xde00e800d09a618ac23584db00120e7c6a1401d8a260026004801d16aa1ca45a5801914ee00745a9800916aa47a4359401d93e200245a9818300a600bc00e82a7008a016457c90ff1581007602c8b530306014c01780090c5602b4065803715f223e456083cd023a48dc5c38257003a113201bc0370159032e056805916a6060c029802f0d4627c47fd89f1026e2a2a056c05916a6060c029802f001227c40228a4e80b32d4c0e88053801202b402985ad00b20cf45a986950fa235fc3e987b100a62f245a68b4b16a6002401089f080a7014c056c0ad16a6059c51e40ad9cda1a8c4f8800907322d2a054c38f1945014e01b8b4f003200240c689f0806f0f545a9401f9ff6014a004cb5301520f540658037169e02b45a88b530d46007c0c18037005e1a543ec87a5167e00245a683ed030902b65a88037169e060c01b8b53005e1a543ea8b550cd602b43e88d7f0fa61ec48b18ef706060f1c067833d17923e940828b86819f02a45a98b5522c619ac34a87d11afe3bdc3ec86e7228203e40e184a9054e1f4c3d88f3f044a49544628290815b2be457e85e9067a05ea054c15b006f2d4c00c80370152033c054890d13e201945a980a9006e07445c440a983062d4c08c80ad025204c47e48143146205840548d81209e179407a8afa8153060c45186a316a60f1c054416193e2060c5a980ad02623f240a18a31114601920a1cb53015a04c47e481291bb21f446bf87dd0312050c515816114a20cf42088d81078e04141df4143823227c42ed856700ca2d4c09481190bb6159c33586a30306115c2ca80a882632d4c0948dd90fa235fc00c818314e204c40c78a6721ea06fc2f28142831f04a4098801910e601944f84131830600645388b531bb21f743b987d90dce19ac51382ff026244d46cd8a8d078e299c0c2c267067a1a2471a82e48253032c5a980ad1f9227c45aa80d1147902b601b80ad16aa060c57c8b5313e203440948a4e815b00dc47f8b5313e237643e887dd1afe061403280ac830b2d4c0c18af904fa293a08cc22116a600dc0c180cb02323cfc57c411996a600dc4f88e231e7e23fc5608695034e1f4c3a3876f0ea60d341958065149e35c47899130806f00640c18b5307aa046457f8a711462064411080371c462a6a08ccb5300822d4c0c286950fa61d4c4f883d500322a3c08c8e3304420d4c0888003846a47440018285214d06160c28b530aa6046471983d5031e06441108235035e20f40d98a2b0d2a1a1c3e991130ccd06ce13e8b52835f06441108b53030a063c5aa866b05d22d4c08c8e3313e20f5451586950fa61d4c1a68655004a2914528904f09c20f1c00685c9087a39ea0c8c04116a5063e1ea8019144e1a543e987d90e8a1b9c1bf8062830b2d4c1ea80190ce20104110818505d2388c513418596a60f9c547414381ea2a32056c9f11582060c57c8b53015a2d5409b81bf02862a2a0c1c18316a6061447f8e6d03a106160c18b5313e2063c0c88315030a001405fc3db0e0202fa0c8c18316a6056c2728b8701022d546ec87d90dce06445c490510a7a44220c8c8ef02b5063e5a98e69000a06165a5818381962d4c0c1801b07ce2aa20c1cb5313e205de1ea803a82b700ec4f840458aa60112097c1ef20b5044e06c81128253007c34a87d90dce4252092c3650a8904761e691290dd6387a054c02f053a176c1e09119024a0122048c0d9036e044a01ec59d1c1e00ac231403584923222006c03d0122003c0068b1f012200f428b80351cda0e9201ac56500320d940488511006a219201ec09101523e5c01e40dd8d0210fc050917e807b2b7c01e8b27154606444b781e70c6a14b458c40a9963e00360068b27007b05dc04886cb0d4100360c280a9146e03741968365015219cc0bb80911df204a43508b2313d22c648ad87e90fd61fb43a9875d215e0d3c36f8221022200f408e800d164104767fd9119025e047469c84fe801b1ec42a687c9050644cc27584e9040e003206ec17701223be40948b2301ba2b7a094c1771dde024206ec6a30bde00d4094805d03060f441e7815b1fc23c1419787990f3609646bf87bd1bf240fc31780dd0c61056e0c783cf07a201742a485ef0ce608ac11288dd0e661ce439a8727028e0c0c31887bd0f7e1eec3cd879d1afe3efc3f2903f083a398c0ad850106621ea20c7c5490bde19cc0c787370b1a12a4283418f894e12c47ef41838f8e150c93641298a9217bc339858f0f4a1e743f687bf246240fa054c6a30152060c59185ef030a063c0bb80911df206140c18b2301522a5419e80910d061a8c01a839f045204a20c7c3ab0069061600c8a72830702a404890bf154502a60c280a9163a00640bb80910d5a060a0c2c0910a2e25bc1fb8019012202a458e853716461b441e681770bca17c432282f907f61db43a990b11de629f2054c2a70ce602448888b230bde147c0bb910b030a063c4ea832d007602448888b2302ee154c73d8e5309aa08841a687511afe40fc29580a915c1064628b8090831f02440bb8ef8830b024400c817703073be45364177803229cc4f4817724662c720bbc5650b3e05dc56f8183030a2c8c2eb91ce830b060c51b822904de1a7c04887c11545060e2ed8b210aca167c0488ee1164627a458d8b19095e0b720bbc18502ee176c5904177800e29cc0488f97163e) (ReplayFast.packedGroup 6 0xb4c00682ad0b26094c27e886f19ce331467085af12a1020e00486cd0ade01ce01d808080c7181c00486470ec2034c7ca801905ae018c169801d1e960a3414587a7041a194c80980be80c7191c90182f108fe405a00ec093073500264658009003a3e5406980628013034c7ca88cb0012018e29787b680130214004404980320124040401f82be007a024d1e901060124012806500c601cc29683cd065a18d408a800903b602f40ca8dce809316140244083867a020c00440e18dae3fa2067cec1001d000e0018b5c817f000c08540bd8006261a056c00316c502360018a088103000c4fd407380062aca032c0031501018e0018b488093000c578402580062dba00dc00316cd00160018ad715b217a456e400380060124002807300c6020400d845f1ff1006e34684410a36232c220808d04421a543e98753017a0d34031839d004a41240018065216e020479b815506620d4c00685dd23ca0d9411a91e3003620f485381451c8232640568cd103fe37944698d0300ee22ba056c70f0281020634a87d30ea60884001801902220d5a031c081011a0cf40018049046a091c0318f6507da1a1c41e866711ea11f422f40638006012411080ad01021a543ec86e70fa61d1400d89d713fa27e403182ff22c627da05ec00309f502b603280031369023600d80ce81030014039c00313e501960018005009209044f940418a4a003a01bd023001d0086276800e8007000c0108037005f243c0074003805e006c8218073000613c4277830901c1000e017801b208601cc01080050d1a44ac5a58021006e00bc00d904300ca006402080bf000501ce0108125006d00be01784ed0042112c01b402f82ee0382010c02124b200145a5801b0042475408c84ed089600ba010c01b000a020401d88cb011a2d2a00dc02100360f54039803701034a6c01d401b8042006404080371cda0e5c0e6801b07b63c2c852835505d601041c282350572051482588a5026a3b9a040c51500420f541d38021003248e40204021800a00841c989f28043006407a831501f2008473683db0e0202f2010c081000a2d7c07a80f9006e0c54040868d00423ffc08c80ad0e2a0ea42264021800a04140108b5a820b00145ac40f98a8a001408240f5800a27cc040803b01c23f741ef40e1800a2d2a032c26500c902fe15191e0812b175c30086870211008607c800581ea159401080050d2a1f4c3cd8753026e3b4c0a180e1017e08842b88f531a6207e421b88db0d12025409840bf862a0c1405f40e18286008400286950fa61e6c07a84ef09e203841108cd71ea6236a0a1c4e5004104de02482211e7e13ea054cee7001d0086010802f0d2a1f4c3cd80a91ea608840248277001d04c618d866681530084017833d13ee003c48780828043008407a85db0c561a340e886971c99008607a8021026204dc2a280490d2a08843e9879b1ea6050c5798ae501522bb20a1c0f5004204dc02482210d2a1f4c3cd8f530b0a2bbc2728b64826f008409b8aef000a37ec007413781ea04c4010858503a20cf40418ae682630084040813115dd00860e88021003204c453f8f3f001e08844878048826347a407a40218042074419e800f13fa020e276912280430fe4041802f004204c41e3800f0f1627e2010c3f9005e37643e88d7f0fa61ec4351814302b6113409b852b21523b3c4f880211325056e1fc802f028637643e88d7f0fa61ec43cd83c71f4a056c7a990a90442012401081951699056e0078e9313ed050e3518143078e3e9431084b2828737643e9879b01ea113429584a1026e3e3c7a9843704420784024413799462d12041c0f503a21adc1e38d810bca37c4098800f067a39b4092808321f60122098cca3168d04a6291800e824f202c00740f583a2059c07a800f1ea226d4092c90f07bd03d601d86950fa61e6c024881b13ed038e07a859301c5048e04e8dae823b009c71d4119832a0a7410b83c1224e11544454105969613b422589f281f317a472f8b4081eb03d407c846d188a33d41578d1e81f3346c61f82af19e103d66908cf7055e3132071cce319b611b466f40dd8bc215441618f8909aa0372067c521006d032e33e8cbe815b049c07184b6802f005400b8562806f02b401b8221003246aa01bc037019617640568019019e03d48858003888e38cc00140f5806e39ec0654003914a046c00140cf87aa00da065c177006d02b6020803783a22aac01b812518de048c092824d001d019e87c8210806f00145a5803700ce1fdc0028aaa80cf001c056806702223b9c7d084ed009205b428540ad80ce3d7401b80490442388c00289ca80cf02040028b5f0b0a00145ad800d000a134c2408b5921ca17942f780f516ad00de002800714f1003e007803715cd016670684da808b133c006400f803a002436989f1001e145c0c58e0d155225f459f84db027a46141d88c94801f00247f7803715ea00241cf86831bb62bfc0228afb003a00346db800f16a9011601b88a3001201142888af8808b00242b2801913e2145c0224037803229dc01b8517001101161cf85131d36000201bc0370089014e19683cd0ea9011659f897d03ce01142968635155100de00483f913e23a6c1d2897d0aca011401b832d079a045459f4037806e2aa2022c00900ce2d5201bc009006e011485f8b88808b00dc004911116a1)) (q (ReplayFast.packedGroup 6 0x1401c803f01d900ae32f8039077d008e00286c500561b22001c025052e0a3c819801b000a0064032801f0006008c01c83bf0cca0cac32f804100e21b0c01f804b091a1a7c0638eaf01321ecc16781ad064e0d2a011c0390056006c0128297206616b400283bf0cbe1b14011804b0d42187416082bf035607c407384f8806b0b040d5402b800a1ad401c83bf0cca0102012c0390781006e00280d100350016024801f0006029c00d854b0072009401b90a50f8a01fc1e380ad01ea01c429580b909ce1994019802b043a0f0c2d9828f006a3dd4032832d000902b603f8039006e449c047888b0982049a03fc037014e006c01c802520660efc3328071008201fc246852b149a02b201bc0390dae1a8401b83c1077e0b0433281ab00e201042609010806f029c01c8025078e038414c82c1076e06ac0d680d7039600dc07a80710a7600cc01580f8806f006c24690f3015a1a24856914f093600dc07cd18f023e367a070c3c7003600e41e186650cbe198c19e807100821234843809b0fae43cc17885ab0159029e01c829d05aa01841e0808f00da012405386d680ff1264893807f00e20104843904709823ed4206409b87860f040ec8f10803f040c00f80e1020600e407c8fe90172041426080710cca00cc01583bf06c616cc2048407013610a2082c0f90072126489380b9018e168c4459011025e1994331834506860f0492682bd00e2225491f4103803201947fd801b00723fa407c803f00961ae435a86b120660f041df828f052e19941958663018e01c404c848d210e0acc0d68bdb247e0444056822106a215343c940f9807203d401b8041011e198421885e10b660d8c8ab857e81eb00e400740efa2da0102072d16d029e041c33340e3829633dc03d8cf481bf338c66f807b17a103566398c630c5a31da069c4f70aa21a04333843f088e232c05040bf8a5a0f340b140b787623f6a052c51309b5027603d8d42812b0084094400d88ee0032049c4750019023623c800c810f11b4006408388de003203dc471001901e6239800c80ef134c0064073889e0032007c527001d01c6294800e80db125400740638332003a02bc497001d0156248800e809714c4007403f8a5e003a01ec19b001d00e60ca800e806713cc007402b89ea003a00ac2150029008e0048622803b444401e4017803203ba00ac25f01a900460258009a3d2002400b867f0055002600b827b00121b3432683250c8600ec46588bf006614c44f84009802e09ec00a834305c61b34004801d0cca018c01d8023012600fc34e822d0072143c00886390d8215747b487b68023004411d86468073005c366803f0d3a09fc140827b00761b8c00a834305c6008c1169183001200743328063010630943158cc3197a00e4663403f802e00ae13d8072804702742b44015802e09ec00a82e3003a0024366835901be00ec00c87291a6e0bb409f83bd01a649dc3db80c70c8e1afc2508523179604840388eed0555005600a85dd221500560158023002a037c00e801704f600ec00486cd00aa191c30680a500ae01b403b807901ce003464884631f7200fc34e827f01c501b60799195013a08b201fc07701ce3ee401f4057806606e445f40558046007400b827b007600243668325064600cc09080550502376c01f807b001a32441024055804e0aac648803d00aa145473983b502dd00f62898c9080671b3436086c507e222fa00ec01704f600ec366868707da422c7cd89610525005e00486cd0032015c8f4801d0d0e0fcc3948f6507da0cf404a908b1f360efc01d89610c6e034c28e80871e8a08643338017217e094424291c6803b47a402b80090d9a35cc019803b00da037c1ac8063002a00ac1a1801d0272023401e83f102560efa01ec0090d9a0d6401181090c7a04ec00a9227003a138c6b981971e8a233c075800d007a3244129808323060202046c03b00121b3431b809307861b0428e80d280db47a402b8033007600246b986cd0032197c33f92930e52006c465809324d60ef4015820d07de41d433f80090cba3d140068903192213fc01f91df016e24dc31e828c80af47a403680c3015e3e0403680bf00ae00ec36690db011902fe03683f1016a18fc31e810f0212391c32f8531030e023205bc65d2375024e1f880c11b7e074c7eb406d8d9a006403680b7018a183c06f83ef0cba196c72390a10a6a383404991e909060c4417b80bf075a0a7c0219242817f037c32d920523d2197430783ef00320bdc14f8775050d01b646580bf01ca47a403640e580ae1ffc0788928817f1b341f0809d1f72090c189406d817e232c01d8f451bca01cc087806d016627dc01d800913ea444400c803b001215341438eb902da111423191110032460c366867f0f4e1a74716800d219e094c0f58593138e21bc4ac8a2f1269034e0ce810d0e4102fe4658f45003203ac8cd80bd9ab2003a008c01100460064143872904a102160bc84fe81070ab42c9406384320d62019c0091ae61b34019865b0ac20d6200ec0090bba442c8fd40098ec20f8436686070012018c00e85df0c89018e2ee8644803b232c004876101a6181c323801d190a480a00ec6070d0a3e5478686070012191c7ca8761003a018c25d86cd0ade00641b9827105d600ec04183b311520b7c34286070012191c366856f1f6a040c7ca919b01ca) (ReplayFast.packedGroup 6 0x13f400a8049020e03b203ac0f1232901a60c2869f014d011613680b10f99010603a81b3008203dc6688125019a01a40228e0d033d01a6668853f1a8d011609280cd01763c5c69e80731c1a056a020c0f7017603340a18467033601d402280fd1a86034c034804100a1034e05d80cd01fa03dc0a180bb08ce02b2022c0cd017613f40ba80fd008901d606680bb00ea1a8c07b811f0286034c2338155009213f40ba80448093350c05d80cd0286119c35180d503360124020816902ae080c0d78d2682af3f544bc86a517dd010605d8467019a04940bc80110cba0c9427f84370f9a01040d64155819a02ec07e411f819a270c08f91df1b1a02a2076cc9301da332a08fc0f7019a02ec4e1806f1a8634f4083c0bb010e32646688d3502ae13f463640ed82ae319a04ec07700122d1a03ac1370176027407680f700ea05540f3811f00e633440838d3c823f02ec08f81768137136c04d8d4282ef04545c2411f80ea055408f809d024a2afc5bf8549145e32642e28a2c80eb01d4066899480eb047c05d809d00e603344d089630a9228bc4aa81b3024a177c03a411f8176027407680f7003229ac0bb801903ce2a240aa8073027a324c63c81078286119a04ec0bb013a047c0834177819a2562083c09d01ee03344d3409d81da03dc04e8ad31686079c0aa813d18f22864067c0d5019d027607680f7155a2d0c0bb813d192602740f38c78813b05540cb8199013a2f02076c12101da047c0668106823f00240d940ef8012136a076c0ed026e03ba08ac077022903b607b813701d9045626d8d4281db04f407680bb004201cc0508c9281ef02ec07b410f94ea2a0c53180bf023d03de0c8813709b603dc6a1807701362ac4196811b079a06cc08a8b4681e303c408740f78032136c07b8d428367033405d84db00a2350a0d7c0871a79005600a925c835b34bc3e68be6835334ec69f86a51a51034e0a280d28143367478b8128800f001c4d240838106356a00ec4c50cca495a003c0070141000e00e8002800b001c00240dd81ba000a0d3c007045905960038164833f001c446419da222000a06dc0db000503f600380fc8337001c8e64199800e07240014197800e1664001419588d2000a0c8c2d70005063e1be8002831b001c0e3418b800e164a0b8c003000e05c20c4c003000e080200ac0070029027e003809e830f0bcc0014169800e05a20c2cf670005060e288800282f7001c1d141799bb6000a0bbc833000505ce00389e082df001c4e3416da04a000a0b3c00704c5058e93a800282c32004001415f800e21a20aec00710bd056e00388608297001c8214145800e43220a1c007231d05060039188827f44e4001413ba032000a09cd03d000504de7d98002826b1b2c00141318d32000a097c683000504b63408002825719fc00141258da2000a091c007160504860038ae4823f001c537411b800e2bba08cc00713b9045e0038b04821f001c194410d800e07f2085c00712d504260038968820f001c4b64105800e2c42081c69d000503e60038a3281eb001c51a40ef800e2a82076c007161d03a634d800281c3001c21940d5800e16ea047c007011d034e00387ce81a3000c1cf83b302e622a407740c580e617bc6b5409b80ee2db2027c0c30166031425d804e81033a640404057a0e6000a01ac007004200e4067807100ae026c26090110069033628b80028177144c00140b7873e000a03ac00305ae204c69e400780060ec4003406581a6000a00bc93d02ba0352003c003000e145c00b8d8d0a26136c00190bf016d005e00180650a2601d400b89f900ee350a05bc0031f2e02da03ac0030a2e019449d404f92520252003c003076203444ad80031f16197428985170642001c90084fe800f000c7c5865d09fe000c1878f8b0cbe3fbc05d8d3707623e5c0328513000e145c605807503ba0d2402790a7019a42ca068c0031f1619741d88f9700ca144c28b8da308ce0344705832309be168402240d18006145c032893f1f1619747cb83b11fde144c2d091948177000c7cb83b11fde019428b86d3062a3c042528eb280cb000c1d8806480f301e45fb808717fd020e6b08083180d01e603c807b1aad019600180e101a21b4c34e865d09fe04b43508f7b0a26145c0328415083203a478781ab077602ec02285d50075019600180d10da61a7432e84ff1f660192070c393014b029400140d7807201c2068c0030762000c2898fef1ef6145c369927b0f9a3f6c26d9049015b010469e40a78006034c7c440a180063ecc5d58b0b168614b405f8675159e1a0c1c483c71f76375204ccca700f632aa047c19f03f900ae045802a8103367404a407f81420d6a032c021033e07d4093807114a6015e0608dde809301ec42e8c66808302745f6403780e2453c020403380720102017c32d0cee1daa001c003010100ae04780708007000c012c03b1196006e01c80210e5600e400d81171d061e4200fc42124e5006e019805700e100168ea8039004201c408b872b00ae2262001c005005e001400183f107de0f8406786b923aa1a8400d80391b9e06ac92681a90582008c08d851b0786130426285b3087622ca00dc0cf000a000c01f8039000a0f848ea83ef10a60fc400d85ad003e031c01080e700e20acc84382aa804702240de4003800a048c8198025052e000c15d802b0046))) (q (q (ReplayFast.packedGroup 6 0xea003c019000202544388127001e0034027805500da04fc00d80df20ea033427e8167039e056c0ae819f10de01440624001801e003400384c5009e00fc26480bb01be03340ad815d033e01cc0008d64800f003c010800b00e200547d8853b03ae02ec43884dd000e007c02b8f08802b003c0048015019a22a400f400b801e00f4031853b0256002400a800b003f02ec78b80cd001a136c06f800702b6067c27e886f00e601446b0400f801a008402086a10066009401c80350356007c025803f004500360108041001e003404780cd0176050c02c8467000e13f401980390281003605d80e7004205d400684fe805f00846ce802f012900ee6b38c0900f6358a017c4c51b3a0bd2009c7cd0109003603a87cc800b0ab40c54001800200542f7800d0be22b542c18005081d00362f28161002a00042f880570076273a000c00100320d9435180cd021e2562000c05b0026162c017805f09ce15242c1812109d213ac03c84371f7e01743d087a3045605fc3c487590dde372405d80a1001a014c000836680f3139c1b28ddd09fe1d4403c80bb1afe028465383690a06375a02fc549065a19cc6f687810ea210dc6e481110151017663290ae80a7024c790800c805f004c02e805f00b6152419685f70bde17e433983cd01223b7c053809b0eda1f2428180528027016c196808d079a36cc017875d0ede004c1fd408d80b602ec02f8549065a17c42f786730bca048403985910f5a1bac1b580cb011a015c0668108811b0f1c082911f01e9017e356805b80be016c2f88123000a046202fc05b0bde17c40ce81050bca017c3a8875b1db20cb4066810b02420d942c185e51b8a04f406588710d4a162c65388a91fa5017e15490ae80b717c42f7805b033a033404690af00be088472980bf13510236193809e80bf067485782211ca62e0a02dc32d0ce602342c380ab1dbe027c3d4805b1f82140c29584e7006627fa02dc05f0bca19cc2fc85ef0bee17c4046809f064e42bc113805d0b0e09540558edf065a1ea407d84e71b920be417e805b0c6a14ac0e081a1006604a420d8a11141e01b46da81250c89016e0da8e2500b6069204fc3cd0ede1fac04f40ab879a1bac3ae87f10ede027e807853f07f902361e6832d005e14fc216405f8be217bc2f2805f011a045c0b080f8811b0674082918d01e9017e2f285ef0be2023402f409b87fa027c1fd408d865a17c42fb85ef0bf219cc2f2808d0135029e31a809f1f8102360ce83cd019a05844a788510119026e1e680cd0136029c8c6895310b20232053c0cd079a245c046899e813703341e689a9124a02360488dc480bf017c5c18a4b231a2df202fc19d02c2291a029c1210ce60f343568549065a17c42fb85ef0bf2179402f805d0b16024476f805307f61db43b787530f921e141a784e7014e026c092811102b2058452485d70c86120c266808c814f2e0c52585db00821a82029c1210ce617e42f785f7079a1ab402f805d01223b7c2f882f9013e014c11080a71706115c52540a78d5a17940b08a3a813f06d408940918dd61d743f8876f0d560ff404883fa80bf152419683cd0ce600bc1b5842d036e1d7c3ae87a50ede16441fd805f0225026e0ce81250242033400c816112b2263c4c6894d0bae08a432282f92145000606880008133038c000408f834e0002045c1950001020e0b1800080f305ac000407784f2000203ac17d000101be098800080d70a04000406984ea0002024c27f000101161388000808303a4000401d825a3a7200dc48b000d003e0008181021a000405d8181008204b407e801b003a0114024808f02ea003a024c17109fd0076000818101aa065c1558d9d003a035a00dc0010302006c0a18f0909ee035a022c001030206343b3800f801e001a00dc001030203a40308045031202ac00d4045800203a4030814b003501060008f3d034e065401d402981322f1a013c61b098a04ea00ac0b70001004e29f8549079a0cb433b8dcd201e10b4286821d0c6a0894114822b0fd2017412b81b501b21d4c6e48e2500b61d3c0a3830709a23f7a005c13502a5001e03c8082800304dc06680070026099c8638013000e099c013801505123d2c000800b07020dec2ac81cf177500060c88013003202d40ea814902f6060c7938cd708b60002005c013025e0e1490e800a804f064c00940158176001c0668013003201ac0c18000800f033400a819d0176045405d8015033a026c05d8027002a06740148073000d00a6013852d005202ec00a819d002604bc08d81e7067a491469d80d5199500a600a819d0365009e00a8027033a02ec04d4027968604840ce80bb004e079c0148041091e2e0c2f88cd3019e0432020c013025e394c73d833d22fd00a603b85ef1a86027c23280ff19a5009e05d8b43033a264403b85ef1a86119407f8d4a802b02ec00a80130032049c0458000802b004c00c80b90001004e0668012801f36740074013802a053c0148013004e0544060816d02c9005605d804100d203340208015048206740228049015a119403a404980820054120819d08c2119c070828a808b00540208137033a38440378f3301d6156c0a28fb11a86026c0d981070351005602080db01760054885858103ba03340228da6802b033405d804101b61a7c081865b0afa41240ce84db1a8604dc04d80511b4e) (ReplayFast.packedGroup 5 0x2ec096800509be037c008801b086e02bc0608007001e0334010840b0046062c156821b004a0a940b78559045209a48d180e503d1002e00280af000e033405d802100f9001605d8021000e13fc0408021000e13fc21b80130016003c0208001019a02ec006800501121d9c3bd804d1c6e037406f82a700c20b1408e8e170f1a03240b78173029a04e4014886f178617940da805105a23bc46b08cf71a42081c2568290800b008400384ff086e004c005800f0082033405d8019001a00141538fe900c2223c7a4814d002a21bc06f895900a2056c0b781731ac232ac389854b0a1214142b94005800204b40118005004a007c6528f9f0b9614ec04a4025800202ec0c7808b05d5008e010800709fe000409680670aee020a002c021000e13fc0058001017604b40068023111e3d2400f80150ab2037c2d380690009008e0328000803f004c0209176802b00040968022800b003c06680048027002c009819d000e003c000812d019a02ec00c800d004213fc4478f49002a007c32386090c160b7c06380f30047011c03b921a803f000405d863900d202042d2401580820004066800b01760674010800709fe223c0a681870012003c00c800d0c9a190c035860905be14ec784886f0fbe00ea009c00f0082004c2e28f7e8027001c054400b814a000400491c5017600640c380bc800f003c06680bb003213f400590690086004c00d8007003e008c8e280150129008e05d84fd001e0064066800b20d2010c00980ef0035007e00780bb003203340059069008613f400991730035001e0078019019a002c0039068802702ec00c800f019a302c6ce8e570129004600784fa80170084000812d001604042ac8019001e03346058036801702ec00c80cd001e13f4099804300160b7c00d84db00821a84000812d0042171431b85d71f6a3bfa005c00f019a006409980078086013c00080bb09fa006c013802e8003033405d8001001601ac003400b804216f2003c001017601243b3800708ce003c020800b02b6067c33c807319ea311468f82af0316166c16385c502e60a3c0b385e7097d002e00080bb00921d9c0038467001a01046718cdf198e32f4612808719b61f3403b80b11986004404b892119ce01cc04e8626800f02ec00080210166033400940018176000404a800f000e002c00ac01f003203346058041002a126a00fc021008213fc45680159de6136a005c007000202544388127007a003c010802b001a006c06f806f019a13f40e7815b033e21bc0398015003e002c0048050803f31cc5fd8031188500562128021009a01fc784400b819a000404a8871001a037c007815d02be)) (q (ReplayFast.packedGroup 3 0x40208003000e01a400e8e711d45001e00580050186000405d80210012061c8b9801b1e120bd404a4003800e004400080bb030e06740058005015e003c09680cd001a00848b980a30036037c001857b03160b8c1564011800a02bc02080bb0bbe467a003c00b000a06c40578007001e010406680bb001a137c00d80df086e00440b380131fd2018471b816f02e600b400f828f002a0b4411585e51d2e17b42f580170345007e00580010176001426f801b015e003c0098e3721d20b1c0228e70802b003c005800d008202ec06f80cd003601840b98fe902de1a8421b828f057e0b4467b862d0131004e005800d0002) (ReplayFast.packedGroup 0 0xbb00320334007800501860b7c00280c30182))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27779 : (runProg 6 (evenMask 217) (s27779,get4 s27779 0) p27779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h52 h64 h84 h93 h94 h102 h106 h107 h108 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u48 (R u46 Z2351 46) 48) 62)
  have u38 := (R u62 (R u48 (R u46 Z2362 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2364 46) 48) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27779 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3982,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z809 u112 112),(R (R Z5024 u14 14) u107 107),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1637,Z6868,Z1637,Z1637⟩,Z2853⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4322,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z5371 u38 38) u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 Z1853 108),(R (R Z7213 u52 52) u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z421 65),(R Z4630 u45 45),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1198,(R Z5630 u45 45),Z1198,Z1198⟩,⟨Z2200,Z7615,Z2200,Z2200⟩,Z3382⟩,⟨⟨(R u108 Z591 108),(R (R Z4854 u38 38) u102 102),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1386,(R Z5810 u107 107),Z1386,Z1386⟩,(R (R Z2612 u116 116) u122 122),Z3649⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4048,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R Z5056 u14 14),Z864,Z864⟩,⟨(R u1 Z1674 1),Z6927,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2873⟩,⟨⟨(R Z296 u102 102),(R Z4438 u45 45),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1064 93),Z5442,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1923,(R (R Z7270 u52 52) u116 116),Z1923,Z1923⟩,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z478,Z4702,Z478,Z478⟩,⟨(R u84 Z1225 84),(R (R Z5659 u38 38) u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2339,(R (R Z7725 u52 52) u116 116),Z2339,Z2339⟩,Z3437⟩,⟨⟨Z680,Z4893,Z680,Z680⟩,⟨Z1430,Z5860,Z1430,Z1430⟩,(R Z2660 u116 116),Z3782⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4110 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),(R (R Z5266 u38 38) u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u106 Z1752 106),Z7016,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2924⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4518 u38 38) u102 102) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1112,(R Z5482 u45 45),Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z7420,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3258 u125 125)⟩,⟨⟨Z514,(R Z4746 u14 14),Z514,Z514⟩,⟨(R u121 Z1277 121),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2463 48),(R Z7760 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3524⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4941 u14 14) u38 38) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6754 u28 28),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2751,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4262,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),Z5315,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1813 u107 107),(R Z7108 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z4546 u38 38) u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R Z5590 u45 45),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z7477 u52 52) u116 116),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,Z3325⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4809,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5743 u38 38) u102 102),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u121 Z2551 121),(R (R Z7825 u52 52) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3579⟩,⟨⟨(R u48 Z768 48),(R Z4987 u14 14),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u93 Z1583 93),(R (R Z6837 u52 52) u116 116),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u126 Z2816 126),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4002,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R (R Z5034 u14 14) u45 45),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1642,(R (R Z6881 u52 52) u116 116),Z1642,Z1642⟩,Z2857⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4335 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5389 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u108 Z1862 108),(R Z7228 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z428 65),(R Z4638 u45 45),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),Z5642,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2209,(R (R Z7632 u52 52) u116 116),Z2209,Z2209⟩,Z3388⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4858 u38 38) u102 102),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1390,(R Z5825 u45 45),Z1390,Z1390⟩,Z2629,Z3658⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4070 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z5210,Z882,Z882⟩,⟨(R u65 Z1695 65),Z6958,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2877⟩,⟨⟨(R u7 Z317 7),Z4462,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,(R (R (R Z5456 u38 38) u45 45) u102 102),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z7278,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u106 Z482 106),Z4726,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1232,(R (R Z5672 u45 45) u107 107),Z1232,Z1232⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7734 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3465⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4898,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u84 Z1434 84),Z5866,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R Z2664 u116 116),Z3787⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4206,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,(R Z5281 u107 107),Z907,Z907⟩,⟨(R Z1761 u102 102),(R (R Z7025 u52 52) u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2928⟩,⟨⟨Z334,(R (R (R Z4523 u38 38) u45 45) u102 102),Z334,Z334⟩,⟨(R Z1124 u94 94),(R Z5486 u45 45),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2023 71),(R Z7444 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3263 u125 125)⟩,⟨⟨Z531,(R Z4750 u14 14),Z531,Z531⟩,⟨Z1296,(R (R (R Z5723 u38 38) u102 102) u107 107),Z1296,Z1296⟩,⟨(R u57 Z2509 57),(R Z7767 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3531⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4955 u14 14) u38 38) u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1558,Z6772,Z1558,Z1558⟩,Z2761,Z3835⟩⟩,⟨⟨⟨Z141,(R (R Z4270 u38 38) u102 102),Z141,Z141⟩,⟨Z958,Z5321,Z958,Z958⟩,⟨(R Z1817 u107 107),(R Z7132 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3018⟩,⟨⟨(R u71 Z366 71),(R (R Z4552 u38 38) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),(R (R Z5602 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2097 57),(R (R Z7510 u52 52) u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3337⟩,⟨⟨Z574,Z4834,Z574,Z574⟩,⟨Z1358,(R (R Z5749 u38 38) u102 102),Z1358,Z1358⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7847,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3613⟩,⟨⟨(R u48 Z778 48),(R (R (R Z4991 u14 14) u38 38) u102 102),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u93 Z1590 93),(R Z6843 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2827,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4014 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R Z5044 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1653 u94 94),(R Z6907 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2862⟩,⟨⟨Z247,Z4359,Z247,Z247⟩,⟨(R Z1044 u29 29),(R Z5396 u45 45),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1908,(R Z7249 u28 28),Z1908,Z1908⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z440,(R Z4644 u45 45),Z440,Z440⟩,⟨(R u84 Z1215 84),Z5647,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2214 u44 44),(R (R Z7671 u52 52) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3417⟩,⟨⟨(R u93 Z631 93),(R Z4873 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1421,(R Z5833 u45 45),Z1421,Z1421⟩,(R Z2637 u52 52),Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4079 u14 14) u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z891 84),(R Z5239 u45 45),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1703 65),(R (R Z6980 u52 52) u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z321 71),(R (R Z4471 u38 38) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5461 u38 38) u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z7304,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3243⟩,⟨⟨(R u106 Z486 106),(R Z4734 u14 14),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u57 Z1245 57),Z5699,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2443,(R Z7743 u28 28),Z2443,Z2443⟩,Z3498⟩,⟨⟨Z705,(R Z4924 u14 14),Z705,Z705⟩,⟨(R u84 Z1438 84),Z5871,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R Z2740 u54 54) u61 61),Z3803⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4229,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z915,(R Z5287 u45 45),Z915,Z915⟩,⟨Z1779,(R Z7043 u28 28),Z1779,Z1779⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z4531 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),Z5501,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u48 Z2038 48),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z544 u107 107),Z4780,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5729 u38 38) u45 45) u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2535 121),(R (R Z7780 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3563⟩,⟨⟨(R u71 Z745 71),(R Z4963 u14 14),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1563,(R (R Z6791 u52 52) u116 116),Z1563,Z1563⟩,(R Z2769 u125 125),Z3858⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4282 u45 45),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z998 84),(R Z5344 u45 45),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1825,(R (R Z7156 u52 52) u116 116),Z1825,Z1825⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z370 71),(R Z4610 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),(R (R Z5606 u38 38) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7544 u52 52) u116 116),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3352⟩,⟨⟨(R u108 Z579 108),(R Z4841 u45 45),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1369,(R (R Z5790 u45 45) u107 107),Z1369,Z1369⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3617⟩,⟨⟨Z795,(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),Z795,Z795⟩,⟨(R u93 Z1595 93),Z6849,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2836,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4034,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R Z5050 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1658 u94 94),Z6920,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2866⟩,⟨⟨Z287,(R (R Z4426 u38 38) u102 102),Z287,Z287⟩,⟨(R u93 Z1054 93),(R Z5434 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1919 u102 102),(R (R (R Z7255 u28 28) u52 52) u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u108 Z3107 108)⟩,⟨⟨Z472,Z4682,Z472,Z472⟩,⟨(R u84 Z1221 84),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2288 108),Z7702,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3427⟩,⟨⟨(R u93 Z641 93),(R Z4882 u45 45),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1426,Z5855,Z1426,Z1426⟩,Z2656,Z3775⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4098 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,Z5256,Z897,Z897⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R (R Z6999 u28 28) u52 52) u116 116),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z2908⟩,⟨⟨(R u71 Z326 71),Z4494,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,(R Z5476 u107 107),Z1103,Z1103⟩,⟨(R u71 Z2010 71),(R (R Z7375 u52 52) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3247⟩,⟨⟨Z499,(R Z4739 u14 14),Z499,Z499⟩,⟨(R u121 Z1270 121),Z5704,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2451 u112 112),(R Z7749 u28 28),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3506⟩,⟨⟨(R u7 Z716 7),(R Z4933 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1485 93),(R Z6738 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2745 u61 61),Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4241,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),(R Z5291 u45 45),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1792,Z7079,Z1792,Z1792⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z342 7),(R (R Z4539 u38 38) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z5506,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2075,Z7465,Z2075,Z2075⟩,Z3317⟩,⟨⟨Z548,(R (R Z4788 u38 38) u102 102),Z548,Z548⟩,⟨Z1328,(R (R Z5739 u38 38) u102 102),Z1328,Z1328⟩,⟨(R u121 Z2544 121),(R (R Z7806 u52 52) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3570⟩,⟨⟨(R u71 Z751 71),(R (R Z4982 u14 14) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1577 u29 29),Z6815,(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R u126 Z2803 126),Z3862⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4303,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1004 84),(R (R Z5367 u38 38) u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z7192 u28 28),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u1 Z398 1),(R Z4625 u45 45),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R Z5626 u45 45),Z1182,Z1182⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z7576 u52 52) u116 116),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3372⟩,⟨⟨(R u108 Z587 108),Z4848,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1376,(R (R Z5794 u45 45) u107 107),Z1376,Z1376⟩,(R (R Z2607 u116 116) u122 122),Z3642⟩,⟨⟨Z805,(R (R (R Z5009 u14 14) u38 38) u102 102),Z805,Z805⟩,⟨Z1606,Z6863,Z1606,Z1606⟩,Z2843,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3986,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z810 u112 112),(R (R Z5025 u14 14) u107 107),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1638,(R (R Z6872 u52 52) u116 116),Z1638,Z1638⟩,Z2854⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4326 u38 38) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1017 84),(R (R Z5372 u38 38) u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z1855 108),(R Z7217 u28 28),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z422 65),(R Z4634 u45 45),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1202,Z5639,Z1202,Z1202⟩,⟨Z2202,(R (R Z7616 u52 52) u116 116),Z2202,Z2202⟩,Z3384⟩,⟨⟨(R u108 Z592 108),(R (R Z4855 u38 38) u102 102),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1387,(R Z5811 u107 107),Z1387,Z1387⟩,Z2613,Z3651⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4055 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z869,Z5196,Z869,Z869⟩,⟨(R u65 Z1689 65),Z6940,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2874⟩,⟨⟨(R Z297 u102 102),(R Z4440 u45 45),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 Z1067 93),(R (R Z5443 u38 38) u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1977,Z7273,Z1977,Z1977⟩,Z3211⟩,⟨⟨(R u106 Z479 106),Z4706,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u84 Z1226 84),(R (R Z5660 u38 38) u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7730 u52 52) u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3443⟩,⟨⟨Z683,Z4894,Z683,Z683⟩,⟨(R u84 Z1431 84),Z5861,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2661 u116 116),Z3783⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4114 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),(R (R Z5267 u38 38) u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u106 Z1753 106),Z7017,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R Z2925 u116 116)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1118,(R Z5483 u45 45),Z1118,Z1118⟩,⟨(R u71 Z2019 71),(R (R Z7421 u52 52) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3259 u125 125)⟩,⟨⟨Z515,(R Z4747 u14 14),Z515,Z515⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u48 (R u46 Z2469 46) 48),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩,Z3527⟩,⟨⟨(R u7 Z725 7),(R (R Z4944 u14 14) u45 45),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6757,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2755,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4266,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),(R (R Z5316 u38 38) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1814,(R (R Z7126 u52 52) u116 116),Z1814,Z1814⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z4547 u38 38) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z5596,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u112 112),(R (R Z7481 u52 52) u116 116),(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3326⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4812,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5745 u38 38) u102 102),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2556,(R (R Z7830 u52 52) u116 116),Z2556,Z2556⟩,Z3609⟩,⟨⟨Z775,(R Z4988 u14 14),Z775,Z775⟩,⟨Z1585,(R Z6839 u28 28),Z1585,Z1585⟩,(R Z2821 u102 102),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4006 u38 38) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),(R (R Z5035 u14 14) u45 45),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1649,Z6882,Z1649,Z1649⟩,Z2858⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4338 u45 45),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5391 u45 45),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1867 u116 116),Z7233,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z3069 u107 107)⟩,⟨⟨(R u65 Z430 65),(R Z4639 u45 45),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1210,Z5644,Z1210,Z1210⟩,⟨(R Z2210 u44 44),(R (R Z7641 u52 52) u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3390⟩,⟨⟨Z626,(R (R Z4868 u45 45) u107 107),Z626,Z626⟩,⟨Z1391,(R Z5826 u45 45),Z1391,Z1391⟩,Z2632,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4074 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,(R Z5214 u45 45),Z884,Z884⟩,⟨(R u65 Z1698 65),Z6965,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2878⟩,⟨⟨(R u71 Z318 71),Z4463,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,(R (R Z5458 u38 38) u102 102),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R (R Z7285 u52 52) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z483,Z4729,Z483,Z483⟩,⟨Z1235,(R Z5685 u45 45),Z1235,Z1235⟩,⟨Z2401,(R Z7738 u28 28),Z2401,Z2401⟩,Z3471⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4899,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u84 Z1435 84),Z5867,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2665,Z3789⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4211 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,(R Z5282 u107 107),Z908,Z908⟩,⟨Z1765,Z7026,Z1765,Z1765⟩,(R Z2929 u116 116)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4524 u38 38) u45 45) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1126 u94 94),Z5495,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2024,(R Z7446 u28 28),Z2024,Z2024⟩,(R u126 Z3291 126)⟩,⟨⟨Z540,(R (R Z4773 u38 38) u102 102),Z540,Z540⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R (R Z5726 u38 38) u45 45) u102 102),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u57 Z2512 57),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3545⟩,⟨⟨(R u71 Z739 71),(R Z4960 u14 14),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1559,(R Z6783 u28 28),Z1559,Z1559⟩,Z2764,Z3837⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4271 u38 38) u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z961,Z5326,Z961,Z961⟩,⟨Z1818,(R Z7134 u28 28),Z1818,Z1818⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z367 71),(R (R Z4590 u45 45) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),(R (R Z5603 u38 38) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),(R (R Z7520 u52 52) u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3339⟩,⟨⟨Z575,Z4835,Z575,Z575⟩,⟨(R Z1363 u28 28),(R (R Z5750 u38 38) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7848 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3614⟩,⟨⟨(R Z779 u14 14),(R (R Z4994 u14 14) u45 45),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u93 Z1591 93),(R Z6845 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2828,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4018 u45 45),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R Z5045 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1654 u94 94),Z6911,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2863⟩,⟨⟨(R Z268 u14 14),Z4362,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1046,Z5403,Z1046,Z1046⟩,⟨Z1909,(R Z7250 u28 28),Z1909,Z1909⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z443,(R Z4646 u45 45),Z443,Z443⟩,⟨Z1217,Z5648,Z1217,Z1217⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z7676 u52 52) u116 116),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3422⟩,⟨⟨Z632,(R Z4874 u107 107),Z632,Z632⟩,⟨(R u84 Z1422 84),(R Z5835 u45 45),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2651,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4080 u14 14) u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z892 84),Z5241,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1704 65),(R (R Z6990 u52 52) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z4478 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5462 u38 38) u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z7337,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3244⟩,⟨⟨Z487,(R Z4735 u14 14),Z487,Z487⟩,⟨(R u57 Z1251 57),Z5701,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z7745 u28 28),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3500⟩,⟨⟨(R u7 Z707 7),(R Z4925 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1440 84),Z5872,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R Z2741 u54 54) u61 61),Z3805⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4230,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,(R Z5288 u45 45),Z917,Z917⟩,⟨Z1782,Z7050,Z1782,Z1782⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z4532 u38 38) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z5502,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2047 48),(R Z7452 u28 28),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z545 u107 107),Z4781,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5730 u38 38) u45 45) u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2538 121),(R (R Z7789 u52 52) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3564⟩,⟨⟨(R u71 Z746 71),(R Z4964 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1571,(R (R Z6804 u52 52) u116 116),Z1571,Z1571⟩,(R Z2770 u125 125),Z3859⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4284 u45 45),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z999 84),(R (R Z5352 u38 38) u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1831,(R (R Z7165 u52 52) u116 116),Z1831,Z1831⟩,(R u57 Z3029 57)⟩,⟨⟨Z386,(R Z4614 u107 107),Z386,Z386⟩,⟨(R u71 Z1174 71),(R (R Z5607 u38 38) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z7549,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3353⟩,⟨⟨(R u108 Z582 108),Z4843,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1372,(R (R Z5791 u45 45) u107 107),Z1372,Z1372⟩,Z2592,Z3619⟩,⟨⟨Z796,(R (R (R Z5006 u14 14) u38 38) u102 102),Z796,Z796⟩,⟨Z1597,Z6853,Z1597,Z1597⟩,Z2837,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4038,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z5052 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z6924,Z1659,Z1659⟩,Z2868⟩,⟨⟨Z290,(R (R Z4427 u38 38) u102 102),Z290,Z290⟩,⟨Z1056,(R Z5435 u45 45),Z1056,Z1056⟩,⟨(R Z1920 u102 102),(R Z7256 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u106 Z473 106),Z4683,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1222,(R (R (R Z5655 u38 38) u45 45) u102 102),Z1222,Z1222⟩,⟨(R (R u108 (R Z2293 u107 107) 108) u112 112),(R (R Z7710 u52 52) u116 116),(R (R u108 (R Z2293 u107 107) 108) u112 112),(R (R u108 (R Z2293 u107 107) 108) u112 112)⟩,Z3428⟩,⟨⟨(R u93 Z644 93),Z4889,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1427,Z5856,Z1427,Z1427⟩,Z2657,Z3776⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4099 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z899,(R (R (R Z5259 u38 38) u102 102) u107 107),Z899,Z899⟩,⟨(R u106 Z1740 106),Z7003,(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2913⟩,⟨⟨(R u71 Z327 71),Z4502,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,(R Z5477 u107 107),Z1105,Z1105⟩,⟨(R u71 Z2012 71),(R (R Z7395 u52 52) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3254⟩,⟨⟨Z500,(R (R (R Z4740 u14 14) u38 38) u102 102),Z500,Z500⟩,⟨(R u121 Z1271 121),Z5706,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z7751 u28 28),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3519⟩,⟨⟨(R u7 Z719 7),(R Z4935 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1487 93),Z6741,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2746,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4246,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),Z5302,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1794,(R (R Z7080 u52 52) u116 116),Z1794,Z1794⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z343 7),(R (R Z4540 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),Z5507,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2077 u102 102) u112 112),(R (R Z7466 u52 52) u116 116),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,Z3318⟩,⟨⟨Z551,Z4793,Z551,Z551⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5740 u38 38) u102 102),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u121 Z2547 121),(R (R Z7810 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3572⟩,⟨⟨Z758,(R (R Z4983 u14 14) u45 45),Z758,Z758⟩,⟨(R u93 Z1580 93),(R (R Z6816 u52 52) u116 116),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u126 Z2807 126),Z3863⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4306,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1007 84),(R (R Z5368 u38 38) u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 Z1846 108),Z7194,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z402 1),(R Z4626 u45 45),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1186,(R Z5627 u45 45),Z1186,Z1186⟩,⟨(R u106 Z2171 106),(R Z7594 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3373⟩,⟨⟨(R u108 Z588 108),(R (R (R Z4850 u38 38) u102 102) u107 107),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1379,(R Z5802 u107 107),Z1379,Z1379⟩,(R (R Z2608 u116 116) u122 122),Z3644⟩,⟨⟨(R Z806 u112 112),(R (R (R Z5010 u14 14) u38 38) u102 102),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6864,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2849,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3990,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R Z5026 u14 14) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1640,Z6875,Z1640,Z1640⟩,Z2855⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4327 u38 38) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5382 u45 45) u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1857,Z7224,Z1857,Z1857⟩,(R u121 Z3055 121)⟩,⟨⟨(R u65 Z424 65),(R Z4635 u45 45),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),Z5640,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2204,(R (R Z7625 u52 52) u116 116),Z2204,Z2204⟩,Z3385⟩,⟨⟨Z593,(R (R Z4856 u38 38) u102 102),Z593,Z593⟩,⟨Z1388,(R Z5815 u107 107),Z1388,Z1388⟩,Z2625,Z3654⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4058 u14 14),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z873,(R (R Z5197 u38 38) u102 102),Z873,Z873⟩,⟨(R u65 Z1692 65),(R (R Z6944 u52 52) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2875⟩,⟨⟨(R Z298 u102 102),Z4450,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1072,Z5453,Z1072,Z1072⟩,⟨(R u7 Z1981 7),Z7275,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3231⟩,⟨⟨Z480,Z4709,Z480,Z480⟩,⟨(R u84 Z1227 84),(R (R Z5661 u38 38) u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7732 u52 52) u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3445⟩,⟨⟨Z689,Z4895,Z689,Z689⟩,⟨Z1432,Z5862,Z1432,Z1432⟩,(R Z2662 u116 116),Z3784⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4191,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z905 84),(R (R Z5277 u45 45) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1754,(R (R Z7020 u52 52) u116 116),Z1754,Z1754⟩,(R Z2926 u116 116)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4521 u38 38) u45 45) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1121,(R Z5484 u45 45),Z1121,Z1121⟩,⟨(R u71 Z2021 71),(R (R Z7432 u52 52) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3260 u125 125)⟩,⟨⟨Z522,(R Z4748 u14 14),Z522,Z522⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5721 u38 38) u102 102) u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),(R Z7762 u28 28),(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,Z3528⟩,⟨⟨Z728,(R Z4947 u14 14),Z728,Z728⟩,⟨(R (R u93 Z1499 93) u125 125),Z6761,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2757,Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4268,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),(R Z5318 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1815 u107 107),(R Z7128 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z364 71),(R (R Z4550 u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R Z7486 u52 52) u116 116),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,Z3333⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4827 u38 38) u102 102),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1341,(R (R Z5747 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2560,(R (R Z7832 u52 52) u116 116),Z2560,Z2560⟩,Z3610⟩,⟨⟨(R u48 Z776 48),(R Z4989 u14 14),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1586,(R Z6840 u28 28),Z1586,Z1586⟩,Z2825,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4007 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z5042 u14 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1651,(R (R Z6883 u52 52) u116 116),Z1651,Z1651⟩,Z2859⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4350,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5392 u45 45),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1871,(R (R Z7246 u52 52) u116 116),Z1871,Z1871⟩,Z3071⟩,⟨⟨(R u65 Z431 65),(R Z4640 u45 45),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1212,Z5645,Z1212,Z1212⟩,⟨(R Z2212 u44 44),(R (R (R Z7650 u28 28) u52 52) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3412⟩,⟨⟨(R u93 Z628 93),(R Z4870 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1392,(R Z5827 u45 45),Z1392,Z1392⟩,(R Z2634 u52 52),Z3665⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4077 u14 14) u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z885 u20 20),Z5221,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1700 65),(R (R Z6969 u52 52) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2888⟩,⟨⟨(R u71 Z319 71),Z4466,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,(R (R Z5459 u38 38) u102 102),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R (R Z7290 u52 52) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u106 Z484 106),Z4730,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u57 Z1239 57),(R Z5686 u45 45),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2407 48),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3488⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4901,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1436,Z5868,Z1436,Z1436⟩,Z2719,Z3792⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4219 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,(R Z5284 u107 107),Z909,Z909⟩,⟨Z1771,(R (R Z7029 u52 52) u116 116),Z1771,Z1771⟩,(R Z2930 u116 116)⟩,⟨⟨(R u7 Z336 7),(R (R Z4529 u38 38) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1127 u94 94),Z5497,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,(R Z7448 u28 28),Z2030,Z2030⟩,(R u126 Z3292 126)⟩,⟨⟨(R Z541 u107 107),(R Z4775 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5727 u38 38) u45 45) u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2518 57),Z7773,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3546⟩,⟨⟨(R u71 Z740 71),(R Z4961 u14 14),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1560,Z6786,Z1560,Z1560⟩,(R Z2766 u125 125),Z3840⟩⟩,⟨⟨⟨Z163,(R (R Z4272 u38 38) u102 102),Z163,Z163⟩,⟨Z969,Z5340,Z969,Z969⟩,⟨Z1819,(R (R (R Z7135 u28 28) u52 52) u116 116),Z1819,Z1819⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z368 71),(R Z4598 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R (R Z5604 u38 38) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7528 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3341⟩,⟨⟨(R u108 Z576 108),Z4837,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1364 u28 28),(R (R Z5751 u38 38) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z7852 u52 52) u116 116),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3615⟩,⟨⟨Z785,(R Z5000 u14 14),Z785,Z785⟩,⟨(R u93 Z1592 93),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2829,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4026,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z5047 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1655 u94 94),Z6912,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2864⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4366,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1049 u29 29),Z5431,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1911,(R Z7252 u28 28),Z1911,Z1911⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4679,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u84 Z1219 84),Z5650,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z7694 u28 28),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3424⟩,⟨⟨(R u93 Z635 93),(R Z4875 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1423,(R Z5836 u45 45),Z1423,Z1423⟩,Z2652,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4086 u14 14) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z894 84),Z5244,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1706,(R Z6995 u28 28),Z1706,Z1706⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z324 71),(R Z4482 u45 45),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5463 u38 38) u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z7356 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3245⟩,⟨⟨Z493,(R Z4736 u14 14),Z493,Z493⟩,⟨(R u121 Z1265 121),Z5702,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R (R Z7746 u28 28) u52 52) u116 116),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3501⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4926 u14 14) u38 38) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1443,Z6725,Z1443,Z1443⟩,(R (R Z2743 u54 54) u61 61),Z3806⟩⟩,⟨⟨⟨Z87,Z4231,Z87,Z87⟩,⟨Z932,(R Z5289 u45 45),Z932,Z932⟩,⟨Z1787,(R (R Z7051 u52 52) u116 116),Z1787,Z1787⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z340 7),(R (R Z4534 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),Z5503,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 Z2048 48),Z7458,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u126 Z3305 126)⟩,⟨⟨Z546,Z4783,Z546,Z546⟩,⟨Z1317,(R (R (R Z5731 u38 38) u45 45) u102 102),Z1317,Z1317⟩,⟨(R u121 Z2541 121),Z7795,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3566⟩,⟨⟨(R u71 Z748 71),(R Z4979 u14 14),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1572,(R Z6808 u28 28),Z1572,Z1572⟩,(R Z2771 u125 125),Z3860⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4290,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1001 84),(R (R (R Z5364 u38 38) u102 102) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1839 u44 44) u52 52),Z7171,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u1 Z389 1),(R Z4618 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),(R (R Z5617 u45 45) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R (R Z7550 u52 52) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3355⟩,⟨⟨Z583,Z4844,Z583,Z583⟩,⟨Z1373,(R (R Z5792 u45 45) u107 107),Z1373,Z1373⟩,Z2596,Z3620⟩,⟨⟨Z798,(R (R (R Z5007 u14 14) u38 38) u102 102),Z798,Z798⟩,⟨Z1598,(R (R Z6854 u52 52) u116 116),Z1598,Z1598⟩,Z2838,(R (R Z3931 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4042,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z5054 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),Z6925,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2869⟩,⟨⟨Z294,(R (R Z4428 u38 38) u102 102),Z294,Z294⟩,⟨(R u93 Z1058 93),Z5439,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1921 u102 102),Z7262,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u106 Z476 106),Z4686,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1223,(R (R Z5657 u38 38) u102 102),Z1223,Z1223⟩,⟨Z2334,Z7715,Z2334,Z2334⟩,Z3433⟩,⟨⟨Z647,Z4890,Z647,Z647⟩,⟨(R u84 Z1428 84),Z5858,(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2658,Z3778⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4102 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),(R (R (R Z5260 u38 38) u45 45) u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1741,Z7006,Z1741,Z1741⟩,Z2914⟩,⟨⟨(R u71 Z328 71),Z4506,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,(R Z5479 u107 107),Z1108,Z1108⟩,⟨(R u71 Z2013 71),(R (R Z7409 u52 52) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3256⟩,⟨⟨Z503,(R (R Z4742 u14 14) u107 107),Z503,Z503⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5707,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u48 (R u46 Z2456 46) 48),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u48 (R u46 Z2456 46) 48),(R u48 (R u46 Z2456 46) 48)⟩,Z3521⟩,⟨⟨(R u7 Z720 7),(R Z4937 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6745,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2748,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4250,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z944 84),Z5310,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1797,(R (R Z7093 u52 52) u116 116),Z1797,Z1797⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z4542 u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),Z5508,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2078 u102 102) u112 112),Z7471,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,Z3319⟩,⟨⟨Z557,(R (R Z4802 u38 38) u102 102),Z557,Z557⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5741 u38 38) u102 102),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u121 Z2548 121),(R (R Z7817 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3575⟩,⟨⟨Z764,(R Z4985 u14 14),Z764,Z764⟩,⟨(R u93 Z1581 93),Z6822,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u126 Z2809 126),Z3864⟩⟩,⟨⟨⟨Z189,Z4310,Z189,Z189⟩,⟨(R u84 Z1008 84),(R (R Z5369 u38 38) u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 Z1849 108),Z7199,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z415 65),(R Z4627 u45 45),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1196,(R Z5628 u45 45),Z1196,Z1196⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3375⟩,⟨⟨Z589,(R (R (R Z4851 u38 38) u45 45) u102 102),Z589,Z589⟩,⟨Z1381,(R Z5804 u107 107),Z1381,Z1381⟩,(R (R Z2610 u116 116) u122 122),Z3645⟩,⟨⟨(R Z807 u112 112),(R (R (R Z5011 u14 14) u38 38) u102 102),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6866,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2850,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3998,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R (R Z5030 u14 14) u45 45),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1641,(R (R Z6876 u52 52) u116 116),Z1641,Z1641⟩,Z2856⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4334 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5385 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u108 Z1859 108),(R (R Z7225 u52 52) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z427 65),(R Z4636 u45 45),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),Z5641,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2207,(R (R Z7630 u52 52) u116 116),Z2207,Z2207⟩,Z3386⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4857 u38 38) u102 102),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1389,(R Z5823 u45 45),Z1389,Z1389⟩,Z2626,Z3656⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4062 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z881,(R Z5200 u45 45),Z881,Z881⟩,⟨(R u65 Z1694 65),(R (R Z6957 u52 52) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2876⟩,⟨⟨(R u7 Z303 7),Z4461,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1076,(R (R (R Z5455 u38 38) u102 102) u107 107),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R (R Z7276 u52 52) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u106 Z481 106),Z4711,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1228,(R (R Z5662 u38 38) u102 102),Z1228,Z1228⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7733 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3447⟩,⟨⟨(R Z700 u110 110),Z4897,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1433,Z5864,Z1433,Z1433⟩,(R Z2663 u116 116),Z3786⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4195,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z906 84),(R Z5279 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u106 Z1758 106),Z7024,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R Z2927 u116 116)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4522 u38 38) u45 45) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1123 u94 94),(R Z5485 u45 45),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2022 71),(R (R Z7442 u52 52) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3261 u125 125)⟩,⟨⟨Z525,(R Z4749 u14 14),Z525,Z525⟩,⟨Z1288,(R (R (R Z5722 u38 38) u102 102) u107 107),Z1288,Z1288⟩,⟨Z2507,(R (R (R Z7766 u28 28) u52 52) u116 116),Z2507,Z2507⟩,Z3530⟩,⟨⟨(R u71 Z733 71),(R Z4953 u14 14),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,(R (R Z6762 u52 52) u116 116),Z1553,Z1553⟩,Z2758,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4269 u38 38) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),(R Z5319 u45 45),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1816 u107 107),(R Z7130 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z365 71),(R (R Z4551 u38 38) u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5600 u38 38) u45 45) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R (R Z7488 u52 52) u116 116),Z2083,Z2083⟩,Z3335⟩,⟨⟨Z573,Z4832,Z573,Z573⟩,⟨Z1355,(R (R Z5748 u38 38) u102 102),Z1355,Z1355⟩,⟨Z2570,(R (R Z7846 u52 52) u116 116),Z2570,Z2570⟩,Z3611⟩,⟨⟨(R u48 Z777 48),(R Z4990 u14 14),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1588,(R Z6841 u28 28),Z1588,Z1588⟩,Z2826,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4008 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z5043 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1652,(R (R Z6899 u52 52) u116 116),Z1652,Z1652⟩,Z2860⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4358,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R Z5394 u45 45),Z1023,Z1023⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z7248 u28 28),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z436,(R Z4642 u45 45),Z436,Z436⟩,⟨(R u84 Z1213 84),Z5646,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2213 u44 44),(R (R Z7665 u52 52) u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3413⟩,⟨⟨Z629,(R Z4872 u107 107),Z629,Z629⟩,⟨Z1393,(R Z5831 u45 45),Z1393,Z1393⟩,(R Z2635 u52 52),Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4078 u14 14) u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R (R Z5236 u38 38) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),Z6976,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z320 71),(R (R Z4470 u38 38) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R (R Z5460 u38 38) u102 102),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z7291,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3242⟩,⟨⟨(R u106 Z485 106),Z4731,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u57 Z1244 57),Z5698,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2441,(R Z7741 u28 28),Z2441,Z2441⟩,Z3495⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4903,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u84 Z1437 84),Z5869,(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2735,Z3801⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4223 u45 45),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z910,(R Z5286 u45 45),Z910,Z910⟩,⟨Z1773,(R (R Z7036 u52 52) u116 116),Z1773,Z1773⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z4530 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1128 u94 94),Z5500,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u48 Z2035 48),(R Z7450 u28 28),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z543 u107 107),Z4778,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5728 u38 38) u45 45) u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2524 57),Z7779,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3547⟩,⟨⟨(R u71 Z742 71),(R Z4962 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1562,Z6790,Z1562,Z1562⟩,(R Z2767 u125 125),Z3854⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4278 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z997 84),(R (R Z5341 u38 38) u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1822,Z7155,Z1822,Z1822⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z369 71),(R Z4602 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),(R (R Z5605 u38 38) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3351⟩,⟨⟨Z577,(R (R Z4838 u38 38) u102 102),Z577,Z577⟩,⟨(R Z1365 u28 28),(R (R Z5752 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R Z2585 u54 54) u58 58),Z3616⟩,⟨⟨Z787,(R (R (R (R Z5003 u14 14) u38 38) u102 102) u107 107),Z787,Z787⟩,⟨(R u93 Z1594 93),(R Z6847 u28 28),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2830,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4030,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z5049 u14 14),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1656 u94 94),(R (R Z6915 u52 52) u116 116),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2865⟩,⟨⟨(R Z270 u38 38),Z4422,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1051 93),(R (R Z5432 u38 38) u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1914,(R Z7254 u28 28),Z1914,Z1914⟩,(R u108 Z3103 108)⟩,⟨⟨(R u106 Z470 106),Z4681,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u84 Z1220 84),Z5652,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3425⟩,⟨⟨(R u93 Z637 93),(R Z4877 u45 45),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u84 Z1425 84),(R Z5837 u45 45),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2655,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4092 u14 14) u45 45),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z895,(R (R Z5247 u38 38) u102 102),Z895,Z895⟩,⟨Z1712,(R Z6998 u28 28),Z1712,Z1712⟩,Z2907⟩,⟨⟨(R u71 Z325 71),Z4490,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5473 u45 45) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3246⟩,⟨⟨Z497,(R Z4738 u14 14),Z497,Z497⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5703,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z7747 u28 28),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3505⟩,⟨⟨(R u7 Z714 7),(R (R Z4929 u14 14) u45 45),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1484 93),(R (R Z6729 u52 52) u116 116),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2744 u54 54) u61 61),Z3823⟩⟩,⟨⟨⟨Z88,Z4239,Z88,Z88⟩,⟨Z935,(R Z5290 u45 45),Z935,Z935⟩,⟨Z1788,(R Z7072 u28 28),Z1788,Z1788⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z4535 u38 38) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z5504,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2062,Z7461,Z2062,Z2062⟩,(R Z3315 u112 112)⟩,⟨⟨Z547,Z4784,Z547,Z547⟩,⟨Z1322,(R (R Z5738 u38 38) u102 102),Z1322,Z1322⟩,⟨(R u121 Z2542 121),(R (R Z7801 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3568⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4980 u14 14) u38 38) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1574 u29 29),Z6811,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u126 Z2800 126),Z3861⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4296,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1002 84),(R (R (R Z5365 u38 38) u45 45) u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z7172 u52 52) u116 116),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u1 Z392 1),(R Z4619 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1177,(R Z5624 u107 107),Z1177,Z1177⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z7559 u52 52) u116 116),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3357⟩,⟨⟨(R u108 Z585 108),Z4846,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1374,(R (R Z5793 u45 45) u107 107),Z1374,Z1374⟩,Z2605,Z3635⟩,⟨⟨Z801,(R (R (R Z5008 u14 14) u38 38) u102 102),Z801,Z801⟩,⟨Z1604,(R (R Z6861 u52 52) u116 116),Z1604,Z1604⟩,Z2842,(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4046,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,(R Z5055 u14 14),Z859,Z859⟩,⟨(R u1 Z1666 1),Z6926,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2872⟩,⟨⟨(R Z295 u102 102),(R Z4434 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1060 93),Z5441,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1922 u102 102),(R (R Z7263 u52 52) u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u126 Z3201 126)⟩,⟨⟨Z477,Z4691,Z477,Z477⟩,⟨Z1224,(R (R Z5658 u38 38) u102 102),Z1224,Z1224⟩,⟨Z2336,(R (R Z7716 u52 52) u116 116),Z2336,Z2336⟩,Z3434⟩,⟨⟨Z679,Z4891,Z679,Z679⟩,⟨(R u84 Z1429 84),Z5859,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2659,Z3780⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4107 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),(R (R Z5264 u38 38) u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u106 Z1746 106),(R (R Z7014 u52 52) u116 116),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2920⟩,⟨⟨(R u71 Z329 71),Z4510,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1109,(R Z5480 u107 107),Z1109,Z1109⟩,⟨(R u71 Z2016 71),(R Z7413 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3257⟩,⟨⟨Z512,(R Z4745 u14 14),Z512,Z512⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5717 u38 38) u45 45) u102 102) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 (R u46 Z2458 46) 48),(R Z7753 u28 28),(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,Z3522⟩,⟨⟨(R u7 Z722 7),(R Z4939 u14 14),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z6746 u52 52) u116 116),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2749,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4254,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),Z5314,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1803,Z7104,Z1803,Z1803⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z4543 u38 38) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R (R Z5587 u38 38) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2079 u102 102),(R (R Z7472 u52 52) u116 116),(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3321⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4807,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1338 u122 122),(R (R Z5742 u38 38) u102 102),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2550 121),(R (R Z7821 u52 52) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3577⟩,⟨⟨(R u48 Z765 48),(R Z4986 u14 14),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u93 Z1582 93),(R (R Z6827 u52 52) u116 116),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u126 Z2813 126),Z3866⟩⟩,⟨⟨⟨Z194,Z4318,Z194,Z194⟩,⟨(R u84 Z1010 84),(R (R Z5370 u38 38) u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1851,(R (R Z7200 u52 52) u116 116),Z1851,Z1851⟩,(R u121 Z3045 121)⟩,⟨⟨(R u65 Z418 65),(R Z4628 u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,(R Z5629 u45 45),Z1197,Z1197⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7602,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3378⟩,⟨⟨(R u108 Z590 108),(R (R Z4853 u38 38) u102 102),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1384,(R Z5806 u107 107),Z1384,Z1384⟩,(R Z2611 u122 122),Z3647⟩,⟨⟨(R Z808 u112 112),(R (R Z5023 u14 14) u107 107),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6867 u52 52) u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2852,(R Z3974 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27779 ok27779)
