import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s34899 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539301) (lf 155653) (lf 155653)) (node (lf 106113677910169) (lf 8043591149838238384156) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691421857) (lf 8412616123096857378880) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608413863) (lf 93467615510536) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7379382255801213173892) (lf 819749693805658119) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10847144912193109417990) (lf 8855247897879028072492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1477220814650114056) (lf 125358956118106) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175177961) (lf 11140382740) (lf 16175177961) (lf 16175177961))) (node (node (lf 1450129) (lf 13422878792) (lf 1450129) (lf 1450129)) (node (lf 8707655931444491223180) (lf 1008905279020417076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16175079625) (lf 137999446966292) (lf 16175079625) (lf 16175079625)) (node (lf 3195139) (lf 7453376403172240179226) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 8412526029114077249560) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12282388627) (lf 8486466144289054965814) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 1130511269750145062) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 108864402407486) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 900805692213379100) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 8486511185782886891584) (lf 5033746499) (lf 5033746499)) (node (lf 15638257865) (lf 6272568601973985820684) (lf 15638257865) (lf 15638257865))) (node (node (lf 95118293082253) (lf 864790088797028363) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879620745) (lf 94565114003500) (lf 11879620745) (lf 11879620745)) (node (lf 1908937) (lf 136354475212896) (lf 1908937) (lf 1908937)) (node (lf 2023603) (lf 909835981346619412) (lf 2023603) (lf 2023603))) (node (node (lf 29139004497941) (lf 1117012563684425818) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 8855337974269622157364) (lf 11879702695) (lf 11879702695)) (node (lf 1728709) (lf 1130500273559961622) (lf 1728709) (lf 1728709)) (node (lf 3211529) (lf 7453376406470775062560) (lf 3211529) (lf 3211529))) (node (node (lf 1946378253) (lf 7379562404179991855128) (lf 1946378253) (lf 1946378253)) (node (lf 11437512780695877238806) (lf 8855464076158700388406) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1004422578034032798) (lf 1130507971886301232) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522869) (lf 130856782774366) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 117656804573195) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 8412679153700431380508) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 963880278534307912) (lf 1614019) (lf 1614019)) (node (lf 1974509) (lf 91268860657676) (lf 1974509) (lf 1974509))) (node (node (lf 81605370723245044590002182) (lf 1008906381418037302) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90067113590792198824411146) (lf 8265123224305089069100) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13624713357) (lf 137997836255240) (lf 13624713357) (lf 13624713357)) (node (lf 16712130775) (lf 7453277321781414592534) (lf 16712130775) (lf 16712130775))) (node (node (lf 100615582834835) (lf 126450951569415) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446929) (lf 126455917625396) (lf 62126769446929) (lf 62126769446929)) (node (lf 16577650839) (lf 1130511268944838682) (lf 16577650839) (lf 16577650839)) (node (lf 3178773) (lf 7305703377987562766374) (lf 3178773) (lf 3178773))) (node (node (lf 4228128799) (lf 8412724187497681911832) (lf 4228128799) (lf 4228128799)) (node (lf 1414162721943142426) (lf 1026930672914726970) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181492323) (lf 138004280098878) (lf 7181492323) (lf 7181492323)) (lf 3473729))) (node (node (node (lf 1122439) (lf 85765799510027) (lf 1122439) (lf 1122439)) (node (lf 12148121765) (lf 8855464061865049227292) (lf 12148121765) (lf 12148121765)) (node (lf 56630687899719) (lf 8855446079352376918102) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192058063) (lf 10066509844) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187857) (lf 136348770959418) (lf 1187857) (lf 1187857)) (node (lf 1351104630041640972) (lf 11543593004) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13893198023) (lf 1130485979237498892) (lf 13893198023) (lf 13893198023)) (node (lf 2105595) (lf 7010483408616565243930) (lf 2105595) (lf 2105595))) (node (node (lf 1261025489527685140) (lf 9150287705672744402968) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 132503030833297) (lf 7896071254737473241142) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117015867253129368) (lf 138004279853088) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3391773) (lf 122057199960106) (lf 3391773) (lf 3391773))) (node (node (lf 14966579351) (lf 6641602571436743295004) (lf 14966579351) (lf 14966579351)) (node (lf 11732417495893935505438) (lf 15033172026) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 125909316706469) (lf 6493884492663606050824) (lf 125909316706469) (lf 125909316706469)) (lf 3244363)))) (node (node (node (node (lf 548871) (lf 3391851) (lf 548871) (lf 548871)) (node (lf 123705863938201) (lf 8855247889082935050268) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557105825) (lf 109964048269376) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266394310) (lf 108860778528776) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 614411) (lf 864785690750451723) (lf 614411) (lf 614411)) (node (lf 12282355879) (lf 7379517379178834346028) (lf 12282355879) (lf 12282355879)) (node (lf 13490512069) (lf 1080983764853407834) (lf 13490512069) (lf 13490512069)) (node (lf 16175145137) (lf 11811553300) (lf 16175145137) (lf 16175145137))) (node (node (lf 3422724115) (lf 1026938369496236043) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 12080070708) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 138000520839188) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 6494019613846566944800) (lf 3260675) (lf 3260675))) (node (node (lf 120407194820755) (lf 7084369463003828371480) (lf 120407194820755) (lf 120407194820755)) (node (lf 169328347856916) (lf 8412697182392592056374) (lf 169328347856916) (lf 169328347856916)) (node (lf 12913153249393756454942) (lf 138004279902246) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440941) (lf 130854635290686) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 2886000675) (lf 85769020981276) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1026926275271098432) (lf 15235326147) (lf 15235326147)) (node (lf 16712016101) (lf 6272586616372495335436) (lf 16712016101) (lf 16712016101))) (node (node (lf 10537246853) (lf 981883684142137396) (lf 10537246853) (lf 10537246853)) (node (lf 96768164659336) (lf 8265006130714777223212) (lf 96768164659336) (lf 96768164659336)) (node (lf 1663051) (lf 1080989262411546724) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 87970996813846) (lf 1859795) (lf 1859795))) (node (node (lf 10182836929063844724740) (lf 1035951068658057312) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819226795) (lf 8855401024664405458996) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248672326) (lf 1130512368188047382) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326217) (lf 93469494558756) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397517) (lf 8855301930079440338968) (lf 88521223397517) (lf 88521223397517)) (node (lf 135802505322663) (lf 126456051843126) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843423) (lf 138004279984176) (lf 1843423) (lf 1843423)) (lf 3359035))) (node (node (node (lf 9463472261) (lf 1008889888743620632) (lf 9463472261) (lf 9463472261)) (node (lf 29140078338053) (lf 117658213859356) (lf 29140078338053) (lf 29140078338053)) (node (lf 15369576645) (lf 1026930673317609544) (lf 15369576645) (lf 15369576645)) (node (lf 1941677) (lf 7305703363693911605260) (lf 1941677) (lf 1941677))) (node (node (lf 1433745) (lf 12214919222) (lf 1433745) (lf 1433745)) (node (lf 783720904639398026) (lf 119858310889516) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129755929673868) (lf 1130493675550572552) (lf 129755929673868) (lf 129755929673868)) (node (lf 16577650871) (lf 111060741341206) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145171) (lf 136348770959466) (lf 118209782145171) (lf 118209782145171)) (node (lf 91882494649641645491191824) (lf 864791188308705334) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1761481) (lf 138004279803930) (lf 1761481) (lf 1761481)) (node (lf 3211543) (lf 108862791794726) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 9150593950447406153752) (lf 6375596059) (lf 6375596059)) (node (lf 12685058221) (lf 981902372551442490) (lf 12685058221) (lf 12685058221)) (node (lf 15369789635) (lf 1130514570432561222) (lf 15369789635) (lf 15369789635)) (lf 3195205))) (node (node (node (lf 1122313) (lf 1008892087766876188) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 126454307012636) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768159698950) (lf 8855464093750886432854) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080995317645164718) (lf 10334978068) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 2214731785) (lf 963875879145439243) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 7084369478396991160372) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 1130494775330652172) (lf 16040714439) (lf 16040714439)) (node (lf 2105533) (lf 91269800181786) (lf 2105533) (lf 2105533))) (node (node (lf 10805780631) (lf 774702702684110872) (lf 10805780631) (lf 10805780631)) (node (lf 8855301943827497320592) (lf 864791191127326774) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107586587) (lf 1130500274499485732) (lf 6107586587) (lf 6107586587)) (node (lf 3277089) (lf 1044943976610185258) (lf 3277089) (lf 3277089))) (node (node (lf 35736342749209) (lf 7895981168451274506268) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691372703) (lf 15301640250) (lf 106115691372703) (lf 106115691372703)) (node (lf 1044961022799544484) (lf 909801896485748744) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3178845)))) (node (node (node (node (lf 548899) (lf 3162479) (lf 548899) (lf 548899)) (node (lf 123708011454617) (lf 7896026204447548293148) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027620231151776) (lf 8855401031261475225664) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9076870068535266164902) (lf 130851011411976) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1663115) (lf 1026915279751708683) (lf 1663115) (lf 1663115)) (node (lf 127005875364007) (lf 8486322023603420708908) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512009) (lf 8486529217773582450784) (lf 13490512009) (lf 13490512009)) (node (lf 974899) (lf 13556596756) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 14362435670) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 8265006135112823734324) (lf 7449485359) (lf 7449485359)) (node (lf 1794259) (lf 138002265882644) (lf 1794259) (lf 1794259)) (node (lf 3326211) (lf 107762877497376) (lf 3326211) (lf 3326211))) (node (node (lf 981870491076804746) (lf 819738702179123224) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12617949362) (lf 119858981978166) (lf 12617949362) (lf 12617949362)) (node (lf 123710025195679) (lf 1130507971483648042) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211569) (lf 130855037943876) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 8043645193033766928412) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 1035933474525855808) (lf 15235375299) (lf 15235375299)) (node (lf 16712016073) (lf 7453178237092054122508) (lf 16712016073) (lf 16712016073))) (node (node (lf 139275) (lf 12080021511) (lf 139275) (lf 139275)) (node (lf 127555161342088) (lf 7896107278036934131756) (lf 127555161342088) (lf 127555161342088)) (node (lf 12175328513094792527882) (lf 131956697071716) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023543) (lf 6493992586751244533782) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 15033171979) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 119858847760436) (lf 16040583343) (lf 16040583343)) (node (lf 14967038163) (lf 1130534358420930582) (lf 14967038163) (lf 14967038163)) (node (lf 3260685) (lf 122056797306916) (lf 3260685) (lf 3260685))) (node (node (lf 87971467575436) (lf 8855337958876459368472) (lf 87971467575436) (lf 87971467575436)) (node (lf 1107989974220161190) (lf 136351656640566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2105569) (lf 16845979722) (lf 2105569) (lf 2105569)) (lf 3162431))) (node (node (node (lf 13221601413) (lf 1116976279800709144) (lf 13221601413) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 119857237147676) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613957) (lf 1035937872572366920) (lf 1613957) (lf 1613957)) (node (lf 62129856929839) (lf 15570403340) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1695883) (lf 119855827861562) (lf 1695883) (lf 1695883)) (node (lf 95668988559498) (lf 9150593961442522431532) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731147) (lf 16845438984) (lf 7449731147) (lf 7449731147)) (node (lf 25233924214) (lf 1044939577221431318) (lf 25233924214) (lf 25233924214))) (node (node (lf 7896026202252887867526) (lf 16644137080) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132503030849709) (lf 1008906378532044854) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430052505) (lf 1130496975696117792) (lf 14430052505) (lf 14430052505)) (node (lf 3326231) (lf 130853024677926) (lf 3326231) (lf 3326231))) (node (node (lf 10805829787) (lf 8855464059666025971736) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 1008926169741606970) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 1130525565817438282) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3227975))) (node (node (node (lf 79791760533807327459983364) (lf 1035913685531148316) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229436549) (lf 6715425585324827770924) (lf 125906229436549) (lf 125906229436549)) (node (lf 7896134315035445444742) (lf 14362165334) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974385) (lf 999883785980035092) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 105560230330379) (lf 10805715085) (lf 10805715085)) (node (lf 103915728511141) (lf 8412535051706494795828) (lf 103915728511141) (lf 103915728511141)) (node (lf 1974479) (lf 1130507969470382092) (lf 1974479) (lf 1974479)) (node (lf 17249018081) (lf 7305676349792728727578) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269787) (lf 8486276976612030644248) (lf 1269787) (lf 1269787)) (node (lf 3557187619) (lf 8412616117599299239990) (lf 3557187619) (lf 3557187619)) (node (lf 1126021967331868874) (lf 1130512369127571492) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162407) (lf 108863462883376) (lf 3162407) (lf 3162407))) (node (node (lf 35736342700049) (lf 774704904928591900) (lf 35736342700049) (lf 35736342700049)) (node (lf 105565935485086) (lf 131948912394298) (lf 105565935485086) (lf 105565935485086)) (node (lf 61029808136231) (lf 87970057289736) (lf 61029808136231) (lf 61029808136231)) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773784) (lf 8486322014807327686684) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1597507) (lf 981890278997311552) (lf 1597507) (lf 1597507)) (node (lf 15638257893) (lf 891789696731086860) (lf 15638257893) (lf 15638257893))) (node (node (lf 9887580933094851559428) (lf 11543863340) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15637733541) (lf 864785690750566444) (lf 15637733541) (lf 15637733541)) (node (lf 13490495625) (lf 126458870415456) (lf 13490495625) (lf 13490495625)) (node (lf 1666396739890462770) (lf 909831583300042772) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 945853788618670227) (lf 1035947770391609434) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4228243495) (lf 9150449850652492824628) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 1130491477466808342) (lf 14430134467) (lf 14430134467)) (node (lf 3514795) (lf 15570567200) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 1008889885857628184) (lf 18143888236557) (lf 18143888236557)) (node (lf 1499191) (lf 8855446061760190873654) (lf 1499191) (lf 1499191)) (node (lf 8265145767599913156766) (lf 1130525563669954602) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391797) (lf 130855172161606) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 864776897476165660) (lf 15235080355) (lf 15235080355)) (node (lf 55530236715013) (lf 12885770304) (lf 55530236715013) (lf 55530236715013)) (node (lf 1630363545429098538) (lf 7305631306099873546252) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385035) (lf 864791188308672523) (lf 385035) (lf 385035)) (node (lf 58826892337187) (lf 8265105209906579554348) (lf 58826892337187) (lf 58826892337187)) (node (lf 14698504387) (lf 16107044970) (lf 14698504387) (lf 14698504387)) (node (lf 7986798679) (lf 93468555034646) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517438318590189256710) (lf 1080989262411497483) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446959) (lf 8486529193584326639668) (lf 62126769446959) (lf 62126769446959)) (node (lf 16577716439) (lf 1130496975293464602) (lf 16577716439) (lf 16577716439)) (node (lf 3244303) (lf 93469628776486) (lf 3244303) (lf 3244303))) (node (node (lf 103364831715468) (lf 963853890255241240) (lf 103364831715468) (lf 103364831715468)) (node (lf 9076653868811560468630) (lf 105560230330426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 1130511271360757822) (lf 1859683) (lf 1859683)) (lf 3350935))) (node (node (node (lf 73735) (lf 774704907143184412) (lf 73735) (lf 73735)) (node (lf 15369281699) (lf 9150593952646429409308) (lf 15369281699) (lf 15369281699)) (node (lf 47833655337027) (lf 136352864600136) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076833839) (lf 1044939576550342668) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433759) (lf 125351036928011) (lf 1433759) (lf 1433759)) (node (lf 24741897609229) (lf 8855464070661142249516) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 1130525561388253192) (lf 1695947) (lf 1695947)) (node (lf 16712130793) (lf 1044943975268007958) (lf 16712130793) (lf 16712130793))) (node (node (lf 18143619768341) (lf 8264843990133075312664) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879686289) (lf 1080963973643714614) (lf 11879686289) (lf 11879686289)) (node (lf 1843353) (lf 1130511269347491872) (lf 1843353) (lf 1843353)) (node (lf 3195163) (lf 96768432144426) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 126454038577176) (lf 10671579287) (lf 10671579287)) (node (lf 35738356211759) (lf 1080983764853276730) (lf 35738356211759) (lf 35738356211759)) (node (lf 195719848542244) (lf 1130534363252768862) (lf 195719848542244) (lf 195719848542244)) (lf 3457353))) (node (node (node (lf 9731907717) (lf 1116978478555529244) (lf 9731907717) (lf 9731907717)) (node (lf 56628540137507) (lf 7896017206044386557996) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486466157489704943750) (lf 1008926170412744794) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194345) (lf 891800691847462932) (lf 16175194345) (lf 16175194345))) (node (node (lf 11879456905) (lf 12885426183) (lf 11879456905) (lf 11879456905)) (node (lf 103915460010125) (lf 864790088797077556) (lf 103915460010125) (lf 103915460010125)) (node (lf 1974473) (lf 138004279689228) (lf 1974473) (lf 1974473)) (node (lf 17248821441) (lf 111061009776666) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738707987) (lf 810731499703140376) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282405043) (lf 109963377180726) (lf 12282405043) (lf 12282405043)) (node (lf 794715) (lf 1130496976098770982) (lf 794715) (lf 794715)) (node (lf 3309863) (lf 7453340386469849055280) (lf 3309863) (lf 3309863))) (node (node (lf 87046201075363972919787536) (lf 810733698726395932) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 175926223028272) (lf 16643981370) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643239) (lf 90169080578056) (lf 128108608643239) (lf 128108608643239)) (lf 3391845))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 286725) (lf 286725)) (node (lf 123708011454623) (lf 8264952078723155656732) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 8486403099391829803072) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526567) (lf 96766150443016) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 106507) (lf 819749693805658123) (lf 106507) (lf 106507)) (node (lf 88859811120685952352403462) (lf 98967589650476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 180324806475784) (lf 1035947768177016922) (lf 180324806475784) (lf 180324806475784)) (node (lf 132507057856689) (lf 909818389160312852) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1204243) (lf 13422911560) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486540) (lf 1026919677798334516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174882961) (lf 137999715434516) (lf 16174882961) (lf 16174882961)) (node (lf 3219847) (lf 90170691190816) (lf 3219847) (lf 3219847))) (node (node (lf 87421711769747) (lf 8486313005409049673752) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482805) (lf 963870382929657910) (lf 1482805) (lf 1482805)) (node (lf 53332690034775) (lf 1130512369261789222) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 111063425695806) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 981870486714007580) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1008911876761583680) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803301) (lf 6493929530858903093260) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10537279629) (lf 900818890849321012) (lf 10537279629) (lf 10537279629)) (node (lf 15637815461) (lf 1080958476085575724) (lf 15637815461) (lf 15637815461)) (node (lf 1646729) (lf 1035953265735155812) (lf 1646729) (lf 1646729)) (node (lf 2056419) (lf 127556636950548) (lf 2056419) (lf 2056419))) (node (node (lf 29138736029701) (lf 14630469639) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819243183) (lf 109963242962996) (lf 12819243183) (lf 12819243183)) (node (lf 1720516) (lf 16845553686) (lf 1720516) (lf 1720516)) (node (lf 3227913) (lf 8191264183819008819232) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 8412580072309605793816) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015642841255) (lf 125356540198966) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843297) (lf 1130512369932877872) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 15973810286) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 963853892201398296) (lf 2483200005) (lf 2483200005)) (node (lf 29140078338083) (lf 8486466129995403804700) (lf 29140078338083) (lf 29140078338083)) (node (lf 15369543875) (lf 117661166649416) (lf 15369543875) (lf 15369543875)) (node (lf 16175177901) (lf 7453232280287582666764) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187979) (lf 1026920777309929483) (lf 1187979) (lf 1187979)) (node (lf 90068884478223274941366282) (lf 8486484153190006341676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1941701) (lf 1130485978969063432) (lf 1941701) (lf 1941701)) (node (lf 16712130743) (lf 104463671476246) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615985504407) (lf 15436144742) (lf 100615985504407) (lf 100615985504407)) (node (lf 11215908654132681342992) (lf 12080463924) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122609976533143) (lf 1130512368456482842) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195157) (lf 7453277330577507614758) (lf 3195157) (lf 3195157))) (node (node (lf 6375612447) (lf 8486511163792654336024) (lf 6375612447) (lf 6375612447)) (node (lf 12953559221) (lf 109958276907066) (lf 12953559221) (lf 12953559221)) (node (lf 6913024067) (lf 1130534361105285182) (lf 6913024067) (lf 6913024067)) (lf 3522881))) (node (node (node (lf 1237127) (lf 85771235573788) (lf 1237127) (lf 1237127)) (node (lf 11611185285) (lf 125354795368476) (lf 11611185285) (lf 11611185285)) (node (lf 56630151012419) (lf 123159664394326) (lf 56630151012419) (lf 56630151012419)) (node (lf 132507192058031) (lf 909809593067159572) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1140957193) (lf 475147) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510409228) (lf 131952938975276) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972619) (lf 1130488178260787212) (lf 14966972619) (lf 14966972619)) (node (lf 2056429) (lf 7305631313796454940698) (lf 2056429) (lf 2056429))) (node (node (lf 1261025489527685128) (lf 85772107743256) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953460881) (lf 8265006136212335362102) (lf 12953460881) (lf 12953460881)) (node (lf 1794139) (lf 1130534359092019232) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 15570649130) (lf 3178785) (lf 3178785))) (node (node (lf 14966841503) (lf 6715389547731715719196) (lf 14966841503) (lf 14966841503)) (node (lf 11732417495893667069982) (lf 1035953265466703930) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 128108474179749) (lf 76974940848136) (lf 128108474179749) (lf 128108474179749)) (lf 3260747)))) (node (node (node (node (lf 286731) (lf 3441003) (lf 286731) (lf 286731)) (node (lf 106113677893777) (lf 98966515908636) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197630113) (lf 8412679173491640680512) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266394278) (lf 111059801817096) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1155211) (lf 963864887586111532) (lf 1155211) (lf 1155211)) (node (lf 15503581351) (lf 7896026213243641315372) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147973) (lf 14630600794) (lf 128106595147973) (lf 128106595147973)) (node (lf 17248952497) (lf 12751192084) (lf 17248952497) (lf 17248952497))) (node (node (lf 1812127763) (lf 1026938372113596502) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 7379562419573154644020) (lf 3288719403) (lf 3288719403)) (node (lf 5839151171) (lf 2056212) (lf 5839151171) (lf 5839151171)) (node (lf 3285391) (lf 7453277327278972731424) (lf 3285391) (lf 3285391))) (node (node (lf 711654513434574986) (lf 8264961083723387158552) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 169328347742228) (lf 8486484158687564480566) (lf 169328347742228) (lf 169328347742228)) (node (lf 12913148743045081579550) (lf 1130534359494672422) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457325) (lf 111063828348996) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 3422871587) (lf 1080949679992553500) (lf 3422871587) (lf 3422871587)) (node (lf 13624729795) (lf 8855464081656258527296) (lf 13624729795) (lf 13624729795)) (node (lf 15638241481) (lf 84671790792716) (lf 15638241481) (lf 15638241481))) (node (node (lf 11610988677) (lf 1008905281906409524) (lf 11610988677) (lf 11610988677)) (node (lf 127555161342116) (lf 864785693569187884) (lf 127555161342116) (lf 127555161342116)) (node (lf 58829979639883) (lf 1117018059967381604) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859763) (lf 7453205264187376533526) (lf 1859763) (lf 1859763))) (node (node (lf 10182836931262867980292) (lf 1117015860944044039) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16040452267) (lf 117659824472116) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248672278) (lf 1130514567211335702) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178765) (lf 96768029491236) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638235) (lf 105563317338136) (lf 103914654638235) (lf 103914654638235)) (node (lf 135802505322647) (lf 1080963973644107830) (lf 135802505322647) (lf 135802505322647)) (node (lf 17248821471) (lf 1130534360165761072) (lf 17248821471) (lf 17248821471)) (lf 3391803))) (node (node (node (lf 11074084997) (lf 1026904286984699928) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 8412697168098940895260) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369576645) (lf 8855464086054305038408) (lf 15369576645) (lf 15369576645)) (node (lf 1957999) (lf 108861046964236) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 12214255627) (lf 1695889) (lf 1695889)) (node (lf 783720904639398026) (lf 8412724198492798189612) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 1130494775062216712) (lf 1695823) (lf 1695823)) (node (lf 1117028512710705334) (lf 122055857782806) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118209782210711) (lf 868363) (lf 118209782210711) (lf 118209782210711)) (node (lf 11216124835161333678096) (lf 900819985864540214) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 2040023) (lf 1130534358689366042) (lf 2040023) (lf 2040023)) (node (lf 3227927) (lf 111061815083046) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 123155503644696) (lf 4228112407) (lf 4228112407)) (node (lf 12685058205) (lf 1008923970718318650) (lf 12685058205) (lf 12685058205)) (node (lf 15369789603) (lf 1130525565549002822) (lf 15369789603) (lf 15369789603)) (lf 3227973))) (node (node (node (lf 13745036271621) (lf 1026906486007955484) (lf 13745036271621) (lf 13745036271621)) (node (lf 15369281669) (lf 1080949679992946716) (lf 15369281669) (lf 15369281669)) (node (lf 127007083520195) (lf 125358687682646) (lf 127007083520195) (lf 127007083520195)) (node (lf 131957436039342) (lf 855768595756695572) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 3288473609) (lf 1026926274868150283) (lf 3288473609) (lf 3288473609)) (node (lf 103915460059301) (lf 7896026217641687826484) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040845519) (lf 1130496974353940492) (lf 16040845519) (lf 16040845519)) (node (lf 1941693) (lf 7305658335394219212826) (lf 1941693) (lf 1941693))) (node (node (lf 10268893321) (lf 7379472332187444281368) (lf 10268893321) (lf 10268893321)) (node (lf 1466419) (lf 8855301946572114755638) (lf 1466419) (lf 1466419)) (node (lf 6107521051) (lf 16845668388) (lf 6107521051) (lf 6107521051)) (node (lf 3195173) (lf 8781541985277836836906) (lf 3195173) (lf 3195173))) (node (node (lf 35736342732825) (lf 8043555121041219354652) (lf 35736342732825) (lf 35736342732825)) (node (lf 864796144030826654) (lf 126450951569466) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1062975421309026468) (lf 82472499068936) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244399) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 8043600157037493141532) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933595480224) (lf 117660629778496) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870067985174806694) (lf 765688905285664780) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 94565113888779) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 819749697295401004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 1026943867457142880) (lf 15638012103) (lf 15638012103)) (node (lf 811091) (lf 14898937876) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 1008926172627337306) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 8412580087702768582708) (lf 3154468903) (lf 3154468903)) (node (lf 1728707) (lf 138003608223764) (lf 1728707) (lf 1728707)) (node (lf 3350935) (lf 108862389141536) (lf 3350935) (lf 3350935))) (node (node (lf 981871590588432522) (lf 8855256894083166552088) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12148162724) (lf 8412724203990356328502) (lf 12148162724) (lf 12148162724)) (node (lf 122610245099727) (lf 1130511270018580522) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244337) (lf 111063962566726) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3506553) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 8265006121918684200988) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 126456722931776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9150666052579048063176) (lf 6272613637970259607564) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 253969) (lf 12080021515) (lf 253969) (lf 253969)) (node (lf 127555161325704) (lf 8412616112101741101100) (lf 127555161325704) (lf 127555161325704)) (node (lf 12175328519692063694858) (lf 136354743648356) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8121147495) (lf 91269531746326) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832447000599) (lf 15033524320) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 8412724202890844700724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134471) (lf 1130491477735243802) (lf 14430134471) (lf 14430134471)) (node (lf 3293453) (lf 15570599972) (lf 3293453) (lf 3293453))) (node (node (lf 103364831715482) (lf 109961363914776) (lf 103364831715482) (lf 103364831715482)) (node (lf 1107989974220161174) (lf 900825483422728250) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843361) (lf 16846143582) (lf 1843361) (lf 1843361)) (lf 3211583))) (node (node (node (lf 13221798021) (lf 10201653272) (lf 13221798021) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 8412724189696705167388) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369543813) (lf 126457259802696) (lf 15369543813) (lf 15369543813)) (node (lf 62129856897103) (lf 7305766414088694906892) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1302663) (lf 119852807700491) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1130507969201946632) (lf 6375989319) (lf 6375989319)) (node (lf 25233924214) (lf 7305793441184017317910) (lf 25233924214) (lf 25233924214))) (node (node (lf 7896026205551489900678) (lf 6346382606463792283672) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953460911) (lf 1026920777309962294) (lf 12953460911) (lf 12953460911)) (node (lf 16711868569) (lf 1130500274231050272) (lf 16711868569) (lf 16711868569)) (node (lf 3408153) (lf 7453376409769309945894) (lf 3408153) (lf 3408153))) (node (node (lf 10805829783) (lf 125354526933016) (lf 10805829783) (lf 10805829783)) (node (lf 35738356244535) (lf 1026940568519524410) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 138004280197194) (lf 1876069) (lf 1876069)) (lf 3260743))) (node (node (node (lf 9740205138888510980100) (lf 85769020735495) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 810742494819418156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 131955757547606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 24696987758) (lf 765699900402040852) (lf 24696987758) (lf 24696987758))) (node (node (lf 11879456909) (lf 105562445267008) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 8486322028001467220020) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174932169) (lf 1130512367516958732) (lf 16174932169) (lf 16174932169)) (node (lf 17249018049) (lf 7453250302382673575962) (lf 17249018049) (lf 17249018049))) (node (node (lf 32437673631771) (lf 774702705905336344) (lf 32437673631771) (lf 32437673631771)) (node (lf 3557187603) (lf 8486403093894271664182) (lf 3557187603) (lf 3557187603)) (node (lf 1126021967331868826) (lf 1130514568150859812) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211559) (lf 111062486171696) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293657) (lf 8855211860285916020764) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015575691422) (lf 136347495776314) (lf 105015575691422) (lf 105015575691422)) (node (lf 13208400242012121219142) (lf 7453205256490795139080) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 819740901202378780) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4765294659) (lf 8855419045659984740416) (lf 4765294659) (lf 4765294659)) (node (lf 136905372803303) (lf 909804095509004300) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887652990688889487364) (lf 819754091852234759) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879637129) (lf 963864884029112364) (lf 11879637129) (lf 11879637129)) (node (lf 15638012101) (lf 1117015860944126048) (lf 15638012101) (lf 15638012101)) (node (lf 2056439) (lf 999903577189629972) (lf 2056439) (lf 2056439))) (node (node (lf 15944596496403) (lf 119853881704455) (lf 15944596496403) (lf 15944596496403)) (node (lf 7449468967) (lf 105565196386356) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 1130493676490096662) (lf 14430134419) (lf 14430134419)) (node (lf 3547567) (lf 130852622024736) (lf 3547567) (lf 3547567))) (node (node (lf 2214830107) (lf 1026904284635545624) (lf 2214830107) (lf 2214830107)) (node (lf 34638307581975) (lf 123157516910646) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926708973726) (lf 138004279935018) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3424565) (lf 122059347443786) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 8855301932278463594524) (lf 12013887651) (lf 12013887651)) (node (lf 1459205866317692932) (lf 131954281152576) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1630363545428901930) (lf 7453205258689818394636) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385031) (lf 963870384875814966) (lf 385031) (lf 385031)) (node (lf 58827831877675) (lf 8412679162496524402732) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982089117834) (lf 16643981418) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986798647) (lf 8191120063133374562326) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546404981246148614) (lf 1117018061242564708) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737416605713) (lf 8855464075059188760628) (lf 35737416605713) (lf 35737416605713)) (node (lf 14967038103) (lf 1130500273828397082) (lf 14967038103) (lf 14967038103)) (node (lf 3260687) (lf 7305676356389798494246) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 117657945423896) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 1116998268757737530) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 1130512370872401982) (lf 6913040483) (lf 6913040483)) (lf 3375425))) (node (node (node (lf 188423) (lf 819740897712504839) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 123155772080156) (lf 99517413499043) (lf 99517413499043)) (node (lf 56629748359235) (lf 981902373625217110) (lf 56629748359235) (lf 56629748359235)) (node (lf 110620845065368920025317422) (lf 7453367388276404027404) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695903) (lf 125353654517818) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 125355869110316) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695943) (lf 138004279656456) (lf 1695943) (lf 1695943)) (node (lf 17249018089) (lf 8191264178321450680342) (lf 17249018089) (lf 17249018089))) (node (node (lf 13745439023113) (lf 8412417942723020161048) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686381) (lf 1116992771199549494) (lf 16174686381) (lf 16174686381)) (node (lf 2040009) (lf 1130512368859136032) (lf 2040009) (lf 2040009)) (node (lf 3244315) (lf 7453277332776530870314) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 10201415704) (lf 12819095707) (lf 12819095707)) (node (lf 35738356211743) (lf 14630469690) (lf 35738356211743) (lf 35738356211743)) (node (lf 1603336999258325028) (lf 138004683096174) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490121))) (node (node (node (lf 10268778629) (lf 1116978478823964700) (lf 10268778629) (lf 10268778629)) (node (lf 10846928735012479320070) (lf 8264952087519248678956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 9150593986731289870426) (lf 1646665) (lf 1646665)) (node (lf 132507192074417) (lf 999887084514967572) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1187977) (lf 12885426187) (lf 1187977) (lf 1187977)) (node (lf 130303739076749) (lf 900818886352912436) (lf 130303739076749) (lf 130303739076749)) (node (lf 1974497) (lf 1130534357749841932) (lf 1974497) (lf 1974497)) (node (lf 1157561459784024256) (lf 122056126218266) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 85231410240267290920763402) (lf 7084360455804573614104) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12148170915) (lf 8043744286519220420662) (lf 12148170915) (lf 12148170915)) (node (lf 745501) (lf 1130500274633703462) (lf 745501) (lf 745501)) (node (lf 3162411) (lf 7305793455477668479024) (lf 3162411) (lf 3162411))) (node (node (lf 88521357631641) (lf 7084360458003596869660) (lf 88521357631641) (lf 88521357631641)) (node (lf 175926223028256) (lf 7896107289032050409536) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777095) (lf 91268592222216) (lf 131407277777095) (lf 131407277777095)) (lf 3424613))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (node (lf 88521223381137) (lf 8412526031313100505116) (lf 88521223381137) (lf 88521223381137)) (node (lf 141300197744817) (lf 900825485704495168) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805726941351) (lf 104462731952136) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 221195) (lf 819749699509993516) (lf 221195) (lf 221195)) (node (lf 12282290339) (lf 819749694074175532) (lf 12282290339) (lf 12282290339)) (node (lf 180324806459400) (lf 8855473103149164445786) (lf 180324806459400) (lf 180324806459400)) (node (lf 16175177905) (lf 792726996127137812) (lf 16175177905) (lf 16175177905))) (node (node (lf 1543675923) (lf 981902375839809622) (lf 1543675923) (lf 1543675923)) (node (lf 8707709974640019669132) (lf 1035926877187293236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080987069697294480) (lf 137999849668628) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3227907) (lf 91270202834976) (lf 3227907) (lf 3227907))) (node (node (lf 120407194837147) (lf 8855247886883911794712) (lf 120407194837147) (lf 120407194837147)) (node (lf 29140480991253) (lf 8855401025763917086774) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332690034767) (lf 1130514568285077542) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375405) (lf 122058542137406) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 1008892084880883740) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 123158187999296) (lf 13624713411) (lf 13624713411)) (node (lf 132506789388489) (lf 82472767504396) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11611021453) (lf 963869282075574279) (lf 11611021453) (lf 11611021453)) (node (lf 15637717129) (lf 11543199788) (lf 15637717129) (lf 15637717129)) (node (lf 15638012041) (lf 8855473108646722584676) (lf 15638012041) (lf 15638012041)) (node (lf 2056403) (lf 84672461881366) (lf 2056403) (lf 2056403))) (node (node (lf 83417800140907063963435012) (lf 14630838362) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 8412679166894570913844) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 1130507970141470742) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 91270471270436) (lf 3260681) (lf 3260681))) (node (node (lf 2214830101) (lf 8486367048604578218008) (lf 2214830101) (lf 2214830101)) (node (lf 105015642841239) (lf 1035927976967716918) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338081) (lf 1130514568956166192) (lf 6510338081) (lf 6510338081)) (node (lf 3408183) (lf 1044946177512521798) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 963853892469833752) (lf 4630683653) (lf 4630683653)) (node (lf 55528357404707) (lf 963856089278496796) (lf 55528357404707) (lf 55528357404707)) (node (lf 15369543875) (lf 119860189937736) (lf 15369543875) (lf 15369543875)) (node (lf 1941733) (lf 93467883945996) (lf 1941733) (lf 1941733))) (node (node (lf 1187975) (lf 100064887128118) (lf 1187975) (lf 1187975)) (node (lf 90068884532267570048622602) (lf 981879283881033772) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1613965) (lf 1130488177992351752) (lf 1613965) (lf 1613965)) (node (lf 16577781975) (lf 107762206408726) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782161559) (lf 15435874315) (lf 118209782161559) (lf 118209782161559)) (node (lf 11216124835161333678124) (lf 131953475846196) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9076798001593970114710) (lf 1130514567479771162) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227925) (lf 104464745218086) (lf 3227925) (lf 3227925))) (node (node (lf 2080595991) (lf 1008889886529028120) (lf 2080595991) (lf 2080595991)) (node (lf 12953559213) (lf 1080973869248479290) (lf 12953559213) (lf 12953559213)) (node (lf 7181459523) (lf 1130525565414785092) (lf 7181459523) (lf 7181459523)) (lf 3547567))) (node (node (node (lf 1368199) (lf 963856091493089308) (lf 1368199) (lf 1368199)) (node (lf 15369347237) (lf 1035913683316555804) (lf 15369347237) (lf 15369347237)) (node (lf 98530627489893313900199942) (lf 8486529212276024311894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957436235982) (lf 999881586956746772) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 2214731789) (lf 1138746) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 136350985551916) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 1130491476795719692) (lf 16040714443) (lf 16040714443)) (node (lf 2056381) (lf 7453205266386399789082) (lf 2056381) (lf 2056381))) (node (node (lf 1261025489527668744) (lf 6641602569237720039448) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 16174817457) (lf 8412580088802280210486) (lf 16174817457) (lf 16174817457)) (node (lf 6376087627) (lf 1130494776941264932) (lf 6376087627) (lf 6376087627)) (node (lf 3211553) (lf 7305766430581369323562) (lf 3211553) (lf 3211553))) (node (node (lf 8191210140627843104918) (lf 7084324429206577840156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11732412989545260630046) (lf 125351439925306) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1062977070778040516) (lf 7453115184498247565320) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3293515)))) (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 123705863938193) (lf 7084369465202851627036) (lf 123705863938193) (lf 123705863938193)) (node (lf 869299194305052832) (lf 8486466149786613104704) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 8781695141208057757862) (lf 122054918258696) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1269899) (lf 981879286095626284) (lf 1269899) (lf 1269899)) (node (lf 15503646887) (lf 8264961094718503436332) (lf 15503646887) (lf 15503646887)) (node (lf 1646791) (lf 131956025983066) (lf 1646791) (lf 1646791)) (node (lf 9445818464107210014896) (lf 13153894420) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3422740499) (lf 1035945568885194763) (lf 3422740499) (lf 3422740499)) (node (lf 3288719399) (lf 7896071253637961613364) (lf 3288719399) (lf 3288719399)) (node (lf 5839151123) (lf 138001460477972) (lf 5839151123) (lf 5839151123)) (node (lf 3293443) (lf 8781442900588476366880) (lf 3293443) (lf 3293443))) (node (node (lf 8043492070650799079562) (lf 8412535036313332006936) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103915996995749) (lf 981884781439172662) (lf 103915996995749) (lf 103915996995749)) (node (lf 123710025195735) (lf 1130500274902138922) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522861) (lf 122058944790596) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 10469457948) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 9150611986836148224064) (lf 14161600707) (lf 14161600707)) (node (lf 16712081641) (lf 7010456379322219577356) (lf 16712081641) (lf 16712081641))) (node (node (lf 11611119757) (lf 1026919677798285323) (lf 11611119757) (lf 11611119757)) (node (lf 1044931881714614408) (lf 8855301941074556616748) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 58829979607107) (lf 15301689444) (lf 58829979607107) (lf 58829979607107)) (node (lf 1728691) (lf 1044923084546768918) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1117015862219309152) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 8265123228703135580212) (lf 12819226791) (lf 12819226791)) (node (lf 12618104419007622332438) (lf 1130525562327777302) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195149) (lf 7305703376888051138596) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186381) (lf 8486403077401597247512) (lf 103914386186381) (lf 103914386186381)) (node (lf 135801968320663) (lf 12214681654) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321377) (lf 16845881406) (lf 15101321377) (lf 15101321377)) (lf 3440955))) (node (node (node (lf 13221568645) (lf 83571944275992) (lf 13221568645) (lf 13221568645)) (node (lf 55528357404677) (lf 981870487788011548) (lf 55528357404677) (lf 55528357404677)) (node (lf 13490495621) (lf 9150611991234194735176) (lf 13490495621) (lf 13490495621)) (node (lf 62129856929895) (lf 111060070252556) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302667) (lf 12214951990) (lf 1302667) (lf 1302667)) (node (lf 95669055742090) (lf 8486511174787770613804) (lf 95669055742090) (lf 95669055742090)) (node (lf 5302214727) (lf 1130496974085505032) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 15570485270) (lf 2039929) (lf 2039929))) (node (node (lf 6715326495144419672198) (lf 1117024658312331376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702701) (lf 963870381587251254) (lf 11879702701) (lf 11879702701)) (node (lf 1761433) (lf 1130493677161185312) (lf 1761433) (lf 1761433)) (node (lf 3277079) (lf 122056931524646) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 8486529178191163850776) (lf 6375596055) (lf 6375596055)) (node (lf 12684992669) (lf 1026938369496236090) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 138004280164422) (lf 15504007363) (lf 15504007363)) (lf 3162439))) (node (node (node (lf 40133852274697) (lf 1026906483658555403) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517413499013) (lf 10469851164) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044291) (lf 1035945569153761366) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080995317645164718) (lf 891797393312530452) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288604689) (lf 1035933474257108999) (lf 3288604689) (lf 3288604689)) (node (lf 95119232770189) (lf 8043600170231632674868) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695945) (lf 1130500272888872972) (lf 1695945) (lf 1695945)) (node (lf 140754267504828) (lf 7453232287984164061210) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10805780617) (lf 8264916047727113371672) (lf 10805780617) (lf 10805780617)) (node (lf 3691421747) (lf 105565330604086) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 1130507971080994852) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227941) (lf 1071984266072408106) (lf 3227941) (lf 3227941))) (node (node (lf 53328528777241) (lf 8264916049926136627228) (lf 53328528777241) (lf 53328528777241)) (node (lf 105565935550638) (lf 1080990361923141690) (lf 105565935550638) (lf 105565935550638)) (node (lf 1062977070777794724) (lf 84671522357256) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3277151)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 7084274890716363292816) (lf 8264961085922410414108) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1153027620231053472) (lf 8265123235300205346880) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 136904835916005) (lf 9395404812) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 24740152582149) (lf 1116987274916986924) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879637157) (lf 8855256905078282829868) (lf 11879637157) (lf 11879637157)) (node (lf 128106595147913) (lf 9150612004428334268512) (lf 128106595147913) (lf 128106595147913)) (node (lf 811059) (lf 1900564) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 1026940568519524363) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 8486367063997741006900) (lf 4228243499) (lf 4228243499)) (node (lf 1728659) (lf 138004682096660) (lf 1728659) (lf 1728659)) (node (lf 3449251) (lf 111061412429856) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 100065759117336) (lf 1286173) (lf 1286173)) (node (lf 103366241173668) (lf 8486511180285328752694) (lf 103366241173668) (lf 103366241173668)) (node (lf 122610245099679) (lf 1130512369530224682) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309873) (lf 122059079008326) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 8412580074508629049372) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1080969471202246720) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 87970325725196) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385041) (lf 100059450884103) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 900814490588217388) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 15435907174) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147479) (lf 7305658333195195957270) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832447049751) (lf 1035953267949748324) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 8486511179185817124916) (lf 1450033) (lf 1450033)) (node (lf 14430134423) (lf 1130493676758532122) (lf 14430134423) (lf 14430134423)) (node (lf 3162383) (lf 7453367401470543560740) (lf 3162383) (lf 3162383))) (node (node (lf 846764701413228684) (lf 8412679151501408124952) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1107986125593821334) (lf 981890277923356730) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17248821409) (lf 2056424) (lf 17248821409) (lf 17248821409)) (lf 3244351))) (node (node (node (lf 882795696314450053) (lf 10201686040) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11611185315) (lf 8486511165991677591580) (lf 11611185315) (lf 11611185315)) (node (lf 15369543813) (lf 13422641224) (lf 15369543813) (lf 15369543813)) (node (lf 62129856897071) (lf 7453340366678639755276) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1433735) (lf 119856096297018) (lf 1433735) (lf 1433735)) (node (lf 26941055131685) (lf 8486529189186280128556) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1130512367248523272) (lf 7449731143) (lf 7449731143)) (node (lf 3080313) (lf 7453376400973216923670) (lf 3080313) (lf 3080313))) (node (node (lf 7896026205551422750854) (lf 6641530511643681980440) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16174686383) (lf 1035927976698921014) (lf 16174686383) (lf 16174686383)) (node (lf 1843401) (lf 16845635616) (lf 1843401) (lf 1843401)) (node (lf 3490073) (lf 1044943976341749798) (lf 3490073) (lf 3490073))) (node (node (lf 12819112095) (lf 1035911484293300248) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244527) (lf 1035947767908483130) (lf 35738356244527) (lf 35738356244527)) (node (lf 55531981545509) (lf 1130534361910591562) (lf 55531981545509) (lf 55531981545509)) (lf 3293511))) (node (node (node (lf 9740205143286557491204) (lf 85769020735499) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1368103) (lf 7084360466799689891884) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 136353804124246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 202317723713584) (lf 10737680404) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1187981) (lf 1080969471201902599) (lf 1187981) (lf 1187981)) (node (lf 103915728511117) (lf 8855256909476329340980) (lf 103915728511117) (lf 103915728511117)) (node (lf 16175079631) (lf 1130514566540247052) (lf 16175079631) (lf 16175079631)) (node (lf 17248952545) (lf 7453277323980437848090) (lf 17248952545) (lf 17248952545))) (node (node (lf 50031738724379) (lf 94568200896536) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959873587) (lf 900819988146356278) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967331803290) (lf 1130525563267301412) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227943) (lf 122057602613296) (lf 3227943) (lf 3227943))) (node (node (lf 87045020344130017658339344) (lf 94568469331996) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1581121) (lf 868410) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 6272631650169745866760) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624741008) (lf 8855256896282189807644) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5033730115) (lf 119859653066816) (lf 5033730115) (lf 5033730115)) (node (lf 16175145191) (lf 999876089398591500) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887652997286160605194) (lf 819754091852234763) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 15637815463) (lf 981879282807029804) (lf 15637815463) (lf 15637815463)) (node (lf 13490495625) (lf 15033253984) (lf 13490495625) (lf 13490495625)) (node (lf 2023651) (lf 127556100014100) (lf 2023651) (lf 2023651))) (node (node (lf 29138736029715) (lf 119853881704459) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 8412616116499787612212) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 1130494776001740822) (lf 14698569923) (lf 14698569923)) (node (lf 3383707) (lf 8191210140623480274976) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 1035911484024504344) (lf 15944730714125) (lf 15944730714125)) (node (lf 11437512784544503578662) (lf 8486529194683838267446) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926708908190) (lf 1130534359763107882) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473717) (lf 15570911306) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 105563585773596) (lf 15235113123) (lf 15235113123)) (node (lf 1459221259681832964) (lf 136352327729216) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1630361895557480490) (lf 90169349013516) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385055) (lf 981884783653765174) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 963864885371519020) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663173) (lf 136355548954736) (lf 1663173) (lf 1663173)) (node (lf 7986667575) (lf 96767089967126) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279848181766) (lf 15301640203) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 62126769446957) (lf 125356405981236) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577650887) (lf 16845586458) (lf 16577650887) (lf 16577650887)) (node (lf 3293455) (lf 7453250308979743342630) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 8265123213309972791320) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814629418) (lf 12885426234) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181475939) (lf 1130514569895690302) (lf 7181475939) (lf 7181475939)) (lf 3408193))) (node (node (node (lf 319495) (lf 819740897712504843) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 8486529180390187106332) (lf 125905692565667) (lf 125905692565667)) (node (lf 47834058006599) (lf 119861129461846) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503521126143398363182) (lf 7453376395475658784780) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695919) (lf 7114014731) (lf 1695919) (lf 1695919)) (node (lf 1351106279510458404) (lf 1035922479409578028) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1827023) (lf 1130534357481406472) (lf 1827023) (lf 1827023)) (node (lf 140754200477928) (lf 6272613645666841002010) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 18143619768329) (lf 8486204919017992585240) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751766673) (lf 12214288438) (lf 106114751766673) (lf 106114751766673)) (node (lf 1646745) (lf 1130514567882424352) (lf 1646745) (lf 1646745)) (node (lf 3277083) (lf 107763548586026) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 131951596797976) (lf 14966579355) (lf 14966579355)) (node (lf 34638576148511) (lf 1026943867054456890) (lf 34638576148511) (lf 34638576148511)) (node (lf 1603336999258325028) (lf 6051162634893771505672) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162443))) (node (node (node (lf 13490004101) (lf 10470121500) (lf 13490004101) (lf 13490004101)) (node (lf 10847144907794593103878) (lf 8412526040109193527340) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 123159932829786) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248952559) (lf 765702099425329172) (lf 17248952559) (lf 17248952559))) (node (node (lf 11879587985) (lf 12886040640) (lf 11879587985) (lf 11879587985)) (node (lf 6936768500368374268044) (lf 963869282075623476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1843345) (lf 137998775795732) (lf 1843345) (lf 1843345)) (node (lf 3162371) (lf 15570518042) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 7896017195049270280216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12148170899) (lf 8265105215404137693238) (lf 12148170899) (lf 12148170899)) (node (lf 794653) (lf 16845684774) (lf 794653) (lf 794653)) (node (lf 3195179) (lf 7453376415266868084784) (lf 3195179) (lf 3195179))) (node (node (lf 106113677910173) (lf 7379508363183486566428) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926222913568) (lf 8043681241621995257920) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777063) (lf 7453232278088559411208) (lf 131407277777063) (lf 131407277777063)) (lf 3457381))))) (node (node (node (node (node (lf 286727) (lf 3359083) (lf 286727) (lf 286727)) (node (lf 106113677893785) (lf 8486313007608072929308) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744801) (lf 8855337980866691924032) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143297191) (lf 107761266884616) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 352267) (lf 94567328596012) (lf 352267) (lf 352267)) (node (lf 15503515811) (lf 7084369473998944649260) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 126458467762266) (lf 13490512069) (lf 13490512069)) (node (lf 17248952553) (lf 11408850964) (lf 17248952553) (lf 17248952553))) (node (node (lf 1812111379) (lf 1008923973604081750) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488437388) (lf 1080962874132086836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 138000118136852) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 7453232291282698944544) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 98966247473176) (lf 120407060603027) (lf 120407060603027)) (node (lf 169328347856932) (lf 117659958689846) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909938767) (lf 1130525563401519142) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391789) (lf 15570812990) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 3422855203) (lf 1026906483658801180) (lf 3422855203) (lf 3422855203)) (node (lf 14161584323) (lf 8486529200181396406336) (lf 14161584323) (lf 14161584323)) (node (lf 16175145189) (lf 7305586270103599759372) (lf 16175145189) (lf 16175145189))) (node (node (lf 95118293049477) (lf 981883680853491723) (lf 95118293049477) (lf 95118293049477)) (node (lf 15637815433) (lf 7379562415175108132908) (lf 15637815433) (lf 15637815433)) (node (lf 15638012041) (lf 126459138850916) (lf 15638012041) (lf 15638012041)) (node (lf 2056371) (lf 7305604289999667413014) (lf 2056371) (lf 2056371))) (node (node (lf 10182728842672787832836) (lf 14630871130) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11745452199) (lf 8486466143189543338036) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 1130511268676403222) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 7305658340891777351716) (lf 3293449) (lf 3293449))) (node (node (lf 10477894764999764770828) (lf 864774698452910104) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015642742935) (lf 8855473083357955145782) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556818464) (lf 1130525564072607792) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522871) (lf 1071984267951456326) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 981868290979348504) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275619) (lf 8855401011470265925660) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646789) (lf 123158724870216) (lf 1646789) (lf 1646789)) (node (lf 15906676909) (lf 96766418878476) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 1080963973643681803) (lf 1302673) (lf 1302673)) (node (lf 90068884532267569981440010) (lf 8855419034664868462636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1941645) (lf 1130491476527284232) (lf 1941645) (lf 1941645)) (node (lf 16577781943) (lf 108861718052886) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985488019) (lf 131948912394247) (lf 100615985488019) (lf 100615985488019)) (node (lf 11216124826914795126800) (lf 136351522422836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1843415) (lf 1130525562596212762) (lf 1843415) (lf 1843415)) (node (lf 3162391) (lf 107763280150566) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 8855446045267516456984) (lf 4228112411) (lf 4228112411)) (node (lf 12953559197) (lf 13422362682) (lf 12953559197) (lf 12953559197)) (node (lf 15504023779) (lf 1130534361507938372) (lf 15504023779) (lf 15504023779)) (lf 3178821))) (node (node (node (lf 1630343) (lf 981870490002604060) (lf 1630343) (lf 1630343)) (node (lf 12148056197) (lf 8855473069064303984668) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 1026938369899003990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957436235950) (lf 765696601867108372) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3288473613) (lf 900825487919087680) (lf 3288473613) (lf 3288473613)) (node (lf 103915728511147) (lf 819754092120686644) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972615) (lf 1130493675819008012) (lf 14966972615) (lf 14966972615)) (node (lf 2105581) (lf 7305649328194964455450) (lf 2105581) (lf 2105581))) (node (node (lf 88520954929289) (lf 6715389545532692463640) (lf 88520954929289) (lf 88520954929289)) (node (lf 16174686353) (lf 8486367065097252634678) (lf 16174686353) (lf 16174686353)) (node (lf 6376087579) (lf 1130496975964553252) (lf 6376087579) (lf 6376087579)) (node (lf 3244321) (lf 8781505956480817807402) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 7379472334386467536924) (lf 1318945) (lf 1318945)) (node (lf 106115691372719) (lf 1080989262411497530) (lf 106115691372719) (lf 106115691372719)) (node (lf 1062977070778040484) (lf 9126969352) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3359063)))) (node (node (node (node (lf 548883) (lf 3539307) (lf 548883) (lf 548883)) (node (lf 123708011454621) (lf 7379517370382741323804) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027620231151792) (lf 963875880487796800) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9076843046387410583718) (lf 15570370568) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1400971) (lf 1008900883859898412) (lf 1400971) (lf 1400971)) (node (lf 127005875298467) (lf 8412535047308448284716) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012103) (lf 136354072559706) (lf 15638012103) (lf 15638012103)) (node (lf 974947) (lf 13288128532) (lf 974947) (lf 974947))) (node (node (lf 5570224147) (lf 14362402902) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 8043645206227906461748) (lf 4228259887) (lf 4228259887)) (node (lf 1761491) (lf 138001997414420) (lf 1761491) (lf 1761491)) (node (lf 3318163) (lf 104464342564896) (lf 3318163) (lf 3318163))) (node (node (lf 981871590655615114) (lf 8486322012608304431128) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 103366241173668) (lf 8855419040162426601526) (lf 103366241173668) (lf 103366241173668)) (node (lf 123710025195727) (lf 16845717546) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178801) (lf 15570862148) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 7379562406379015110684) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 125357211287616) (lf 15235342531) (lf 15235342531)) (node (lf 16175145161) (lf 7305604284502109274124) (lf 16175145161) (lf 16175145161))) (node (node (lf 6346382602072256233604) (lf 1116991672963498036) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 127554490237064) (lf 105564659515436) (lf 127554490237064) (lf 127554490237064)) (node (lf 12175256455500754599946) (lf 9150666049822886068324) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1126035161941164210) (lf 6272631657866327261206) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 47830433718291) (lf 15033491552) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 8412697181293080428596) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248573974) (lf 138004279771158) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3244301) (lf 111061680865316) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638221) (lf 900803495471939608) (lf 103914654638221) (lf 103914654638221)) (node (lf 855784546461073558) (lf 131953610063926) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101321377) (lf 16845946950) (lf 15101321377) (lf 15101321377)) (lf 3473723))) (node (node (node (lf 11074117765) (lf 1116976279532273688) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275589) (lf 9150566931048665137180) (lf 55528894275589) (lf 55528894275589)) (node (lf 1876165) (lf 125357748158536) (lf 1876165) (lf 1876165)) (node (lf 62129856929871) (lf 122055186694156) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433739) (lf 105557411708939) (lf 1433739) (lf 1433739)) (node (lf 94569476931722) (lf 1008900881645305900) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989323) (lf 1130500272620437512) (lf 6375989323) (lf 6375989323)) (node (lf 25233924214) (lf 130851950936086) (lf 25233924214) (lf 25233924214))) (node (node (lf 7895918115861830975622) (lf 16643981323) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783085) (lf 981884780365168694) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101255881) (lf 1130494776672829472) (lf 15101255881) (lf 15101255881)) (node (lf 3293463) (lf 15570616358) (lf 3293463) (lf 3293463))) (node (node (lf 6375858207) (lf 1026904285038542872) (lf 6375858207) (lf 6375858207)) (node (lf 864795044384964764) (lf 14362001466) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15504007331) (lf 1130534361642156102) (lf 15504007331) (lf 15504007331)) (lf 3211591))) (node (node (node (lf 9739988966106397196292) (lf 1026906486276390940) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 136349911810076) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023109831) (lf 126458199326806) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407076245678) (lf 909811792090447892) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9731940489) (lf 105560230330375) (lf 9731940489) (lf 9731940489)) (node (lf 103915460059277) (lf 8264961099116549947444) (lf 103915460059277) (lf 103915460059277)) (node (lf 1843407) (lf 16845471756) (lf 1843407) (lf 1843407)) (node (lf 17249018097) (lf 93468823470106) (lf 17249018097) (lf 17249018097))) (node (node (lf 87971199107208) (lf 8412490000317058220056) (lf 87971199107208) (lf 87971199107208)) (node (lf 3959857203) (lf 8265042165009354391606) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 1130511269615927332) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309861) (lf 107763951239216) (lf 3309861) (lf 3309861))) (node (node (lf 53330676293661) (lf 8412490002516081475612) (lf 53330676293661) (lf 53330676293661)) (node (lf 105565935550622) (lf 15435874362) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892455) (lf 7453178234893030866952) (lf 1892455) (lf 1892455)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 1138821) (lf 1138821)) (node (lf 8264866511433774596240) (lf 8412535038512355262492) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1153027620096835744) (lf 8412697187890150195264) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 128108608659657) (lf 855760899175251980) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 80999653353768227677749252) (lf 11543085063) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11208532105) (lf 100067101294636) (lf 11208532105) (lf 11208532105)) (node (lf 1646789) (lf 125359358771296) (lf 1646789) (lf 1646789)) (node (lf 679987) (lf 15972810772) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 1026940571136852058) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 8855301945472603127860) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 1130488178931875862) (lf 14698602707) (lf 14698602707)) (node (lf 3482023) (lf 122056528871456) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 900803493190123544) (lf 18143888236565) (lf 18143888236565)) (node (lf 12617949348) (lf 1008906379203444790) (lf 12617949348) (lf 12617949348)) (node (lf 1008928926708973774) (lf 1130514568553513002) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3375413) (lf 15570878534) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 8486367050803601473564) (lf 12013854883) (lf 12013854883)) (node (lf 55530236715075) (lf 1116998268758081600) (lf 55530236715075) (lf 55530236715075)) (node (lf 1630363545429098570) (lf 7010483400919983849484) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647185) (lf 100064886734902) (lf 647185) (lf 647185)) (node (lf 58827026571307) (lf 109962706092076) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698537163) (lf 136354877866086) (lf 14698537163) (lf 14698537163)) (node (lf 8121147447) (lf 6494019608349008805910) (lf 8121147447) (lf 8121147447))) (node (node (lf 84022336846697872777953286) (lf 125351439925259) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695688749) (lf 123157382692916) (lf 62125695688749) (lf 62125695688749)) (node (lf 14967038151) (lf 1130494776270176282) (lf 14967038151) (lf 14967038151)) (node (lf 3211535) (lf 7453376408669798318116) (lf 3211535) (lf 3211535))) (node (node (lf 103364630364300) (lf 8486466127796380549144) (lf 103364630364300) (lf 103364630364300)) (node (lf 1107989974220062870) (lf 1026926274868150330) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 17248821409) (lf 16846274670) (lf 17248821409) (lf 17248821409)) (lf 3277119))) (node (node (node (lf 1105927) (lf 774704900767711243) (lf 1105927) (lf 1105927)) (node (lf 12148056227) (lf 1008892085552283676) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 131954818023496) (lf 1630279) (lf 1630279)) (node (lf 61030076833871) (lf 8191210129628363997196) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695879) (lf 123154631229498) (lf 1695879) (lf 1695879)) (node (lf 26941055131661) (lf 1026915280154820652) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1130514566271811592) (lf 7449862223) (lf 7449862223)) (node (lf 17249018103) (lf 8191246163922941165590) (lf 17249018103) (lf 17249018103))) (node (node (lf 1253401) (lf 6715317487938654404632) (lf 1253401) (lf 1253401)) (node (lf 12953460909) (lf 100062672142390) (lf 12953460909) (lf 12953460909)) (node (lf 2040033) (lf 1130507970812559392) (lf 2040033) (lf 2040033)) (node (lf 3162395) (lf 8781541983078813581350) (lf 3162395) (lf 3162395))) (node (node (lf 14966595743) (lf 8855473066865280729112) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244511) (lf 119853881704506) (lf 35738356244511) (lf 35738356244511)) (node (lf 195719848542276) (lf 138004280361054) (lf 195719848542276) (lf 195719848542276)) (lf 3342663))) (node (node (node (lf 9740205143287027277830) (lf 85771235967004) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 30239724199971) (lf 7379508371979579588652) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486466157489772093574) (lf 8412724223781565628506) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 24696987696) (lf 855771894291628052) (lf 24696987696) (lf 24696987696))) (node (node (lf 10805715081) (lf 1116998270033264704) (lf 10805715081) (lf 10805715081)) (node (lf 130304007577741) (lf 100067638165556) (lf 130304007577741) (lf 130304007577741)) (node (lf 1843401) (lf 1130525561656688652) (lf 1843401) (lf 1843401)) (node (lf 17248952513) (lf 104463939911706) (lf 17248952513) (lf 17248952513))) (node (node (lf 50031738740763) (lf 6715425574329711493144) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840787) (lf 8855337975369133785142) (lf 3959840787) (lf 3959840787)) (node (lf 1126020317460381850) (lf 1130534359360454692) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260711) (lf 15570698288) (lf 3260711) (lf 3260711))) (node (node (lf 87046200935750735069642768) (lf 6715425576528734748700) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356162593) (lf 1117024657037197370) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400238163494748198) (lf 6493992579054663139336) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375461)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 8265006124671490523280) (lf 100066027552796) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 5570601027) (lf 8412724209487914467392) (lf 5570601027) (lf 5570601027)) (node (lf 16712016103) (lf 6051207673089068548108) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887652997285959254020) (lf 864790088797028359) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15637733513) (lf 1026915279751823404) (lf 15637733513) (lf 15637733513)) (node (lf 128106595131529) (lf 131956428636256) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023635) (lf 999906875724562452) (lf 2023635) (lf 2023635))) (node (node (lf 29139004465171) (lf 119856096428122) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702699) (lf 8486403092794760036404) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 1130496975025029142) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 1044939577892519968) (lf 3178761) (lf 3178761))) (node (node (lf 1946378261) (lf 10201022488) (lf 1946378261) (lf 1946378261)) (node (lf 11437512784544503578646) (lf 1026920777712959542) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008928926440472734) (lf 16845766704) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3506485) (lf 15571075166) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 83571943604235) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 109961632350236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495683) (lf 8486466154184659615816) (lf 13490495683) (lf 13490495683)) (node (lf 16175177957) (lf 7453223273088327909388) (lf 16175177957) (lf 16175177957))) (node (node (lf 647215) (lf 1008906378532012039) (lf 647215) (lf 647215)) (node (lf 58827831861283) (lf 117659287601196) (lf 58827831861283) (lf 58827831861283)) (node (lf 1663117) (lf 1130480481410842632) (lf 1663117) (lf 1663117)) (node (lf 16712130791) (lf 7305703369191469744150) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 15301959780) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62125695672337) (lf 8855473082258443518004) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430036119) (lf 1130507970409906202) (lf 14430036119) (lf 14430036119)) (node (lf 3326223) (lf 96768163708966) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 119856968712216) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629402) (lf 1008916274136809530) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6778806339) (lf 1130525565012131902) (lf 6778806339) (lf 6778806339)) (lf 3440961))) (node (node (node (lf 581639) (lf 819740903416971292) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 1026906484061798428) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630151028807) (lf 8412724221582542372950) (lf 56630151028807) (lf 56630151028807)) (node (lf 13503516619794991923246) (lf 1044943974596919308) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7600842271574581133446) (lf 131948912001035) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1351106279510458380) (lf 126455380754476) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1958095) (lf 137998104690700) (lf 1958095) (lf 1958095)) (node (lf 2056411) (lf 87971265249306) (lf 2056411) (lf 2056411))) (node (node (lf 18143619751945) (lf 702645111867277336) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607917) (lf 7379562420672666271798) (lf 132504104607917) (lf 132504104607917)) (node (lf 2039961) (lf 1130525562998865952) (lf 2039961) (lf 2039961)) (node (lf 3293467) (lf 111062083518506) (lf 3293467) (lf 3293467))) (node (node (lf 12819095703) (lf 136349643374616) (lf 12819095703) (lf 12819095703)) (node (lf 96111964126363120197550110) (lf 123152416636986) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848296484) (lf 6272523563778688778248) (lf 195719848296484) (lf 195719848296484)) (lf 3195211))) (node (node (node (lf 13490135177) (lf 810742494416699403) (lf 13490135177) (lf 13490135177)) (node (lf 10847144912192639614982) (lf 8486313016404165951532) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 180324806475844) (lf 9150612001129799385178) (lf 180324806475844) (lf 180324806475844)) (node (lf 16175194289) (lf 792723697592205332) (lf 16175194289) (lf 16175194289))) (node (node (lf 1319057) (lf 1035937874786959432) (lf 1319057) (lf 1319057)) (node (lf 8707709976289488486564) (lf 981883680853540916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1974417) (lf 137999044263956) (lf 1974417) (lf 1974417)) (node (lf 3187075) (lf 7305793443383040573466) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897477251082) (lf 8264952076524132401176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12282388643) (lf 8412679167994082541622) (lf 12282388643) (lf 12282388643)) (node (lf 191321466421276) (lf 1130507971215212582) (lf 191321466421276) (lf 191321466421276)) (node (lf 3244331) (lf 1044943977012838448) (lf 3244331) (lf 3244331))) (node (node (lf 123705863954589) (lf 7896017197248293535772) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691421873) (lf 8265042170506912530496) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805324288199) (lf 6494019600652427411464) (lf 135805324288199) (lf 135805324288199)) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p34899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43463bc87ef0fa9433e02e805f1b05433613e90cb84420b42864c22904f9431e2108466a18b14fc23b50c38c6a15b425950c18dca1b84353869b076a105c1f650bf8842149c23445438dbe150a85ec02b05a142ee83c8d52a173083c2ce45438a86168285bcda51fee368a858c0ff214316cc10e5039811a40e2845c5ad0b3910ce6db832d086641c4858908b03760fc41f983a71b3e1b84372841707ea06ec0598317010e019436f8cef05ae22641a1878f0f221bfc381877b0e5a3f2c07f90a101be418426c8195012e000c01e82c30c6a3442845cdb7216210cc8389041065a019484581d507e20fcc1d38d9f19de0fd416b90b50996226407f80dea1170cb437286e1082e0fb41f88399074e078c0ed8d9f010e348c845829f1b6942d604382d701ce001a859cff71b9542c621990712082363a857c74b026d42b636f84d71f963662855cd431fee3512854c06f000204da1a4c3490181429604b83430e5a20e43c850858122420e26c80de886710cc196808b210636dc37286e1210a06ec0f181df03b6075420b83ed07320a5c69190a51b3d429e84e80c0a14b426c84550a3904e1d2a84ec74b211f209c39c508b99a2016c18880eb1aaa34f4847815d02161cec7f48136a10b0cb484284330116420c0328db70dca1b841f883f301be0fd420b83a720f2422c169909c86931cf41a487958e1e1e5284ec6df213a3f2c850d0a11a8e073468b50a1838a0724696509da13a367a84fc00508cd427684d84cb000e03ac14b829919b5001e18886df068640dc3c7800700b6017c37f8d1f1a521dec7fb82c30c6a34aa84dc085010e34e2845c22d009e1b9437186a70d4a1a8c1c8811904e63f9c14c908988861792219c32d0116420c0328db70dca1b8435386a52112422c1f883f307ea0e9c842841701be41e408c909b1b1e348c6cf8d3d062e071404284cb0d4a1a8c02d903701d6334402484d909b63f9c2628432a137367c84ccd6b05aa363a84bc7df0961425641b8746a117422c6b55093832e340a845d08b1b3d424602d803901d20574818c06f018240c438f508b9b6e0cb404590831b1e08940ea81db03be078c0dd86e50dc60bfc16a908aa11f348c6d9805b09ae0302845cd2300b6422c25f8db0a11b20543ae508b862e021c36f84d10c6a2b14161877d0e061cdc06080ed1a6615b46af50898dca0cb43708285210f0fb41f981d5082d421637286e1018e03c48144d6f9ade332423e8d70a10708d416850818bde11a283bc39907ea41da83fc30d00ba030481b873907ea1c1c1f68775073209ea83ec39907d9413e8278770a07f1b7c81b902f207d41ee0e28136a0f306a4830507786863fcc13d5075906e1dc2839c8390eb141c637286e306060c1c047832920d941be183906d845e0b42835c8370f991c2e41c8736801305f43ac875d0e061c2c39b87e301820024257506983aa419e191840307e141963b181f6a0b7042c02d905aa0c70fc406f83f5099607d406090310ec5418636f905f811a063a815c6a70d36018c03283b52055417637f871f00dd416e39a87370e721bfc38187070ec61d643a581f702fa160c09c505983b6408a82bc27b20ab1d34829c8150eed414609b806f0e8e413e41b871ea09b20e43a1504b80923f82824c83d104541060479040a08f1d3c114827b208b1c3c3bc480990762022821c77901821c3c39e50398dbe40e2820c329059940fe7e58dd8a07b023481c503b845209ea81cc111032540de1a19035818240ce3c79031906e1cd2817c6df09a6133c816cdcf1fee3752815c0d301aa0fca40ec0c701920fca38bc717103940a620b83f0a04f113c2f25025851a182a811c6df07df02340c943ed87de03641f65021866219bc06d83f0a03f1b8c37083e706ca1a343d3c4df0cdd1c6e38d87a6a00f401c3d44237846e08e435740a3878e028a0a2c1450769407635986cea007400c3d4501b86de40663698389202f20ac3ccc83b0f311c5641687150f7e0fe23f3c7e70e3b1c7441486d2a02b1ae42308528a0270de41c850118dde403e31686dc8f771c743dd500d83e60fea805c3fb073e40263dd87a3907a1e8a803c83d0f2d40161b6838893df04cc1cf47558afa27ba38cc7190ea9400e41e8828a00320f43f34fff9ffa1aba3cdc82f0f353ff6015802d0ba1028e10580a3036914ae35e81330a553fee1a081f107f93fe619382ca859308bc17582c89fef0244270842b09753fd61e1838e9fe71dc47f8c8370f1d1ec641b87b09fdf0f143764fed8196036c10b4feb8fa63fa640a874c9fcf034406b80309fcb08c411986ae9fc7019c27084709fc3018407f816d1fbf128c0404fdd81ee074c0b382149fb713ac06f4fd989ba3f5e0eb85989fab03dc0e98167042d126607b806102da12627e9c5631f963f3210fc0c501a6086a10cc21f018e08627e8c5af1f9f137428245b78b6e1bb27e6ccd70ada33622cdc4db00ce121c21184728b2f166c06d85969f97075c2d784dd0b393f2603084db092211ca7e3c06101f6126624c80809f8b136c24884709f870f343764fc1878e1bb27dfc6d10bb23ef641587f990761fe27ddc6490dd93ee6356869f051a0ed27dbc6ad0d3e07640ed83b29f6b1adc3694fb38a2614540184fb18c9e19440604faf867a19da7d6c37507a60ef27d5c235064e0a4a7d4c46108fd) (ReplayFast.packedGroup 6 0x42e4830465f8d4e1a6c0ea83b507e512562198db70cbe1bfc24a8daf0be235f286dcd850be2372237fc6ff0e0d41c641c872ca06b40d41a35029897e33a2383c4331af91bfe6db843303be40e432f902920921c1c84d86df0dfe3fdc6d846ff9b6e17c4114805d1b3e0c446e490db20e20b0c3bd877d0dfe1c0c3c7877320760e641f683f50686039c86250719b6e17c46cf86df0cae12fc8388cf315922a94073817720fd436e6db85f11b3e0b5c862c4bf19e5423e1cc903aa0931b7c69b8d450be23fdc6a1502983be40e432f85ef086636dc8148d370be235246a18063091e136c86250299b6e1c1c31a856b0dbe322a642c69920921fda383c1df2072426c32f8db71b3e0c4421986df1af234e402e85f11b2a3fdc2a18c851b2e366426881c90ada030439a87370e721bfc38187070f1e1f7c3ba902904f60e641f683f50696193464550298dbe17c46ca8ff71b2e134448d4ac381ea1c4e02780ae8cbf077c81c8db71b3e0c4421986df0e263fdc2a1865f092a35e46cc8d391b2e135c0448c8500ba077c2a18d9903922b0c06090370e720fd438383ed0eea0e641404c8580c6038407680eb01ce35446668c8519d52b0e0ef85431b3215b40e4808900ba40e41698ac30182038407580e7199a33ac5f68491218d2b0e044805d0e6e1ce438187070fbe1dd413e891b802212ba24ac08f06520b341688ac304aa0aac24a907103be018c37286e30dc2012407782a501020bfc0b383292051197e0ef87130a8640e46db8d9f062210cc32f908f0c6a425c69b891b1b0d425e043805d045243241618773158b20e43be491b9b6e10cc6cf871303be197c847863509a20ad404383110dca1b8c36f86a30d3607242b6891b19062b1430582ff054a425c06087390e0e35f43ba90c8a12f03ac668508f810e077c2a186df1fee40e40318d451b0a37440e4822909ae41fc07080ed01d6039c6ae8cd719ea32160b3804912831244040465f810e150c36f8ff720720c4416982d505ae2504338833d067e197c6a28d851ba2072402e90c909ae410a533d08f0ee9197e36f84d10c6a299c32f805d21b6246a32fc4d10c6a299c37286e10dbe3214045865f0e0e1dd48648d371aca362407a84db0ada013c2478505183202bc409c20f082d197e409865e94cf021c67b8d8700ba432426287731b8a1c0c20e90969283150c81c831114ce134431a865b10261c1c3ba89411b0e251e02e90c892831b8c37086df128e1a3430e894121be320a4a3c6df128e322486fd0c921b715b469b4a6785ae0b5416980870a861b7c7fb831119ea36146b98dd100ba432402784d70ee61dd438187070eb2204c32d82bb14cd150e273854294cf022c36f8ff72072351407a84db015e150c0ca8dd1039205ec0838d108e2710cc351869b0c26299c3898bef057632d286bcfcb082d1c4e3898a67010e10cc86781df207236dc6cf831121ae34dc11490c90ee61c0c3be82c30c6a12fc6a250d78dca1b8c53382b521ae0bfc38980870866433c34d86a30c2636dc6cf8311097e1cfc86d8d85045243243b987030efa0b0436f8dd3190e0a940bb8cd701d641fa86dc6df0c6a15ac64150d788661a6c351861315bd1c4e5338433219e1a6c351861303be40e46db8d9f062241c438990d721b6021c6748ce319ca432407681bd2085435e26a90db19e51c4e38981df1b3e36dc36f90df21ae135c26a8fcb1b95437e81c80e101d6039c65f90c70b663f5286bd07114ce10cc34d86a30c26367c6db90cf03be40e418886df1f96436c642c08719d2338c67b90d72191299e21990cf03be40e46db8d9f0622299c5618d95199a13540758c8519d600d487080ff21bd43866758d39213643746a850df83be40e437281690b6606dc10b50dd837a066486cc0c10132434e39a88370e5532165338433158633346ca90d908fa13146c94ac3811e0ca416690d320e1299e38981df00c61b943708a67011e0ca416682d107e241c400d80ef0102059c20b4a678e2610cc867869b0d46184c0ef90391b6e367c18886e50dc61b8484d8d791a72365426a80fb218e2b0c533868d054a0bfc6b3822304fa1dc437f878f17da33ac07382db068d2fb60458049015d2b0e18886e50dc61b7c6cd82a505fe359c111827d0eea1c1c39c8bef14d205cc0ba80c1067e2b0a533c6df190a2fb40ba8a66a18f018c37290c70102059c0d950c78dca3f4e02481b68e2710cc8678db71b3e0c4423d871320e241047e98ceb1af2365407384d5218e128c66650c7806a427c039827d0e3e004437f87cd08cd3f4e389907108f610cc34d86a30c2636dc6cf83111fa6128c86390db85ae2b7a863d0cf19d233cc65f90c909aa427a7e9c0eb01ce128c65f471388f610cc34d86a30c26077c81c8d9f1b6e128c869909b21b212fc18886df0e7e1c4c07680eb198e331466b8fd30c6a320a39fc4d109aa3722389d0cf0dbe1c4c6c18d431b92432431a877517d6320c383817721a91c4e38990c90ef2427c3878cd70faa431a389c6df1a6e361431a842117d6320c23381770fae0304389873ea13f1dc43bc86ff0e1e1c7c3ea909ea1b310cc86990cf1b6e367c1888d791b2a333426a80eb097e365c21084670f9a1f5437f870f0e3e1de4039800304f9435e3ba81c90e0e435639c80c0a1a7022c19482cd05da0aa284fd09f00e5)) (q (ReplayFast.packedGroup 6 0x461c209917d07ee23ec8c4d03903a234640ed8d2507ee07746969181037640dc16991231a3e0aec5de505da0ba1cd28c3d03903ba34b48c081db1a4a0c640e88d1901d206ec02c80d9230a030439a88370e3e33f401b815f00dd461604380831a3e460e8b48ce0a3031b7c26784d31a563fdc69440b983a2076c06c80cd00b21b7c1cd91191aae03a40ae806f0e3e1c8441b88390e6a1d1c396917f01720c341898da11b22448c8b482d105a633c40158097032a06428bfc1db03a2355c0ae80e903ba36fc0dd80590dbe343408281390a4e36ec7fb8dbd0112133c060517d9b420e6c690517b86464492385c01301821c2c38051798fde1e0a8bbcd691b1a45d6047906ca2df45bc6a55157845e455a8b9c0dd0a0945c603181e10a76053a8b7c3bb1b391f2e41387caa2db08bc181516b863e35e23ebc7b90fad45a604582e90599459e26590291b160c948b2c67b0cd5434e86980c0a2c71cdc060511f81d2038c6a7911f19d1458608381051a6e40e468e515f8dbe440c09b808d020606428aecd8d077636828adc08f064d45663df83fc99df06540cc82f319dd455e04782e5059d45060ad9140a2ab437c0fa515180b2038c8a84d0b82b6342a8a9c0e901c6354c6a682f319c9454604b8071229f4304397514d821604da8a5c3bb0581452619183f0a28f021c1605145a07205ba3d5c83b0f55450e02c80e9037e07d409b90a30ecd337e40a8780831f1b9404686df031e06e4049903919be33f48a0c15f1a311c4e04b87830fde1cca179c08b01e60bcc389513fa0d234ea3dfc82d0f7d0c9e11a832705a144f623e8d40a2771e0c00991398fde1c3289bc019009244d60dc8190a26719fc335482d905e20b2898c73d018144be69f90391a4944b66919021a07234f27f8c36f07110b8e17190211a7a3fc46d6512785a236427f8d0390dca1b848938ff10d4e1a6c1d951278d4e1a6c1d987bb87ea1eec5fa4ff1881e449a3bdc77b1fe20d0a893c7bb1771448602e903b04f6432c69c502185c640844a08d3aa23b1dd413d50218d4e1a6c81c912720420ed2171c2e3223a445c353869b15c20d5c1f683f103b6077c89083b4a23b2fd4353869b223a34fc57083570f760ec4890c29d1a911eee5d683d318711ea63dd87a8a23b40e488e835715c1447661c86a70d360ecc5fa8dad07a62eb2171c2e317e9446e1209120a03f405c1c3478583be0ed2171c2d30dca1a9c34d911b0f5220f43c2911d208234f481c9127203e0ed41c88d9f011a1b7c0ed818f05a6410480f86e50d461b8c8348295053a06e42f38093168632b412582e2a23b44746d6512b86de0e1a894cdbd09a2370a891c08d2245449e88b912583b60fca891c2cf059a00ac06c9022a237446c88ecd3d07a244741e98c390dbe322c04686e50dc210440e8818f041e15e464e5121870e1e843e288351f69447681c83d12239447e0e89078a23b1a9c34d83b31759446e37286a7077e0dbc1c88b42a073076481c5119806e343288bc3310646125280fc1db20721b94353869b0dc20cd424a833107e60fc41da828d082e199c83c901f0532438266fc15d02b6340483c8cdea22b0cc426f86790cd51c761b783bf0e3a1ea2885cd390c6a35127e6cfcd1989421e36f8fca92830cd437286e1092a0cc4843910b066a1254198902b0dca1a9c34d86e1076a077c1f88417222a13a433785fb05620aac07b81670096250288ac4df22271a8c34d91118cde19ac30e860ea21f137c06f510d86160c346bc510b866a408624a83310dca1b84810841703aa0fcc14686670cf2407a810c3ed051a408287fc05b1b360c2c81a8dd709a6133c66a90ff1b911f5626984cf0fa944260778bec9a07340c0ac8d1aa20f35740df8d2a8e071c0c68b81bd1a3144160dd8d51037a06fc69c90391a3d440e09b810b020a33fa880c0c10e161df2876c8370ef5438687690e119d543fe36f8ff7218a34a401a90fd82ba01ba87dc6df1b2e3fdc6ca507f811e0ca416682d105a6088483f50f9a18a43de01a8098a1eb209c3ba50f39a3e341c66690f182b604da877c0eb01ce32fa876c2db05ae359a86fc7672183209c39150b9832e07d285ac05d21bd40a636f84d109aa1f566c28ff71b051c3e02d80c1213a04fa37fc6df205112562198db71b3e125437f870f0faa3612814c5250a4e16846c347d58dbe3fdc6c184d51a3a1a9c34d83b521820fb40ea865f07ea037419490b91af242d4814470f892a36dc6cf831108661b7c353869b00ba40ac1da90c107da207432f80cf01ba0ca48768ff7097600740168419084a41648778d291a4e347c26a85f121921de438787d508ce11ec23e8cc302da0202877c6df1fee0fd46c78daf1a7a13540e290b5097e33ba876c6ff1b6143ae41e87a8a1d317c46e650e781060b6c04d50e581b60fca862c6df1fee4312871c0ed01d6331a825c3870e0f405c3684703837e071469946ff892a348c21984952182197c06e81d50d361a9c1da83ed0e0607140e686df1a7a1bfc6d9470388661254860865f0652033c34d86a7076a0fb41fa81d5103a1c1c6db84d10112367c18886df1b1e42d467790791a7a042c7e58db30ada1c0c075904b19a11c0e114805d20fe030416982d50e6e35ac381804f0eb202bc0ca817ca1c30b5467350df806e01ba85cc6df038a073469b8d870dff) (ReplayFast.packedGroup 6 0x6ec8a08d6f1a7642bc69a9157214e34e2857c15d01d202e40dd80db01b20164111919921520c6c3f78d4b0ef2447a6b7c1bb228235bc0ae80e900b245343a388370e3e42bc676803500dd45060ae80e9061a4662857c05902ba06ec8a6874d102a1ddc3a388370e3e03a406d80d9215e4664037831b000600e46bb911f84fe17bc33750ff8332025a6bbcd9d22ae35da857c15d037603a4853c313233104f609e86e503ce02e40da8d6f80b205740dd8d6f229a1d1c41b871f0e9a20543bb815d01d206ec06d80d900b24664037830d06260c6c001803922ee09fc8b485ef0cde36726b7c15d01d202e40dd80d923320c341898d3b22d234e209ec6e503ce02e40da819502ba03a409681bb00b234dc042810b229a1d343a58815104e1cec3ad817b02fa04f425f8d84827b02140dd86a70d3615b46c381e3077235fc3dd83d50956030205cc0db01b2033436f86a70d3640e40ed81dd03a202e48a08d6f027a0ee488f8d7f1b0e353c87e917f1af2448c16882d3005600bc0c884bb032a361404490a707ee464c6bd918f22d220546748731012d429e0ae914322c2341209ec0db01b2456c8d490a71ae204f2853c087010602246759051897e365a09ed15b1ade45040e881db0376016409e8d911aa203a40ae90a701821ce48288827000242ba853d15b01b6036418e830f1b3a44cc6c65051a28207448ad8d5102ba03a482e413da282074409e815d1aa904f687f8d6f2282076c0dd8059027a000488c8137062a429a09ed0ff1ade45040dd80cd00b21b7c09e81910206414287fc1d100d203a487180e321fe354a09ec1d100d204f48ca81db027a45440dd91ab80b240c28a8c3150616368209ec1db0376036c06c8059027a43fc82e80c1062a0c5c8998dc2a0bb016482e50ff82e20b8c0e880db01b203a467284bf21fe357209ec19502e20b8c0dd805901c604f415b9030827b038c8d48d6f2282076c0dd80db01a6016404b91510e5e1cb423d882710721d2c39b813d018214942938315062e36ec6e1860708ed46a60ee8db29adf07746b78db2a34f036c06c84cd09a2372c6ec91a58c0e19ba6b7d141017207440ed81bb01b6036406680590dbe35bc88f8d7f1a9e05743ea90fd22fe35e489182d105a600ac0178191097606546c28089234a20e4396809719d245a46bd83f7061e40da8d2c7370eca03041ec81f4a2ff02e487e87d5228207446a7815d03b635fc88f81bb00b2021c18a9030a1fb00dc68247d58dbe1f526b7c0db01b235bc6b8c4d709a640bc33786071f6237326b7d14103a2076c02c8d6f0f9a20dc38f8d71007245fc87e8d56a2ff35c401c8d6f0f9a20dc38f915b2282074402c917f1aa243f607490fca3470c746ce517f9ade1f44413873903a206ec04391a2a1ff18d48998d629ae335bc3e888270e72456c0e881db0376363c6b88087234635b26b8c1db2282456c6c78d6f0fa620543a687d1104e1ce43e688370e3e0e640b882e303a2077481c81bb01b603640698069045a0a4c14a82991ae236c404486351b6e19ac30386712346355c8bf8da101d20adc87f51a380b20c546aa80e90181467e1fb834a9ae3074406d80cd0dca1b7c25d84bf005a44d26b7d141233e468c6b782991b6935be06d80cd00b201a436f8d731fee12ec6b88419084a149c6b78464a347450402c81db0732467c840915b2346363a840c0db01b2034c06686df1b7a3fdc25d8dbb005e106429390810525468e043914103a206ec18a90911aa9467e8ad817105c6467c8d0c6351b1d467e1cc914100b2467c8d085ef217e36dc3038daea343036c06c80d3052619bc1168d76a33f02248ad914103a2076c0dd80db01b24684337808922b601642f790bf0c0e36ec6ad919f1b2946866e18d631b3a467e18a9090a33b036c06c80d3019a016436f8ff7097634a40178419084a0a4c69385ef230b11f42335141a072348a865cd2f1f63036c06c85fd0cdd02e60e881dd03b640e40dd80d900b202e47d88d191a4a34b40748319230245048c280c10e72209c3ba80d9019a40ec13d90cb1a3d450681c81db1f62349418c81d11a3203a405c86a70d3609d41dc817105c6016437286e1082634841fb88b923113ec60e880691f6245048cac0e921c6354a8a0c0b903a240e40dd9195063246648a0815d1a01466e06c80cd207609ec8658d50a333016485487ef0ef209ec006800320a13ec605c81d103ba06ec06c80cd00b2465418c91991f62357c0ae90a90fde1de481d827b21963662854c0590e4e1d3c8545199a32a0c6405c81d10376036402c80e901c633948b48d011aa2056c082903b20aa04da7d8d195063202e40dd80db01b201647d888150e761ddc13d8281001617bc060866f232f135c8174fb1a32a0c6405c903903b61a9c34d8275077205c417181d10376036c06c8059232e463c465919906b619ac5d78d630c9a3ec4533ca67050146665ae9123152e0aec6a85197817240e40ed86a70d3609d41dc9192a32b02e481c81db0d4e1a6c13a83b903a2077402c86df2232355c6df80e902ba01bc3928815231e2e428c9c6df172146466ae8ff71ab5463e3b4874d0376033402c86df02ba04dc09e81030b0606440ca81f6a31b03041f1873b231720543db51879aa2455c6a640b9817205c417181d103b640e402c86e50dc2346469280e90632))) (q (q (ReplayFast.packedGroup 6 0x410c0dd8059010a030439c88270fa21f1c3e6873b102a1fb4351869b08ae184c6ac8d850ada16942c44d5989ae06ec02c808501821ce4413877501b203342f890cd19e71b7c6cb856d190d1f3606d80d9019a016436f84a9097600bc20c842505a2364c6bc87cd21f51f1e26b90430376016404280c10e72209c3ba87d10e6e20e43ef87590e6a20dc395812d03a6077c06d80cd0dbe1f1c7fb84bb0832109425f8d591b024474679819921f136060428d8119d200ec0cc8098a23b016487bc5f12191356602c8d4f1ab635643e6c5f123091f1e04284d703761f1c87b8dbd0ada18d43e650f78dbe0eec2b38bda8f8f1b7c3e38d56a08704b40e981df0b0a02e406c86df01d203ac0718d331aae357c6b18d5319ca45a425f8d510f8f35741dd86350ada2f5a096c58500d602e40dd80d9019a016468b8d1d1a5a021409691810f8e347c168802f208634c418d90f7207e03ac07191831a4143de06d80d30bde17c46948d2f092611ca821c06b0172345c2c28d2d019a036c06c87c71a3e34741669181025a02140dd80590cde19ac2f78d27207e0c341ad8d20a07f410c13e47c780d6161469691811a3a04b405c8d17010a06ec06d80d900b20c4c3e38d310cde19ac2f7827d0ef21fbc39e80c11a4f03ac33f8d208f8f01ac68e85851a5a460405c8d170dbe1f1c695856d0c6a322a3e6c4b5001e066c0be47c781b6033402c86df1fee12ec6948419084a17c4693803b08fa119c3e688370f8e10ea465c0db01b245922c2c06b03c2348a096c0d9019a088411482d11a3d01ae353869b025a35f42c290f707a20ee4035839b22420c640dd805922c2088c8b3827a827b1b7c26884d5232101ae09e8d7d0b0a43dc1cd812d0d4e1a6c1e883b922420c6402c80eb223a01ac465903f1bb1232e1cd88cb224140fe0428319207e36641dd8b5ca07f06ec06d80d9019a1b7c16882cd005e0b4c25d903709a23742035c05906320e6c075911d2242021405c81bb01b203340358b5d207e135c8c6503fa07e45bc16982cca23b036c06c866f0cd617bc338911d0501448618c80b903760364066912122cf1dd441387b507c5458606c8b5d077645dc6c791571ad543de87b8daca2a718d46c851418636016407580c10e6a1ce441b88270f1e1dd41a5827d0c9a30e288fc30d01b60364337866b0bde19c413e911d9fe60d2a87bc0d9025a04f432f8d548ebf0b446a84585827a04b405c80d90b0a416c3af8d3f0cbe34ca82dc1d703c6355a3afc0d9025a04f42c2905b07ea1d7c6d6505388e611ec03948259076209434c475f9afa04f409680db01b2197c1f6839900d60c34189831b1aa635446b1904106b619aa035c0590216414c6ae856d099e02140dd80db01a601a48cd87790fde1cf4386874f0ebe03048a6813f02fa438c03585250a4e06546ad9153091a088c23884190025414e0dd80db01b2033436f8ff70976356c017852705a204fc6a8874d0626414c81d505b9b7e197c6af45859afa04f409680b90d4e1a6c1e883b90b0a161c6d988cb87360c640eb810b0376016436f85a90b2e149409f874d102a1ddc8cd45879a8e075c69945858f760e6c8c9831907a204b405c858103ca161405c81bb01b2033402c88cb21ee149c2c38d4320b6030439c88270eea448287bc8cb0b0204b405c81bb00b21b7c34d86a5170e15147fb8d45099e416c060870f0e720034413911ca0b71b7c7fb80b901b6031c06c80eb01c634ec67191690b66123488585050cfe352a2c2c3d1025a02e42c081e5232606ec34d86a5010a042c5ae8175143e07ec0ff89951736160c2c28b870e1e1514036848d16f135be36f919307a62f6a677c6df183904f609e90f71afa1b846b7839907da1b940f3841703c6057407480b90376036c06980591a7a36cc042810b19de35ac01c822321fe1c7c41b86fd0e8e004c09c84190a4a149c6d7848d08e133be05c8d3d010a057407481bb00b2455c6778d8f03ea416c18987690182205426784d30e6243e46d850ff80b243fa87bc13d02ba03a405c81bb00b2447c8b0914122ce34fc6d0810b229a450c3a38195033220dc87b8cf10e3e01c417980391ad9459e0dd911f22c2057407483192331458688f80b9027a057469b810b2286065c682512787760f7a88fd11f1af940a60858085205205ea88fc39b1b5904f61fa813d07320fb46be839b221a43dc05c8d3f021602140f3812d03ca057407481bb01b6033402c86df223201c438f88370dfa1d1c00981390832149425d85971b7a168c05c8d3f010a03a40dd805900e21c7c3918837104e1bf43b3801303ee10748b08db8a21b036406682210452449a87bc1e7025a02e40f286df21ee36e423e8dbb0a6e443287bc0b91a7e042c04281e7025a07940ae80e90376016488f81390e8e20dc3959161098a43dc678516183321314678511f8dbe1494886c5a90b2d42be074807780b201da814c6df0eb61d6441388390e961d9409c81f70a4a168c2cb413d82ba03a409680b90376016409e8d6f1a6e02148a687470e9a20dc40a871f0e7640a406090af1aca43fe01c806ea15f03a406380cd00b201bc019803519d20bcc0578d7b05da4432853c03521fd40a606d80d90dbe1a9c351869b20521f546c58d870cde078c1dc8d7f23260fdc3dd84ab1af636148b38ff70c1d35be0ae80e90172) (ReplayFast.packedGroup 6 0x135c84050a787761b7c5ed812d017201ac8ad909b0376016406087370e721cec41c8827102a1d643e887b707ca0e646aa81d3214e042c2bd817aa14f01ac8ce8d2aa127426c0dd86df0d361a946a88d39215a074c0eb80c11a3e366439b87390e76042c41c8827102a1d643a587ed2126365c87d8ff70a4e151409f83d3179d424e085856d02fa15f42c447bba13606ec36f82e30f760e648498d51215a074c0eb8d1f1b32042c3878527191615b487d509387762fd2840c4d503ae23ea82dcff71ba140a62b58bd69877456c84d81bb1533416c6ab8d3f1b8636446df81d320a63494060810b0e6e20e43ef90c30376414c0608739104e1f4436f8dbd21023fdc1cc8dbb0a4e1c3a096c06b01b60364096866b08662a64096806b01b6036433584330dc21b940f38413187640a48ad88cb0172426c0dd80590dbe1b8c85390931a9636748b785a5176a2ee41819037095612fc6ea5093817201ac8ad909b0376016484950a7817201ac8ad909b037601646e19093a06e193c61c5029867a30e419e8bbd00d6456c15d8d8e98771b8437281e700d6036c06c812d0cd610cc2098a99187537160ae914295330fdc6d6412d80d6456c37086e3025a3714219868d11962a626b6c15d22991cfe39f8dcf099a375254cca990ce201ac8ad8d6d00b200e40378723104e1e4c1a3919f05aa36426b6c06b22b602e40dd8059214e07848598d1b1ada34d48498d67077640a2859c29900d5429e14c8d74a0671cd40604a99953207846d94dc580d63ec46da4d71897e36f254cc15d1a4516961fb83bb153104b603580db01b235c433880b900d6456c84d81bb00b21b84371812d08661a34465915b05321692096c0b900d6456c84d81bb00b204b446580c10e6a20dc3c7919f1b59232e8a8830f1b21169606090350e6a20dc3c7919f1b220b546b64585a0660302096c06b03be079c8ad86e50dc2105c1f68399025a0c2c6c7412d817201ac8ad909b037601640608739104e1d2c865815d220501ae05c81bb01b6036402c8585025a077c0e985a50cd619c46e2806b1a6e353c6bf8d870faa021407480c10e6a20dc3c788cb233e35ea465c06b0b4a232c6c4406b81b2169409681d30b0a033402c806b2166357c07490a71b4e0fdc88f822104520b446cc50b39b8a036c06c85a50cde17bc09681d3017206ec06680590dbe42cc69980e921564474168802f044212ec81f80891a89447684d8d3921f308a481f50ab8dbe133c26990aaa167371406d80d90b4a19bc2f7866b025a074c0dd80590dbe0214859875f21f240fc26784d3232143e6075867f1aa51d7e06c80cd044208a43af50b381d202140358dc501b603642d2866b0ce206ec02c90a721f242cc886c0c107ee40ce819834aa1f3036c06c866f019a133c26990f907ee447c110822905a243ea87ccda90bf6368a859c0db01b2169433590a70cf236a2853c0db01b244ca035cdc501b603642d2866f0bde04b40e981df0b0a01ac0dd8059225e355c8868dbf010a03a481f90538dbe133c2698dbd20873fdc6dd4dc581b603642d2866b025a077c0668dc506320c341898d910f9a36826e2c0db01b21694335812d03be03346bf8315061e35e46bd87cd86b60b322d2c12d03be16943e3c7c706360c746bf47c79b160c646e145a59b6e410c09681df0b0a02e436f85a51b0e36fc6a387c71b320eec3e684d109aa23ee8598dd08f9b1f1c6cc82290172351c04281bb01b6033402c86df01821cdc39c8839104e1df43e882c70c6a37447fb84bb1b96106421285f1230a37123e3c0b91a8e02140dd80db01b2034c06680590dbe0b440178221045e12ec6ba8dd10072134481f80c10bde17c439a8dcb106e339a2d2d043025a074c0ef81bb00b21b9436f86e109ae169420987c711f602140608739104e1f443e690531a9e35fc6c290a71af543361fb8c1ca0a7414c37086e503be074c20980d9019a1b7c1108223221a0b448bb8d511b2e429e1fb856d1839414e26b81bb00b20214060873b102a1fb439c88270eea1b8437281df03a6104c81f827b0be20e6486690a720a635742b68d6ea19b17bc26b81bb01b6036406980cd1b7a36ec6c8856d05a200bc23c85250b15429e82983f71b0235ba829c08509ae1b7c60e91411b0315b46d248fb8dc21b9409681df03a6104c26b80b9037603640668d371a7e34cc69d8d3907ee0b4447d822122811f1e37086e5025a077c0e985a50826135c05c81bb010e1f1c69b8d3f1a6634ec11483f72281169626b9043017206ec06d80cd00b21b7c2d282e31a6e360484d8d392216030431a8ff709761ce48248d43083210944138d410fa246126c0c0b90376036c06c80d3019a01641689169005e08846718083006a030481f87350bde17c441b8d4319cf1c7c82945a589ae410c09681d30376036406980cd00b2021406087350e721cec41b8827102a1c7c3e887750fda1f1c3e685a51a9e35746a891870ada0b4487f858b0056466c0ab8525073205422d2c4d7208606ec02c808501821ce441387d10f8e1f3439d88150fda1cd441b871f0e56036406685a519ce15b46cb82cd22d20b4c8538cf499cf410c09681d30376036c06380d30d461a6c2c585890a4a168c6738d95091a356623b85050d12182a673c0b901b21b9436f916922ae06d452881ed033243fc67345a589ae)) (q (ReplayFast.packedGroup 6 0x440c67451d59b6e474e30991d18be2321a8e7c8390fbe12ba8e6ccf1220636428e5c1c70ace0214007842103020eec89e51c98216373286bcdb70662001c1f886df0dca1b8486b51c78182427409c51c58dbe470a889c45722254446351869b061244428e1cfcb1aad47060b881bd0e06355c8dfc3a707e546f61918a98a3771b7c8dcc091097546de81580dea36b18d45fa51b386220c6c6bd51b1873646be31a8b56a35b36748818cfaa3231a8c34d9190a34b0cbc8d251a987a21b9436f86e11b463f2c6ad841323470fdc5dc519d8dbe001c2659140816f016405b5121838e0214890519589ce13ac6e7519380b2001403950f9a1b643e28c8c3250cd619bc33d860e945f024436f84e309761094003859d09520f440b886e50dc243ec6c984d508fa367425f80231f9613dc67581b5064a354420981991b1a0fdc517518f89c6463600391878dbe45028c2d15b053a366a8c0c0070dbe46046c15183811e1cdc41c8701010a01641688221045e359401c8013020e34128c0c4e722ff14dc2d0511f80b2447a8bbc4dd0b41159e2b3916f800e1b7c8b4c4dd228135de39c88270eea1cd441b871f1b3a023c1938d8b07a21f1c00380591aee0c7c11190ff05a209ec0ab802100560e641cd814d1a61459e33785fd1b35459689d806b1b2944ee22b84cd2275458618783191af54576195812ca29b1b7c00384eb228316a42ce513d88ae44ee0358d96a243042c1cd870e8acf159c6d9511f8be240fa88ec5f117d5440e18f9168a1970b5c84050c5853a18226e3c39907e52a6604886df09b2040454c84ba827b01646e7813d1b8d420601a809a9ba703a40758dd31ab935ce6ea86a30d36184c86d8bee99cf0164047832705a23614010802f044208bc18d8d73018200e439a903f106e17bc67390daa0a343043bf40238122139436f84bb0046349e693866a9fe70d2c7f9903a9baf03ac0718cec9ba741a46d2412d811e0b44010812c9b870b5c2d24d2781221faa096c6e50dc6023c16682d101be08bc0964bc988ca01c42928157029d2a6601180de8fd713fc06f412d81ea0c1a05cc08f06560b4401786df09ca12ea05bc5ef207d01ae26f86a30d36023c193832b2221001e06c80db0172001c07580e300d634ec67184bf22662a62035cbc90dbe2f6c88181d501b601ac00380eb025a02dc1dd8dbb22b64574063848d0b6614143448dc0816f036c035812d22b6034c6ca80b7091a11dc3008d9a816f01ac003812d22b6440c0eb8d9903a6347c0858d95179202dc0dd80590dbe14942c5848d0fd63114413806d0e9604e262dc66b234a19fc6d14bc9825a440c06d800701d6038c8628bc91b923694063848d0b6614143448dd2979304b488181d70ada372c00381d701d6369c06d80c7091a16cc28286891bad04b688181d703aa074c00380e300d6456c36f8bc9025a349c62d8d7587762f6a6b8cdd90a4e34c262dc6a50d36115c2a286df1b7e34946e18cf10a4e12fc8408c5a9a4f1a9434d84570a8a1b7c68f8d991877149c62e412d8d4a440c0eb869b03a6115c2a281d5000e038c075806b22b6349c8288d71077604b461d856d1aea369a096c12d097e33da61dcc3b1ba135d6035915b000e038c88181d71a4e07546b883bb03a641440858bc9016a02e484d84210ada376431a90cb052a35d26b8cdbf19e215b46b85051a16612fc6704d279b3233ac2b6905097931a9488181d70d36074c22b854503aa001c075806b22b6036c06c86df0cd6349c88e867f22ba369c2938bc8a23b001c07580db01b219ac88181d701c6360633f8ced1b4e12fc6c05103800e03a46aa50cb80b200e4112913b058d430e8ad8d8ea17f3fdc6de84b38c6a12ca859cd2d0ada34aa856cdd90ada40b2853c8270e0940be2c3902ea05b1b7c8165093a1f615b46cc50818c6a36f2817cd91062e370a7d8c15b0271373602c815d0271001e03580071ac30a746da4c3b8d4a160434d84570a8a1b7c5ed8bcf0ada149c6954a9980d6456c05c87bb85c6442c6a544b58c6a12d23dbc6df0ada29422c3c315234504f601d847d00e5004618a83bb001e00440c084ad058d001e0038d9e825b149c5e74007817201ac8ad909b0376036c06c80cd00b21b7c003866f0cd63ec42f786070ce204f4187812d03a6075c2c380c10e72209c3e887b71bae34bc85f85271ba611a420c84ba8f6f02e4035915b21360c3c0dd805901821cdc41c87591a86372c6ca8d290776042c0c090350ada0b5c8628dc88b0f37342698dd6825b001c0358fb1025a358209ec00700d63ec40968d61000e01ac7d881d51b81001e09680b900d6456c84d81bb00b210cc4658a990b0e01ac8ad8433025a02e437286e11b6e04f40038d331aa2104c1f0c3bb177904f6268813c800f02e4035915b213610cc46581bb00b2030439d88150f6e161c1f081d31b6e363c05c806b22b6426c0dd83bb05c60aec003458780d6456c21988cb025a02e484d81bb01b6033402c86df1876161c6a58d6322de074c0eb8d311bb2042c81780c10e6e1ce441c88270eb21f440c0856d1baa3fdc25d8dcf08321094293846508fa371a2c3c059017201ac096843322b6232c61d909b0376036c06686df0f76424c31a813d01821ce441387d1214e34cc2c38d4503a63fdc25d8d171a8610642128527227a119209ec6df027a) (q (ReplayFast.packedGroup 6 0x23c0608735106e1e3c533903f073208846b782cf05a60d0a561c08f158646ca09ec17f010a016403587c701821ce44138775027a364c1dd8d7f21ee36da6c9c5672251356e16782d3206904f62b3806b0d361a8c22b861302fe021402c87c701821cec40a87ed0dbe04f46bc8d5b231a47926adc0dd09b2460c2108d84827b01ac0bf87c70d361a8c22b86130ace1b7c8e8856708ae021402c80c10e6e20e43ef8735106e1c7c09e84bd20863752561c2d123260b32035c17f0022021426f806b22a235646bf8229016e199433c8dc080d7137c008800700d645746c8406b82fe01ac26f91b30022159c04280590d4e1a6c18780c10e6a20dc3c7914321f635e4561867119d30d2c1d88d6e9587021402c80c10e6e20e43ef84df0ace199448d80b682ff071c0de91c5205501ae035801122a246cc2b3808500b21b7c060873710721d643be8d5b1afe0eec46a818102fe00340ca82c105a60b5c16a8ce9158635926adc739104e1dd439a88370f1e137c02c903b21920e642f786650ce219e41a58d6f1b8101ae22b91b30ace021402c84df00d644446c881c70182356c39b847d1072364c3ac87df097a472c257913ca32708841699192a3830ca409651b38022367a32ed1b30ce21a3432e848f0bde11da8d9c6df1916136c351869b191a1414326848f0c16321a85bc6df216d4686292853f224234c2002c08500b2030439b88390fbe159c00284aea327021402c80c10e72209c3ba8567206e09ec1cc8d6ea287001c8ae4d6d88ae1a6c35186130dbe35ec8e88daa9ab7021402c80c10e72209c3ba873710721d6439a88370f1e1c7c2b38d791b22476c03985ef0002000c332818104f619c41e9834a9877369c2938d20923f46cc6db40118ace001c36f801100ca0c8448f84cb1ad9247e0088321000e247c0e391c120d2421c815491f80220c848ad8065066a159c0b880070dca1b7c61d919320d20fc41f983f507320e9c6ad8c5b1b6e450c0808a9901be022c48f81b50c6a219c6ae819919e9450e0038d511a3e04040ae810b01be450c045819919d5356e0428059205e45bc18b80c10e72209c3a584db1ab5464e61d80110642456c0328567000e461c36f8d6d820235b28c3d02f19ce136c6dd516f89be136c6e7502f89b6365261dc0110642159c003902f07e60e9c8c991331b6e45bc61d91871b65464e8178011000e0c841f983a70ace137c6db916f187613746d94c3b88ae1a6c35285810a8a30ea8b7d02f0022001c19083f3074e456c2b3808500b2347c54c83171a5603048a991e10e6d30ee36f8c3aa05f0044190915b0ace0214003805922de44cc817516f80220c848ad8567010a001c02c84df205f40bc060873710721f7c8b78d911b6e2a648a98dbca2df021402c80c10ace1b7c6ba873710721f7c008832122b6159c04280071532410c6cb516b8182473c39b4d6d924e037a6adcd291ada356a8a9c421096944a636f8bdaa17f36ec85f8db6a0871084257502b838e07246df4d598ace339e36f8d748023001c353869b00220c8c1f983b51ab2339c1918db7232e134454c873f0a8637426acc0110646001c81585670dbe35648218101153244cc06f8d851b6e023c48f86351af1410e00885671ab244cc6db8323000e40ac36f90431b5e3fdc0808db101be023c8d0891ea08735640088323000e40ac2b386df0d461a6c22b91911b6e184c2f889190202037a6acc01120d2410c26e8d58a087410c26d8daea0b741a46aa504389be36dc6be800700220c8c1f98399010a016418d85f114cf299c0604d59839206f46af44b3862640ea008c5670dbe004425984cb226644a482d9042896700442b38085000e016436f84b31b7e471426e81bd226616843e3905b0a4a03046dd87390a86209c692874b239112ce00881010ace021400380590dbe07246ac91330f8e36dc060873710721f7c82d8dbb00ce3fdc6de915301be0c7c25951538dbe023c8a9891ea0b736dc8e98d7e9ab300446bf85670dbe1a8c34d84db09be47546dd40118ace001c008919d09961b7c67391971bb21354268905b23b1339e2659132802345bc2b380070dbe478c008810117b6249449380df077645aa008c1c7010a01648f191330f8e030439d88150fda1cdc41c87df0e6a20dc38f85670dbe479c22b80111aea1b7c7fb845700ce071c04280072326356487d831f19cd464e6cc8d778202477a6acc067038e44cc2b386a30d36162c2c485250b4604046bb847b1ab135de2b3808523251ede0cc87b68023071c042805901821cdc41c87df0efa1d642b38d77002240b28f3c567000e1b7c351869b0c2647648e8873710721d640e38567010a35dc1dd8181020e3452899c3252265478e26f87c723c6136c3e651e3838e021402c80c10e7620543f685670dbe1a8c34d84570c26478c8f2cd870b16321c2308c45094236228f1c5670dbe47440e3808500b2030439b88390fbe1df43ac85671aee13646d88011802212ba8e9c6df0d461a6c22b91d2a3c320e43ef51df811e0c7c06f5193a32612ba8eec53f029d476636f86a30d36373c3098c8717b6322c492864d077632346ca831f23b1476e02c80c10e6a20dc38f8073000640fa8ecc08f059a0d8406f44b3896636423e6c0dd01a2159c36f86a30d36373c3098bdb1916321c1dd864d1b2a1f3464651d79af2) (ReplayFast.packedGroup 6 0x1c8a0869b091e1a8c22b86130f8e1f7c002800700b21b7c00889430952024425d802d083210948118d411a96412423e84d508ce25143e888270e72030407184bf19c5250e34d848f0d46115c30987c70fbe001417180070d4e1a9439f89432072159c1dc8545063e23ec0438d750c6a436c6e88d6d1a5535d636f808d000e064c0819039000a00446988d711b160e6c3878a2f81d2038c51749438d361a8c22b8613000a001c6a58d371ab204042f8808f063e250c06f45678dca1b7c2b34d59800a1eea3efc00505c6001c06e8d5922b61f7c6ba916e8fbf037406b848f22b62a6481c86df01a2001c0c9802b0fbe1a8c34d8457218935be68f8dc51aa12a6600282e3000e352c54c910a9ab3001426e80dd01a20b8c00386df1ab245bc6b7819300560b446bad02f0c6a2a6426d8dc89adf136c6a14d5981ba001c54c8d589adb149c6374d59800a004424787c701ba034417180070dbe1a9c34d8d592072064c1dc802b02060b4467780e901c623ec51786351aba41e467a48fb8d361a8c22b8613123623ea6acc4cb01ba034400282e31a9634dc6a2910b0112440c1688ce30442038c88f4cef89960014171805919de021c0608739104e1d2c67c86351b0a34ac62d8d1099f301646988d1518b6362a677c4cb01ba034402c8069064e35e468f80890736030484e90f299d3072c6988d2b190718d468f4c5b873643c2561c8d11a5528be6b1907919f5246e6ce85f11af123ee6bc8d1f11a30e6c5d448218a4e3ec23efc6a70d360ecc14947cd863235e22b3c08d20c2064c00f856701bd1cf601b858b82b601ba2b3c0f301fa06e225ad06b0e3d123e26f9132817f001400386df1a7e364404680be864f001400386df1a8a365c05fd0bd032500460e581cf1a5a40e46a34005800e00140708011017e375c045849502ff0cc426f91b6817f004400280e920b500460088dac80db35fc6db86df0d461a6c3098dbb0be2320a011c8210f8a1f0c1fe40118ace339c2b3800501d6004436f80231bae363404583271ada24946d184db017e36a42478477188a01b42a689be817f00140758023002203a42b38dd7011636341938d6d1b46136c6a980e10d461a6c305848f0c3a01ae2d985048047001407191cd230a001407191d7002246b4003856701c21b7c353869b0046474c8ec8067124e037c1a983b10cb9008e2b380110dbe1a8c34d84db0c2647443e6401189be44cc00280eb0ace368437286e10e7a001c26f9133000a03ac0358da10776159c36f80e11bae022c46880df065e1f7a002c011096a125425a800509960044003864b06620fc41f9866f0cd60fd41cc867102fe008c14680bf21ae162c47d87d51b0d23ee02c8ff28b1736942678da682ff0cc4325800702fe008c6cb84cf21ae366225ac5670dbe12d46ba858a8fd70fdc5da458b800a162c8cb919d1b7d162e25a80050996001c2c58065234a0cbc01187eb1b7613346de47eb899619ac00385670dbe0eec46a87ea8b17001426580070dbe162c47d90531b7e45fc6dd48fb8ace00443f6c6e50dc21cf43efc6a70d360ec23acc19504291cf6207865c8b17162c25a80050996001c36f84d30e7a45046df473d800a134c26680110ace0eec8ce82b50dca1b7c3718dd1097e0c0c67b82d71539162e00284cb0022001c2c5832f18b6008c2668da48b1700446d080050ace001c37286df0d4e1a6c370858b1b4642dc2678da71f96150c20983b90cbb35bc677458b800a004426684d31b4a463c6d344b5800a132c25a91970b0a1354268919d0dbe23ea2c2c0070dbe45046ec44b5800a0044003817f1b2212d487d84cf229a366225ac4d3227628bc6cc417f89964572035d15d1b1900160088005092a0014003833107e6137c337828d000a0cc40088007236601ac185817f09be19ac33883f107ea192c042805921ae361c0e4858482ff46cc035830b000e001409ec33107e60e641f883f500b240ec3b888370f1e0d2c338812d89be19aa035c007000a004426f91152382366a002d1b30022159c04280590dbe05fc002915b1196030439b88390fbe01ac096813d19ce42fa09ec12d00d605fc042805923660044002915b1196030439b88390fbe1cd441b872b0ace04f46db91531b7a12fc8658cf0827b3564096d0c3000901ae0bf808500b246cc008800522b6232c060873710721df43ac832f00d604b426f866f0bfa3702096c32f00ca159c04280070dbe0eec46a8181001a0b0416b84df0cde037c2fe80f519f101ae197915b09be459a002c17f0ace021402c86df00d61f1c06087370e7220e441387df0eea04f40028d591b7635fc6db8ff71b7a432425a85ef083a166c6dc4005827a05fc042805900d61f1c060873710721f7c2b386df000a36ec6bf8ff71b7a04b42cd8db9083a12ba096c0c10e6e20e43ef85ef123640fa002c13d02fe021402c806b0f8e030439e87ef102e1cec40a87ed0022159c00386e10dc600146c58d831af2460403384db1b0e04b42c58589019214942d1865c800b04f40bf808500b201ac3e380c12366159c8218ac31b26035406e85ef000a1cd441b878f0dbe1a9c34d8c8b0c9a33a2002c08500b2030439a88370e3e40b46e7800500e611ec8d08476a08704f403591b30022159c00386e50dbe1b841998d95230e019c49380df01fe104c8668d509b27))))) (q (q (q (ReplayFast.packedGroup 6 0xec23e80eb00e61c7c41b87711532432205bc00505c602dc140915b1ab240e467480b70502456c6ac86df000e02fc67e90390b0e0a0c02c85651b9234ac6888d97006e056c043905d0182132c8cb917f1ba1159605b828122b6356436f8007017e33f481c858700b202242b280c109961cfc26784d122fe37622b2c00505c6456c37f80590e6a20dc38f85650c6a1cf468345658e6a20dc38f80590e7a3452140c283016e02fc00286df0f8e17f481c8281039607040088fcb1a310a0605f80b705061f1c2fe8cfd207236a405b87c7017e0a0c2fe808d207233f436f8007032600ac08185650e1e0a0426784d10b090a0689180890dbe02340038193020633f481c805901821cd439c8837104e1c7c3a58cf90e9e0a0487e8d1d0b163412140c08900b2030439c88270eea1cd441b878f0e560b4c00282e3068e193481f82810006088c1cd809b1a360bb4670474f80b234846848c5b1af51c3e36f808d000e064c08190391aee36722fec005000e352c6ac8d3b1a8a350c69b808909a217f40e580110a86345a2fec0eb011e0014171805901821cd439c8837104e1c7c3c787750bfa345c1cd8a6704f619341108d5a8bfb03ac0478005000e17f401582cf05a233fc16980c9216a0d0c0ab815f07ea428469945fd80ce023c00280590bfa43fc0378d35006600ec1178031084635022fec00700ce055c8ee4283816e02fc00282e30506456c6ac903919fa33a436f80070b0e45a46ac86df011a001c0c981032072115c39f800505c601642fe808901821ce4413874b0dfe1c3c31a8d711f623452387c0591a0e20846cc46ff990634c22fec0591b2e34ac6888dd1010e056c29391c68507001428090390506004426e8d48850702fc05b87c70a021b7c04680070326040c015903919fa15948a080b70f8e02fc280808d207233f436f8007032600ac081856508ae1cfc02c874f01821ce4413874b0dfe02dc05f87c70a0240e43a786df011a001c0c981030d4e1a6c1dc8cfd08ae1cfc14185fd22460b4c387474f8d4a1a6c22b85450d46184c0448dd51a56374486d852712191c3e22b869b0d46184c02c8d75206e17c45f783d314cd17f66d2917d1a4230ec044870e85071404046903919fa1b7c00381930056040c2b284570e7e016414188fb145e021c87c456581ba0b446774501800a34f205bc005000e137c2fe80b700ca0cbc8d28d43011a35b483040b78bfa137c05f85652072352405f84df0bfa15940469039000e418467e86df0326007c6eb832b0206458402c87d50b42149405b8d791a3a34146c2808702b604e43a688150e76344c06040b789be1b7c00387d50b3a02fc2fe8565011a40e467e8193003e00b48b080b70cca343c2808472816f137c36f80070faa168429280bf0bfa1594046903920c233f40c9801f1bae0cac081916100b217bc6dc90c9010e08a43bc80b70fde1d3c6898d2b073604fa689c6a70d360ee405f800505c61b9436f86e1095619747e584128fab02fc26f85fd0aca023481c800720c233f436f8193003e375c195916100b2344c6bc90fd1a3a34146c3808702b61f548184d13817e137c2fe8565011a40e4003906119fa1b7c0c9801f1bae0cac01691611b72343c7f98d131b453fce24684729a2708a404380590bde02dc86484cf0ef234b468987ef0736056c8544dd7800e35b66eb80de9a1f34a46b68d0e9baf1b946eb4db99a0e35b468f4565a2c2001400386df1a8a350c69b917f000a001c8ae8d3904520b8c0448d3b01d6016436f80111a8e42ac05b86650ce240d415d856517b517f626f80070dca1b7c2fe808d20c2064c00f8db9065e037c6ebc0ff01ea06e26dcc4df0bfa40e46a480bf19fa4584889832b050636a66c28da39a5634446b6c39b02b646626a4c005000e1b7c0e581c10022422c68c4cfd800e03a407590bb1bad0a0e21084cd0112458436f808d000e064c081903900b2030439a87370e7220dc41c88270e3e1c043a58775050633f437fcd1d1a0a1bfc7d84cfd8dbe02340038193020640e402c8229002600dc67e839b20750a0e81c8d071a3e0a0c6bc45fd89be00146a28d6d065e19bc2fe8d489adb02fc0028d3b000e1b7c8a080051a6e444c1958d3904521334044830f01d60164008903f153335242f786790cc9232e8a888cb1b190a0e0ad90b4817f001417180070dbe123c1418d3f1b6e02340c9802d017e18d44a1cdbd0fbf136425d40bf850602fc18f8d908507123c00387df0506456c190856715310a0e3ef8005000e1b7c4a1828301223fdc25d8d43005a064a141c943091e1f1c3ef800505c6001c02c86df0d4e1a6c6b6808d207241840c9856707720654081831f050616842928d9d1b4618d46c28d2b1a220e6c01b815b02761d1c41b8741024d368e81c8d971a3e072c6bb4d9d80b234c46ce8d8b03960e6c8238cf89b271ddc81d4283863e1b7c04680070326040c81c800505c601640088a2f1aee43ec6c28d2b1a2208a41cd815b16ba04dc15d874d152e20541a88777175e19341414d778dbe02340038193020640e400282e300b2022426886351af2341c68f815b073604dc3a688150e76030407480e31aa241e46754a2f800a004436f808d000e064c081903900b236746ec8cf9010e465c3a688150e7628bc0604d6d800a001c6a18d5900ce35da4a1c7df0dbe) (ReplayFast.packedGroup 6 0x1b42f8817717d500460bf8d3f0396004405e8d1682ff071c0e2902b1a4a02f62a182808067426c002817f091e1eec25d8565016e1a9c34d83b9077600cc6c28d2b07362d72019c3bb08ae1a9c34d83b9017a1b7c28080f9006615ac5eb86ff0c6a0e6c6c5413f99ce02562b690b30736361a019c3bb0dbe22d445b8b4f16ae12ac2b686ff0c6a12b40858d8b1bb2465411485a10a4a448409f874d0e96205441387090f021d6c00982c102f600cc04a82d3032a02bc67d4565800a02dc34d848f0d46184c25d87bb0d4e05fc1dc83bb0aca36146958dd521b60e6c5aa45658976123c3dd86a70d3605fc1dc83bb0a02159434d86a30c2635f42b3c39b1a5234c437f911c8acb2d5c31a82a71bb514060028ccb198646c466e44bb891e1eec353869b02fe0ee405e80050dbe33346c88d971af2347c02e810b07360adc22b832709ce1684292813f0e9a20543bb82a11ace088c13d43278dbe424c5c842b78dbe1a8c34d8d950c26246c2b58b8a82ff123c0bf87ba85070d4c06f418f86aa037a09ec3bb236a04f46ec417f891e363c0bf82a71b6237041dd91b51b6d05fe00286df0d461a6c6658cd319ae33741dd863517ae3f342a18613223a335209ec3bb0dbe15b45ed40bf8d461a6c6ca8613123633ca05ec0bd062a0c4c6bf40bd8f9a364205bccd3054e3702003c56d1b65001600380b702fe02f419683f107e60fd41cc83a7000a02fc8348703027a138c2b340bf800a02f405b8007064d001605b8941017a02dc0028433000e1404046832d00ca41841f886e10dca0fcc20b820b01be13ac1d3817f1a4207346d340058a0202dc05e8007065a0fcc1d3839907e20fd48ad90690ace001409e84eb1b6d02f605b80070dbe02f404880bf2072064c01684bb01ba138c1f883f30cbe0fd41cc813c817f063c05ec0bd017e02dc1418494800b05fc00282e3220a18d48834283816e001c81c80bf0c960cc41f883f30cbe0fd41cc90d7027b1b7c04680070326040c8308195207205fc09e8dc5039a357a09ecd19038634b205ec0bf02fe02cc05e80b7000a001c02c8d371a7604f4047904106520b4416983f107e6088483b413d800a05fc05980bd016e001c6ac813d1a710a06275919082ff02dc003817f05060a0415b83278b0e10ca15bc0b702fe0a0c1408007065a0fcc1d3839907e20fd48ad80910dbe41a428090610326162c2b38195020613946b783171b6d0a0e05b80070b0a46f467e428182fe024400386df017e0a040c9802d0976037426584e5123e1592140c17f031f02fc05b80051a6e34ec1868281092905fe05b800505c6001c36f828322b60cb41f883f307ea0e641d3817f1ba616140469061032633f40ca810320d2123c6b786351b6d05fe05b8283000e0cb41f983a707e2456c37286e1064e17f40469061031e10cc20b820b02fd063e36f85fd011a001c0c9810320c2065405b83f307320fc41fa800505c601a43729069031e45146b781b9057a0adc05689688bfb00146ac8d390616123c69d4327816e0a0c003832d07e2019402c86e50dbe1b84280808d20c2064c081858b082e082c06f84cb0bfa03040438089064d17f605b8007065a0fcc1cc80590e72209c3a585fd1a1604da2fec0052259162e36f808d000e064c0819061032a02dc19683f3074e0e641f883f522b6019402c90690ace063c6b780cb0996021c83180c11a0200dc82e4283816e1a9c34d82830b0a40e467e83b522f5161607580e9016e001489f8d32850702dc00386a70d360a0c18483f30a0240e41da4283817e02dc24a858509961b7c141808d000e064c00f9061016e0cc46b64585816e0a0c88b85658dbe02340038193020600ac8308195207202dc02c83f107e6197c16883f50732063c6b7808701821cd439c8837104e1d8c3a581f5026e3462141c0bf016e001469d8d451a6e0a0c26784d121ae351a141c0051a8a022405b800700b2030483f87391ab234e441383310eea423c1f940bf816e001400386a70d360c8c1f99021076902de00280070dbe02dc69f808d032600b44a18005016e44bc69f86df1a1a056c05f8cfd22320b8c04482831afe456c6c888cb0c6a36dc2b291ab039a06fc8e18dbe8acb132c26691a51b750a0e0448005016e44bc69f80071a1a056c8308195017e33f488c90b50e4220e43968283037e355c83c809919e10a0e05f80b71b4200148978d3f0dbe023400381931a1a056c67e90b50e3e20dc3a38735061a02240818059018204e426584cf0a4a16846df40b7817e001400386df016e0a0c032915b1196161c2c286df1fee024400280070b1615946a1458b8dbe0244003858b0aca001400380590dbe34ec68b909b1a9603ac26a80c10e72209c3e884d9237610642128d4108fa119429285270b42351a2c5c005000e016481c8d3b2136352c07584d501821cd439c8837104e1c7c3e884d9237600b420c84251a8200ec23e8bc88b0f0194272832f1a4d0a0e36f80b7000a001c14185858022138c2d0853b1a910a0e05f91610dbe02dc7fb84a9000a0a0c85b8d431b0603ac81c8d0e850702fc05b86df0122001c1418565832600b43ef4283a2c20a04254800500b2352c69d8d372092135407584d9237610946a0847d23b6427c005827c85031b7c7fb8005000e016427280b9237600b421290231a8234ec6a18d371a72)) (q (ReplayFast.packedGroup 6 0x7e600286e50dc2334c66784eb061e104c0fc44eb81120744830819520f240e400286df199e330c8778cbf19820c3c02d81cb007a13ac04b872d10721cdc06084cf1f963362275c00505a60b5c8918ccc864f456c02f88ef1a520c9c37f41f9811240e40028ccf21c6330c663805b03960fdc660810502b213ac0ee8cd9099e030439a8739106e209c3b1874b03f204dc09c83990b061972275c0052072330c02d80890dbe41840ca81f50ece1da441388150e961cec09c80c10a4a132c26785a119b1123e0828159026d00ce0028033053633421f0c08d03ba0b020f2c043002500ce0038033011a1b7c0e8819300323f8405b413d827a348a05bc00519a100ce00280b7000e023437286df0066440c18f82d1005644d2019c00720721a9c34d83b900660a9c351848f0c161f1c07c83e102ae36c481c817105c61b9435286ff027a35f40f281b9098a148a0f2c1cb207202f404686df0322457c016874d1f9220546c981e487c309f41a4c0611fbd09f604686e50dbe44da0f2c8fb1b2904f61cd8d7c817b016c02e8d1c806705c417180051996335c663805d063202240e0848f19ba134431a8ccd2246455c88182d3199232fc0728011807e00ca003cd3d1b5a0044003915b0dca1b8c05e813d03ca0a5c17f8db1210e0eec36f8d9f1b6615b454e82d51ad50796008800722b61b7c7e5827c827b430c00340bd9ac2001a036c1d301bd00466d686e10dca02f4209800722b600446d28d5d1b2e0fdc1f040118dca001c05e915b0dc2104c008806d027a079407d86e3052e0bfc1a444bb828204620f2c3bb22b60a5c8da86e50dc60c0c6d58d6321c2169209ed15b053e366a036c007017a1b8437284130022071c8ad88cb21361b8c197832709be19ac337867100da04f41dd828d052e197417f84eb0a0212ec0f285651aa6039c672456581da03946764501899a12ac8d444eb80be36ba25dc0fb0dca0d260d98bec83cb030439a88370e5607946a98d6919da066401f82d9012d07968709034827b36346a891651b2a03b402f910c80db0cbc26f866b0ce219bc07d8327038e1b84372841322b6232c84d806500da024c04580df03ca0a3432e856d1b02357c6e591a707ee03b402f834905a62fb427c90c68023456c0028ccf002204f419784eb0cd619e466d40bd800e00142808007000a12ec05e80070536456c00286df19ba333431a83bb205102f60038321017a13ac335867b0536150e0028cda817b001c00280bd0a030a6c66940bd800e001405e84bb8536335a05ec007053602f222bd101058d0c9e27491a4800f001c69e42b7809a3f1a003cdad000e36c213ec005199a3f346734007800e15ac3f6417f80ba09f209fc08f0dca1b8c83782cc827b001466e8ccd198e18d41dd91a2817f16cc10b40958e760302036c6e50dc60c0c0da806d0776025405f856d1abe370c67b40bf8dbe2ed454e83f705ae339204ac6df1aa633b46d381990ada288a036c6df1b1a33ac6a88d9903320fdc2b68a308023001436f8ccd199e331c7e683bb0fd5001e0028011019a03640dd80071a7e35146628d370112017418c848f0f76352c8ab9103059a0b442688d3519c60b4c00d803f006603947f08d32800f02546d8848f0f8e01b400880d9019a1a8c34d813d03ae001c8ab910305a200bc0bf8085000a332c66e8cc7199232fc02e84d1007e039486e40078d4e1a6c00383b9091e02fc1538d9b077646d46ed413d8d4e1a6c00383b9091e01b422b801101b20334351813d05a200bc09f817f854e182c7e4413f800a1b7c6658cc31f9a0e6c5c8413d82fe0eec09f813c82ff35e468f839b064d04f636f8b57169e18d485640bd800a1b947e68cd9198e339c6669103036a1edc65f406d80da025600280b680db1a6c00880db23221a8c30986a700da36146ea90db0a02036c8c88dd521b61a6c35186130dca1b7c0e98d73190e0eec0ba8d9714d2440c0da406d8022036c8c887c70d361a8c309873f219e02140dd80d9019a1b943538007077201b40eb8db7012a0ad48ab9103059a0b440da82d3044204f40bf8d831a3a353c8eb8d650842042c0cc803f01ca004c05e809682ff0e6c6948d1919c217c4072903e827b001409e8ccb054e362209ec17f027a0a9c874417f8dbe2d545c58175143104f60028cd5197e331c2f881991431025634d86a30c2602fc15b82a709763622036c6a70d36001c1dc801101b6464406c80cd027a05fc03682a7012a0b32003c69b00221b9435386e103a607841d88411000e1972280c3b9158512ee1cd85670776347a15bc2b7077646ba05fc005199a0eec280406d817e3662008cd3d000a02dc008808f063e0b44010806d02ef040426d80de80db0044047831f05a2008416086a70d3601b41dc848f0d46184c0bb8d851a56375486d88d082ef0044047831f05a20084166848f09761a6c153806d0d4e0ee404ac543012a05da2a1c69b0d46184c6c486a50d36151436f856b17162dec8748d711b9d12ee160817e80db0044047831f05a2008403682c182020a0626e80de80db123c008808f063e0b44036817f8d361a8c30980050dbe332c66e8cd51f9a47420bbc3570cb902f6853872e80db00ac01086a70d360ec40b5814c8067434c04d40118d461a6c01980110f76071c0e2902b1b7a35fc6c88db71a4a150c31a86131b76) (ReplayFast.packedGroup 6 0x119602f846488d3017c234427f80ba09fa09cc05b027104ee02d813a826f016c09b44af811212ba04cc08301310276041809c858f021c163478b905e1fea3c3c83b0f0d1d8641d87608e0b209c382476d904e1db23a2c8270e891e0e41b90328dfb20dc37e477d906e20423bdc8370fb91de63e287c28eeb1f143d047718f8a1e323b7c7f50fe51dae3fa87da8ed3207c4064763903e20123afc81f0fb11d7640f87fc8d3320f434c4759907a201a3abc83d10051d3e3dc87f08e9b1fbc40b474b8fde1dba3a3c8150ed11c0641c87008e8720e43e4471190721daa34cc8230d3115fe3f4857e80271c44009470d8e1a004a384c70900251c1638280128e031c0400946fd8dfa004a231c0e900b2118a259c05d09651cfe085805b20f51cf60478ff88593023c164473b80ce3f1239bc0ff1fa10a4e032829285a3023c16842cb811e0b2a166c08f05990b3e04782ce8ae71b7c2b945758dbe15d22bbc6df0aed15c636f857088e7019c239414d80c605320a9c06302a5055603181548103018404040af811602ba0a8c06302a1053e031814e831b02340c6418b811a062a0c8c08d032111d6033847488ef019c23b447180ce11c239ac42b1fc5126602684988e4701947d54713800a3362381c00519a9197e0028cc68b0b131c37645658662443a05ec0bd1f0513ae3bd82c283cb03b4083815f032e00dc39d40c18c8a1bb205ec0bd0aca1c0c7b9830f018207947768e311de63b9404182d7045216120f2c1e50e6a3d7a231d15500dd0796042830f1e7a37f47838e43077603ac0cc803505ae13aa060cf5f03a60c3c0318087018239bc7768def1c6200dc02e822901d60b5c161877f0efa1e0c41388390fde1c8c3ba87910e661c3c81d8343012e055c08d83db029a00b432f40c1810e074c1878063038e0eec0f28229058e1dfc41380c1029a055c38940c1861e021c1dd8229058e1df441c87370efe209c3ba87230e0a01740e3802d020607e416280eb0182432426585ef0e7a067401b801300e6118c23d84731cb91cf62f784cb1c3600d4009807308c611ec2398ea0858b37a40ce8de483cb021c7218e8305ae041c0ce82c503ca05ea381cf730e063d7a39dd0b50e4220e43a181268e73207c3c547038aca02f43818f4b1df21cd60318e91061e021c11483bb058e1df441c87370efe209c3ba87230e0a071c02e810703f2065c6f980eb006e0304864801300e6132c2f7841908b611ec2398f208e07021c1878565017a3d2c114870302ae1c4c413877f058e1cb61dd8ef88e271c8c7058e910e1f03ac85a47038452074c1878063029a006408185fd1df11bfe26385b68cbf08a402e80870efe1df441388390e0a1c8c3ba8737002601cc86480c108b611ec2f784cb08e63c022fec0f1011607e40ca80af042e0c9c10a45a58df23fba2b2cf73017a3d2c2b28f5e8b0f192417f4565861e021c11485650b0e16947188ee505ae1616161877d10721e442c245a584520c3c7268f1501ce0b5c0cc808707760b1c3c187ef0e6607e400080968b0b0c3c2c245879df208a4043830f07760b1c2c381f9020e3a422c3c0ef032a2fb4169877d10721e441878f150b0b03b41fb83428acb08a4043830f00c603dc0e98167029a040c2b285851c6239bc07382d7007a0b0c3be878310721fbc3c887330686025c1fa87588b0b08a418781f91c9a0674748456785ae0b5471f456580c6059c0e9814d020608a41878565032a3be40fcc087038e0eec0fc817a8acb03dc7ee8fd517da1be4280c3c5081d13ae38982c4864f1be41e28fba817b3e0c05e8ef51e863d6c7608085038e0eec18c822907360c9c16340bd9e963d7c77c8229010e0c3c1dd82c70efe209c3ba805d061e02f481d44ad8b5e3f62255c57903ed11e62d98218882b02140ca817b020e398a206c1d70b5a085a193c77d10721ecc1f2427d80ce11e20fcc2c703cb337c3ae4193863201740e3912720761dd441387b4827b1054374840c817b3d2c019c39b1d91004641b8756800f36c46d680070066004427586df011a07440c980191fc100466d68007006602dc04481710d4e1a6c81c83b305c61b84372840f0cba12ac008915b052e232c05e88cb1b3e35540e5805b01da0fdc84c9036817b022481c8d191a4214041fb83268023001c0b886a70d3640e41d982e30dc200cc372840f0cba12ac05b8089011a02f409e916100220a940f280d9037607e46cf8d5520da03b41fb903701822d2439c82bb104e341c3a5848e83f340e468c8d2101da46220f2c27d011a1b9436f86a70d461b8c8308193005606e41c880ad04e613142f2413f8106039c16d803f012d004637086e5082640e405e86a70d360ee40fc808902e20b8c8b0865d095612b4280858701b2031c0088d4f1a9a0e6c3af919b0ef21fbc3868d01020a0792008c1cb22c240e405e80110ace03b41fb80c1206e1cd4169883722462fb43b181950b0900462b2813f00220fdc8709036802333b46b48d8d05b200422c3d039017a4584280808d0dbe064c08185871a9e3534680839b0446010c2d0c27b0b17004c89c87788b0f41840ca81cb22c240e405e856701da0fdc06090370e6a0b4c41b91230ec616160fa81591a060b546834567817a35ec6848d6922fa088c82b848e8a0340e468c8d211a36070407683f7206e0b4c16a91231a3d))) (q (q (ReplayFast.packedGroup 6 0x13d601d847d08ce12d4038445b8cfe115e26f866887bf164c17bc5170ae10b1e0ec81110315045e32484c8813b045c0c5407783960e6c09b40338a2e16342b840039ebe000c04e8f4b00ee03843f780e901c63c5477c800502ae0f7c72681d3058e3e0c01990a0858f022c0e98323080605cc10a821d09ea06bc1b482f70b6d01de03b87ef058e000a217c1e30b3d10562888576858f3a440af8f1480ef3be404e87ef1e9601dc00140b18ba21aba03bc3df03a6419c1ef81d3085e03f40028313045201740ab8f830776071c05882c709961e04846803308ae105403b4033845200cc03b445781fa055c06c90a087bf10bc764403384520c4c1dd82c70f02462c0e383f507be0e640198e9103a6053408380190bf910be0ad8e90882b022c10a80df00c6105220fc2f50dd91066217842d0d5d05de1e5838e8163021c18a83bb08ad000e7af8ef900061fbc0718e4d00061fbc7a5809d016203a478a8e91064607540458177016a100c20f871f006e01d47c9847d098a3e2a058c0030fde02c405a8f4b1d22041c01b84191f05102620584090dd91066114805d07760b1c3bf90c121ea1c1403a8947083211ec22d85ef1f26205e26d8472902b123423b4567888e0202276c58303ed000e0018f5e88bf088c87f904f04f50ede1bc838e80073d2c04e87ef00063be41db81bd03760c8c276845f1c7600d4037871f20ea371c259445f89da0edc0dd83230626100c22f44ed876e41a404581c9037a20547918063058112ae245847288bf107c38f8566876f41a478a84ab1d2105ce03181df01bd000e0018ef880ef0edc72640038fde3d2c00181c7062608a474c8107006e01bc38f872121da41341638173024d000e7a587ef062608a40018077058e0eec72a803500de1c8483888171d3101de189808700ba1dfc56290c121ea458c0378077128e132c01d803508f6117c2f78e5b09da3972001c09d1e961fbc0018f828957041c01b81970955000e1898229010e01741dd8003058e06543bf8ac505e6430487a916321fe01bc03b8947099600ec23d845f0bde3cd42768f36902f067404c43b7876e3a423f7c09d0fde382a40ac1bd038a3aaa408c72b01311fbe1538f9c80db018c036468b806a1fba342c68b0d0a1bb2406c0e3006a01ba0bdc5af0435003634485048007003438f806f0002000c0fc400d87760c5400890ed02f60034163417b8776071c0bd42c18646078c16048078c821bb205ec1e30179201620d8464813b02747b9456583be018c2b247fb83ee02648388764813b02747af4733806a066423142c587560e9435740bd86623f6a04ecef91e9608a418680bd05ae0b0c8bc873301ce0b140cc809c817b3be472682c51e9602f43fd8e0a9007437c0fb47fb83ca3a4205ec0ef01791fc6008817c8fdf1f3403747df86de0ef23e8c4db08e11db61c387990f7a0fe2396c1391fd21c22343c68101e21cb2340c6870d021bb2275c0c9018e0fc21a4c71f0e1d0bee17d82f90dd90c063c19064817b0b1407681e71e9608a405e84eb0692055c0b583011d910d2602483488e7f07dc3ee8766860341f439f42c586020b147a580eb04520c2c72682d7058645e439987a08b8707541f8456780de00d4726441f845241d413d83eb87320faa180cf15058a3d2c05e830102ae03c40ea80eb000a0f447488107083e3cbc85087fb080e161227bcfe504e513b6211847286030c0402780f104520c2c74881070e1e00dc38f872121da413416182d3015e065409343019e5e03ac18582d50fbd0b167a58301100608a418582c50fe20c2c2b38e4d0fa23cba180cf150fde382c07880bd03aa022c0ab80610092020418087fb09d90c06078815700920c0220fc22900ba0c2c04382d50fb6010c3c682c30efe1db487a870504a6094413d85c306da1aec1fd87bd0ff2209420f85d689db13dc26384ed043a037c20391170dd9200e0738e4c8603020425282aa858b379416b82c322f21ccc6f282c51bd200f404b42fd86021bac17e44eb810e0fd427582d322120f1c0d947ef8fde382a3fec33107e11fee02780f105f21fce0d780ae8fdf1fbc16a87f28feb00ac089839104e51fce79787f1854a3e7239fc4b320aa1cfa3f7cf4b04520c2c161877f0e8a1fbc74881071f3a1fc41528f2e8fe3010c09347ef833e3a423f6c3f507d51fae860806e8fd306f40cb803708c512ae037871f0e4a00443a384ab02f91f7e11280390586414403747dd8e8a049a3edc08705aa089427547d981fe085a3e8c03f044a0b0c8bc87330fa1109e21484270d5d1f560e48782876f06741db47c581ce00fc16d87c48fa3068404b47cd8e421f2683880988e5b1bfc28243b7820e07e205ecf4b000e02f41cc872d1ef23bd47ad8315077608a4163877f21ea09ea1d7c3af0d420eda396c72d1ebd1f1e86884668e5b3d2c1868007017a0e6411484b30ee62b14163872d1f050026044800889d70c2c27547c5810642923e1c05d207d1c7635b871c8f7706fc84841f9862a07e23dcc08722951ede187919e891f06fc247417780ce05da3dac1bf1b991e8604190808f1b0c4c84b407380b201ca037c05900dd01d602c807480e30164038417b810a05ea13dc05d04f5026e041809a813f020c04f42c3810e0b0a0bec08502f90606042818088cf017c23340978106025a258c0890961) (ReplayFast.packedGroup 6 0x357e2dd85d69a2b345436a4d5d8496177a666cccd0131356e03080631bd607140df8ded1be206ac10f467b86360c34708867b1c05356631f85e49aaf0f141af84169a83018c0308d409aab1b0c4324d538c8e1bb23b6c36d0ed913d620d84f49a6b1dd45c5471381ae034c69a87129a8334ec6a08de700c601846a8c1591bd535060318d3b00c237c269dcd3b02ba057c7304d3b9cea056c7544ccf999e05f2389c0610e26156c69d815701ae031403185051a921bbc3768d4f1a8234fc7654d4f81a603146a6c21d078e085a6a4c0d7018a19042824d4781a6031410e8217078e035c34085049a8301847064d3f82b6057473d4d3d9c1a3b2c0ad8e929a77157c4294d358a96167a5e4c3cd179134ce3cc83889a63171c30748bd81ae031445e4d2d861a1f0a695c1c5038e402a694d00907f5349e35486ad047d348e0ec8d218a7e05ac0a74d1d844603be18d817e80930124077808088e713a423947e5865a46fa3a6c4b10cb61d343f24d17839e0c741f24d0980b6073489843df896e0f7a681c1f3041b083436a4cff8eb21e5a012c063029e009406f492d90561fe42eb49218a1e1b2435749118b7a175a483c1d51991185e2e38616920b0df41ca48d7879a1924056830291ab3e44708847d1f31222e6fd8f4708fa3d22442cf391e9618d47a8487d8d7e219637986dc90c716f42ec87758eea200242ac85500052166045808f0c8e09bc18248558116023c1ab826105f9211613083968007000c42a88d71a02218c2bd884490ab15e4422c41511a91a0e7b18e5105ae3dda001c0030aae000c42c8cff1a0215ec43d400390b2000c49684150af2248230bc6170bc915d616d8e44800721540018575078e0344066808b011e023420a854b036a222c2cc8e4f1df63d841dd82d71f0a100c7ba45758006215420a854b10ca0344066808d120a16646844003812202342c0857510aa1a0c488887d0de62214048808d011e000c2b680cd018602342a5855f120e219468b884492230334061808f011a21f42a5855f1116241c4328845042e0aec0ba81ed1db921f62a589048d070f1c379885512221b7468186ed10fa033c066868307e6103a488c6c1122121f606880c30c62141242ac8550b02347443bc091011a15d242ac87d10aa21da399c1bd0e6521561e385250de6055406880cf019a0fcc2cf8411040e2152442c0cf004e0a4c4428d1f8d7e1b7242ac08f011a3bec7c283bb10aa04cc75d487d8a4a0344066808d082a166468e8efb124e05d443e4d1d924e160c4994d0982ea3bea45ec6790a09221606780270c3e0a4a43bcd0910ee340442f81751a3a221243bc4151179216642c8d1910ee217c20a88bd02ea3476047808d1dde0aec46248779a06216468e8d190d6e105443b8d210af6244c37c86ed0786105445480910116132421a844f1a3e245a690c8591a3221dc2bd8d1d082a244c2d986eb0dce033c06683f3082121de20a88670122023c046887705763bbc2b58f5e9a3f092c66e42118422105a68ec57d082a346468dc57910cd3466045808d078e06da447c2690bcd223673a8e690332385242cc415111a15ec2bc88591a02223a68bc21703da3b7a68ac82b0f323fc2689c5d91a231d743ce4d0f878a022c047835f19f934361b681210711342e045808d036d34061e3808b011a3402684c8c1082a15e445e479b8f3644aa683c82b0f3244aa682c5bd0bb123f615d808f11fa34140cc819d1ce5341647e808b011e384c0cb8e329a07033c066809107e6001a680c20f036927be35e89ee99ff248420ac091011a1052679c3c919e533f6321830291fb022c047808d1c523b740d18e66919b23341e988fc99e709841824cf1811602346788cf28e371adc38d4cf199e239dc0ce8e3699e733cc770471b873e1b4c38d883499f715ec2bc886899f3145c2bb4cf7811602340da4155804a03340a6854d02a92dee1e28b7a99e739ac0d18e2c99e3065c0cc8e16847b08ec11e86ae99df16b42cf4ced80ba088c37e44ab884612aa674c10b198d339e04484cf0f0533960ea80de99c7394401e8e9499c3012c0404cdf8b7a3efa66ec5df19b73ef43684cd98b7a177266bc717106133561068fb499a716ec2e08b9e99a315b425746078c0e0a4a667d08d0e620262666c7dd0e5d332e3f5872e812f453c04b458d81c600d42c6819501313326047832901bd331e02d91c6998b014c0184cc381ee05b40404cc18b9a1b1c3574cbf883a106c7be4c838616089416a82c298b7139c23b4c3b86f22fb61e58390979302b40dc4bb586460fca5c5c5bb0bb12dee1ab841696bb1bcc3764b558a2e15ca561c6ef100d2a7637786ec8eeb1dd41c34a998a22148a417c083010e20ba312c6250bc9299e2888a2f889e148a4b4c6c90a89250e36483b2923f1bdc1b2868c92371bd4376490d86f20e4a47dc3c30721234622785ea9197083c20848b78dee0d9420b48b586520fc241ec82b0da520ee37b86ec907310d42eb48378b96172401847bf8a2215c231dc089010e18ea106c7bf07f507fe10681ff01bd20be19e82de904f1dc4170482386de0f02410c22f0595207e04480870bf91fbe416880a8f030d5c2074669905a1b4a2fec5bd0c7916de19491248b27022426887828147028c1e380df011606d2244c423091211c22c6c0ff02f50a060eb80ff0501)) (q (ReplayFast.packedGroup 6 0x5407480e303ca11f423d80d7018a1a24282801f098a210200fc5b31c690056000803700de0794000803701aa019c032806300ae00843909071002a35e47a78ecd020a12f42628f9d1ca2108404d822905a60b2c7b1401587d6007c39090710e3e1df4000803703ca11ec06b80d5018a01940318021098a00547598e250b66141445e84bd0ce21a24767809b1d923af426a85f10622196c31a82d305963ae200ac47b0e42413403080b701ae03142d985050d121a040008105006e019403080150042113c0938129032a0e0c10f83c508bf09cc15444599f423e6c31a8f60803f0184000806302de11ec390907103ca11f401b84c3003e131422f84590b021c4c427884b0ac1117e7548d9d1c49007e392874700c202dc00080630b4616c42d486ed08b23aa476581c303ee068c0cb8e25003e3a9222cc0610002018c0b7883f0e3e42540f2810508b23c5c22ec1cd0a4e04e222cc001020a1c7c84a8721006e079403280570f6a123c0df84590a4e11743808f4d04ee1e0a1f5c71f212a079423e800100c63b1408283eb0b6624a478885270f690fae0f2847d00ca3d1c39387950e3e41d423d80d701aa031403380610042141445e86710d1223547b785f106220d1c4a382d305963d720f2c00108f6035c06980c500ce019403180610e061d3401b81e51e923b1c0ad83eb1af216cc28288bd0ce21a247cc8f71062203ac38787210e4e41c43ca834b07ea086c0ca8681013206bc72543eb80ce3e5c000806300ce3b1c3a6815b03ca00dc23d806300ce3b1c06b80d3018a015c2d984c50a0a22f472584bd0ce21a247cc808301c63e4c0378f710622134438f87210e4e1e0c8388795039a0d2c7ca83f50b190d2619e83fc83cb019c0f28f12861b06fc23142f98d6a1f9c29441f5837e03a4401401f81a6007c0d6818a83cb019c03181e5037e3b1a0f2c74d000211ec06b80c50ece14140f281f505f2019c03087030d021a140af80371cbe3dfc6ce914f0e1d0be606b80c508f614146a484bf00ce018438186ed0d021a1433e8fa70636057c074806700ae3e947bf8593069107d606b80c508f6141403380610e0601943408f5483cb11ec06b80c50ece14143a6800100ce01940f281f51e921a24338815f01d200dc06a80d300ce018c02b806f0e3e1c84393909520e21e546ce8e271c92123c3db830d06960e643f68e5283eb07943a6800102be03a401b80671cbe332c6ce41e581ae031423d87670a0a1d34000815f01d200dc03380d500c6005401084c5097e3684037871f0e421c94393904d0e8e1e540fa81e505f202bc1e582cb04e6189c1f58ed3020a049a1f5c03700ce019403180571eaa3b647d28f69020a367a0f2c0e900ce035402b802103ca0d6c33f868905961eec1f58fa70b263e921f5c31b06263daa0f2c67101d200dc033806500c2015c156867907d607947a98f570622164a0f2c0e901aa031400a8021061a0d1c16980af035a0b2c0f243eb80ce3df404487ea83cb0fd40af80e900ce0fdc186834707d6079477343eb861a0354069806705aa117c1f58f648f77019c03280631d6a3d4c79d8f271eae022418b84d10f751fae033806500c63d0475f8f7b1e5a041465f8cec8ecf1d34000815f01d200dc6d187eb0ecd368e2d1874d0002057c07480d300ce007c0fb81951b46062c6ba4da58b621bb26d1c4c5097e368403380610e0616126d0c0c5032a0054057819702be03a401b80d300ce01940318057003e0bbc17c818b1e023b9c7788eff1dd63a9c20e90ff020a08a43904d9f883a08a26cec1a31b3908a604382290e01367607280988e8b1d143ad4d9b81a6007c0d5818a9b3310d454c47fb83461fea666c03d01ca33326cbc44f0bca365635485229b2715846c8c50f0a45363e03080671c12018c6f5852709a6035c06a87d708d217bc2f88d8f1c2116162d885849b1f19e4336480382ba200c0374d8d8b6635226c5c5c70bc9351e41886d4908316cc788468b85763eb2006c583121d000603080b708f61a2c06b80c500ce01940318de71d1e398474084d3039a149c74a80011cea16cc2828d470d12055c2a688411d1100060328e8100c639840308de701ae031402b81e702ba05bc41f88430002151c0068e889083134c02b81cd0a4e2104000c0eb061a1e0c663871f000201ba6c4cd110bbd361e18989469b0b190c3764d838d6e1c1e38390049acf16a47064d3f900643fa494c5a91f191d3603380611c111a2e34580671d1d1a2e74a874d08f61a2c06b80c500ca141445e8e971d0217c430e89288d17360c23e85a900c6399474f85b31cf634fc25e868b1ce2359c29085708d1703a42628e1d03321a2a6c1c0611bcd3606367869910511d3603085a30e9a379a427c6d5109d35fe2e385e69af71dac41948798afa21e26a7cd4f10760872308c79907151836308869d0c191d3623d80d701aa0314033806500423a3c740850508fa19c47468e95097a22f47488e97099a108418d85f10e9a18d41688e869af33e3c23e8f969aef1a0434282b0999b068c6664d759aea3b8c0ce8e389aeb068c0cb8e2e9ae716f44964d718e2615826b7c5bd1adb24b436a484b90561fe4425484d8a1e28ba425c50f0a46113c42585d70b7a2132696c2231a5935a621084ae99d307146744d6781a6007c1f74d6587aa0ef26b1c799070d) (q (ReplayFast.packedGroup 6 0x219643286d49c7f19042644d818d6e3602432cfbd1a09186e35f861b10c938ee05481b89c5b092c7164e398ed61ffa71bc33d1c0d38ce2de86389c630db4717c24b10c5008e01186768ea715e4587474f8f321d4a009c74f002538b61b68d349c4f106413e47c18e2e1f02712c11502a1387619e8674903318a443247578eae2062312c63f0c49386e143860e9c2f0894382877f228d384e31f85ec9c0f07cc1fe4dfd89c6167a6fcc0c301a214126f9c6b70d662ea26f7c14f075d37a62e0864d0c71379635b86b515d5376e5988583165533de06180cd043a33da6ecc6b70d6a2d82078c1b3036e03c410e4cef99de13226ebc0f50a09375618f82ca9ba71ad435b8b7c9ba31b1c14685c70c32182a6e7c5070a4522f636388bc9b9b0db488d4dcb8c1e182c27484708c2f191430b4dc9852e18326e3c645089e20fa6e2c61f0db921f630f887c9b87025456e4dc182420e2a691c6b717591db619e824b0ed931e6691838a949b31e42be8a4c98f331e42bd8a569b7f2a4c68689729b7b2e7c68689ce9b7715f450d4db994da36de2be8c9c98ff15f45054c7b8d8e173c3574a5998fe15e464a4a4f949e31ec2bd8a58949f15e42be8a4e9b632cc4597c579166d2cb65978579166528065008a030af62cb2500c5790afa28025c4cb930af22e22519c57914a128c6518857914651e2e3c585dd9b4617726d6c5cb04b2179a6d5c6c50d5d36a614385cf047d368e21a85229b4327ec2be8b109a5b03b46964d9f8a22367602985229b3718b41b282aa8e2b1c543684cdb99b624421b3c33506cd363e10381b8949b15e45264d8186da36026c6ca97157e04cc4ba4d8b88c21b4c41887630be536162dd86b31f7d1aee1b686bb0d3135e61b2840e9aef1b1c1da4d71849635166a28fb49acf1bbc6b3436783ce0ff20c7c367031d25fe0f781eb12fd359e361900e9ab7092c6abc36d070d182632586089a930db46a44d4f866a0bfa6a5c4310ba1352612083869a8b0db480f4d4389b214126a0cff107120db45a94d3983de07ac4e04d378daa20ac3cc8ff107120db45ab46118c221b4a691d0170da933be26c91b88deb024437a80308fcf1f9c51a4ced83de257a665c4510a4532fe1e28b5c928f0f4c66a492d80022402494c02b005a0b4406e91b89097036406d884a91b3076c1f848d582e2208a45ec28d076121668ac86d290af1d6440c484f8b821acc6c0484b85a200bc8dc46178892185a421c1d902220632420c0ff0a0920b680f86d49017202c41686d4907f18546c546118c2220aa413c51b0d5d204606c821c901f208c803912a900711842f947fb8c32179a3f9c1d101bd1fb631385e68fd709942f647e9a2ea0c1a3f3c1ed13451f960f989548f77074410d435986b20c1a3dcc6b715ed015e0728056807f00fc87347b782be1fa23dac3150f711e8607687b68efb00f46ce47678dee355a3a6c1df0fc91cf60888d228c0f0cbc303467b81c61e8205cc0850dbe02246a28ff71a86021c69c915b1a6e02e46a586a30d3619ea393c6df032200b482f80db2372076c00347138792216232dc083010e21d442b865b10d91c3e02782728deb1094291468791b219f60428087104519ee2f886131289199e27385370911199612582e08cb7207c1258827101d167607887f28b331aac30745938cee335c36a458d8d5a0ed2294c1e30b39127e35c86b5196d123e629864d18a9025e01a809688e705ac251804888c7088c18c827a87d714442b942e58d5e109c13bc5cf006108d621187d0845317ec239421f81f6129404041e5846a1cf204bc0e3012e01ba094c3cd0dea3612077c22d0525035633280dd0ccd031638887728137013424f8080812b1acc2dd892d0da101de2f880ee80cf15cc8dc4057807a1fea010d04502fd007e2b18598802b0c443c1400180c200046a08157016e11ec06b80d3018a36342d98d4f0a0900060308063002a01946fd81e50042383c703841b00021d447f487d7003e05bc6f8883f00ae16a46c78e0c80af01840318deb037e079470780651bf611ec06b80c500ce015c28288bd0cf61a2446a8e0309aa03b404a401f83ca0184703841b1c1e018c6f580651bf611ec06b80d300ce16cc45e88d509aa17c41f5846880030794030806700420054707847b003e16cc45e88d509aa035c06285050d12380c0328dfb0cf6018c6f58001020a01dc7028e07008a02dc06980570136378c04180e70d0210046ad821b0f060654408401f80c200540f2800100c637ac082847b02de37c40df81390a4a149c00f8d708137035c2d98687035e100410f40218002018403180151bd604140328dfb016e079423d80d7018a015c2628de3007a12f470584cd084204a428282771be200843a48463038a37b46cd8d768043020c03280611bf6035402b802120e21c0411482231c0237e416582d305ca026c0738e0288c700540308057000201946fd80631bd613146f181e5097a382c266842104ee37c408280d701a604e41f5c5250a4e33bc7064277807a020c08281bf1b3a0394397872b21461c143c18277026d04a60008061002a13146f1803d00c637ac08285b31be2007c0df8d9d0a4a1cbc8518138803f018403180151bd607940b788430a4e359a00ac067002a038c00f8d79098a394200fc01501d6038c0f2847d003e3dbc2628e46803f) (ReplayFast.packedGroup 6 0xa341ad861d055542061308f9a953b190c54e507f8786241283ec44f1b2a2342814c6b519b52f46016851d144b15dc8148570944728945e8857d144528962bd8579144941ee5288c158afa31f2518ca310afa15ec60a458f840e2f2208bc4410972045a25bc4b70b1e15c212ec5cb04ba234283cc3c904c20bfa08fc373023e0e2283bc2e9221141d68a7867aa0df03dc670506d84ea0aa2834cd0f0005419e08281cd0271358e3fc8d630d2a176a7ebc56f1fad04ee082813a8457088c1158386a0cb1a541c3506380ea418625a83d4990b32142eb505d8e42416e838877ca0b3072c77a435586aa0a2415850578cc63e32753cea7139541561b782bb0781353e1e98fad07f20ad46a7504f8b7a413c36850538a6e1cd2828c4351b9d413e4148cdb086a3efa824c24b1cc9411e30c85c7204f191481345e784ca191c2f3503f81ee085a3e2c6c30db90fde1fb830f0f893b7e36f86ec8e7f04140df873e884b3bb4212800699af40fc66b8edea08719142f6503f83463b7a81dc3910dca1aba75ac69f1d6911b63628e1b08da00c2039c0e300e50cae19582d09cf3136c23b4e6d851a0aaa34bc6970a59386670c8e79033239b276fce35032e38aa03bc4d500ed335e0ce8ede9277335c33b48af9276225412588aea0730cc43355037821604e281ac3c7036940ce11e82ca86870b5c1858342890f121c11a502f806a01c2816c375077d40ae5408ff1154540a60ee818aa04307840a94e29810e0214714501fa0e61d922f0c5e11fa9159e0268566a02f18c40244a5594aa25740f98a36a01f0bcc174823ea017171c30a85e681e303c40e981b29e0f0444783500982a60544063801901011386270842b04f9401e8038c25135607b451e5007a00e296c0f589caa00f07cc0f789629f5718fc7d547fb8b8e1fea7fcc05b00ba0e827f9c04905513fbe85187050a163bd27f1c9d30ab2325a7efc1df02a53f7610383c7116d3f5602982729fa31b9c41f45cd8c1a1244158446d8b9a11b43074fcd87860eda7d5c6f706ca189c346450186ca1bdc280490f8e460aaa124c249225524062de875d0ed23eac2ec41fb8dd215340fd48c98be23e5a429c1d1011a03fc841440783a2062a1eac4cd0842119206bc107037a05f2069c40708021bb2031cfcd0f79018603180611fa101962238dce801b0f541fc4001921e3f5400080d701a6167c03180651202157442981331d963f6c00640658002019403188c912020ed43568fca9fb714447e54fd989aa088c03b4fd58d3e00047e589009f9b1eac7e64fd1840e05ba7e6c36f077d3f2e22385228c4b112c31248078dee201a7e4c67519af335c3684fc78d561a741da4fc586de1a627dfc36f1b9e1a627decdfb0be238227d8c49b0a450e761ba83d307393eae7198241056a0bfa1afc6430dee0d7c3464fa58c8e36542f5458b847a0b42231c2230b16118a674c15919d13e7605681169f370f2c1cb4f41878622da468c64511a100fe073803e9a7f191c7a04d2b837a34aa3e3c0e91a7d01de2f887c700ed33a60df8ef486bb0214674434f86ba0d3c06f4f9587923eea7c9c3c90dd93e3607f910e9f170f347dd4f7f8482177a3f6c63f0fd93df61b78f7b82424062447c5c7111d3de606c80db0cd53dce31f86271b2d3dc6045809109913dbe0a483b49ed705041da4f698d8e0a346e54f658b9242227afc3c7041e22da7aec285047d3d6e24c82ae9eb341cc3904f578c0a1aba7aac3c7041e06e27a9c6c70c1d3b0622a8ec09e87144428a83ee916b22d40ea81db03693d062e5825d0bcd204606488109e7b07441f74ee587020fba741cee5187906c60ea81b0893f127c7414f3b879606e2660c37919810b7615d82dc9aa334ec6f88d511bcd33fe67f86389e6f118463a4f3585aa0fe2797c4450a26148a413c6c5104d3cb637481b88aeb3d642ba8f289df3024477c4f278dd21a32791c4dd0b3d3c861e98af69d0f061c7434f11863e0b321dec2bb07793c1e0ec814e9e0308bc1674eff83b204440a64ef9884a00c277ac10502713bce1af83069de30ca41684eef805e00ac36f83ef20b2036c776d1bb000d08b629185470d3e1ab428a8fb30ab208b4775c3b50762077c0a74dfd9bfa15da773c3310cdd060e0c181b303a60462764cec915c93b965fc83d317613b8e0c285729dc31b1c75d86ae9dbb0f4c5fa4ed3876a3b3e08a86ae9d9332ec15d8bf88a6314c429c8fe49d8b0dec1be80309d830f2c22289249d770dfc75d4ebf8a8214d43574ebb870200c20fdc59703f6167a492c905072a0dec01841fb830a07ec0d9400d925e00344924eb98d92146c1c086ae828b1b240a24eb58d5a0ec2755c3d3133d3a9e4df8ea18b0626ea74fc1850aed3a663618e8c9d2f032c06d821c9d1b0e041d84e878a3e15ca741c6b318dd36266c483869cf72fec5af8133134139de5b489a70266303a739c6b518e539c635b8bae9cdf0ad4737409785b6025a737c4a90c7939ae21184748c6f16f431b4e67856233841554e65905a1a546a3438f9c920e3a731c4350129200e32688029cbf13f427780de9cbb1ad46354e5b8d8a1abc13bc5cd04ed386e2e78e1a9cab144c7274d7998f600c26a3cd470bb1336637b8d788eeb1dd466c4e539f66393e22085229c93095c13380309c8b14646604e438ef61caa6a3c75d1a8d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ce20c861280c705c40314a57850a0aba4acc9590a8e45024dec3d3201925666b78959137a34fc52b857d203615ec86b4a578a8e0f3452d85471ade0f342bc907a9467294c2bd8c768d230ff442c87bd0d2234ca4dec5471ade0f341e48a0092b3151c6b783c9079a28042a6895880c7018c1fd49599ade0f344ac8a330afa25662a38d6f079a295c4de857b12b1295e2a383cd0242143c2918a57089e294a52bc3cd0a8e04842878523086a1b5441587f91222295a4cbca210242265a69fcd6f079a151c511432b84ca0d6c709868d1a7e1314195515381160bf2678ccf110f5451e8a38a0aa2a3052408c514f97b615ec516514d87660cb42c6514b8af6287a89cc25504c600c251ed1391479451e2bd8b309adf151c6b751458afa2832790cf21161135be2a583cd079244fc2a68d6f228615f45f089cb024234526b7c51714da148c42684351ade298a8a1c57d166d45061e6854b227f29bc2be8ca0a27b0f4c816513b98fe2cda89cc3d3143d44de04e8fff031544d67458f0f02b23b0a899c105199933b618c83151e7127166768c2314ae07ac4e2512f8a760b1c5aa512d8d421a9c356858aa2531adc5c34c858b7a321235ec6bd1761449e35a8c5c9bff06f46ff510f81fe443a1f1c1cf07c542a618c90a897a312e45e8434381ce0d0a70fc6b31c3d35a62668d68a143040485050ed8dee43b27c9c6491f2519fe080867ea14f074c85350ab83a642aa2f0c2330bc140be071902e81af065c06b449f8d9a127a779c6431de538a60418e289fef1a6c35180d50c1e13a436f8ff72072001a769c3811da5449635a8d8a8feb00643fa4ef3878a3bca63dc37f18f53ac675882b09bff03946ff5037838a40da891c3cd1ba90f8e18e83e29993076c664512187fe1014376458d8d3e1632676cced03da07cc51c4ced99da269a33ac3390caa19d288fc64b1ba144763218fc2a2370f4c88a4d59889e36546ac51198266436a2a2c50f0a89445e1e383630416105a2cfc1d70b3d2a761e68a9c851f0a3c11f511586ea27ba468c5c711a11fae31587eaa22718ac2244813878e204a098c28d075d04be098812f0e1544461e9902d032e3352887c4df19c9443619782b0a2171acc04a8435203a3efc4145107849634d2882ccb7197a193465d4df79bee3812850c4df21413abe2ca8ee29c43173c168432b86560bf2276ceaf09da3882881c0fd04394406099874ea1ff18a46aa506586ea20922ecc24b0ff21e6483285d882c7016c02c8162a1fb42d430550fb8a763c1a87cc363082d0c360ae830ca1ef14ec8104d8986de3622224c4492085412e359904a9d6f062c0c881dd0ae13abe04984ed1d5e0b6c75b50f381260b5c2ba4419883211c23e2c61f0f8943c61e98c0899a3133c66850ef8186033410d4d79857637a2660c379198235e2876c3c50c863b7a137c3c904de24923a7c12102c21d3c8024ccf9ace2e6a2c8c579166106662c88ee2808301040728199199d43a6320891aa1cf0f4c0f58cd4a1c7143c2898f68a1c30f0c1cb50df83d6083286ec3cd0365436e36a81610e3220ca0a2c3790289435e8698c7c87773e1c7b183bb1df9434e35a854718b90ede1e48261076d434637386eb081d433e1d98fcaa19b160c63950cb8af215ec52d50c9888e1582863c44d00a9167e7f6859e87671a7c35683b291971be41e388caa18b3c1c2b086c30765430e0ec903ca17f0a7420750bd86da3dea7c9c6df1f2542ee32686729e1b445c1f84f0b886a3dfa43cc879125d3c260f5833d1e163c3431a8f089ca7394c01850b781ea02ba85ac6ab0d3a0ec23fdc64704ca1fea672c33119c920ee1e3883a88270f1c20941b183b606c233fc3250cfe0da2859c3c32025150629a8541046d3f5e2d68fd6a15b0c9c282406b81fe19e426f806a8453108c11450ab82d2053a7ebc4e31fad42a61cd827a9eaf180c7ab50a782d242c2852c01d0101428633f8504a13f123439a406b894201aa767c0fd00d91cee0898ece885710ac39d509d82d245c2662c4271989426e00c8cc2891705ac15b4229891608a2050c3cd014206e284cca630af6320266bc64306b641e2446ccd71119425e29e9093012a3a0a849cc3317de0f4c5d4453d974630bc1e98be88a6714f429986aea1232abc845ca9707a62a92755c9951d5626aa758c0ef0565388e7da8ba29c3f16ec2fb44ed89da0b6416a8e2289db387c16b8eb0827307147f4908d0e8e04e4276817ca007076c08c400f801e119279dcaef151a092c5c94bcf979e2e1c1e98c129b57143c6d54cfd851a0ac2679c017004e09cc73f8cfc911f191444748ab8c8a422a454cfb520063eb2434c08b011e33ca433c08b082a244c4548f3b10ce15e443448a9915215e427d88aa90d313ec43449138afa15ec27d8912a11f022c0469034a117113c7b8508984821fea73fc017004e39fa67ec3cd19f9245e1e58d0a90df245c2bd886e9cff0d6c1394e198116023c37386e9060912d616c82d71cfd01ce01a84b500e533f6045808f19f937de787815d1d8537860ad8e8a9bbf0aec4704d759aea38626eecddf1bee377416a8de09bef0b5c16c8df68b331a842cc4d1b9a3621a2843c0cf019a0fc26ffc19903ed37d63638df48f030f143c04df5851a183c35583b09bbf377c6fa82db1bfd1a4e31887c48bbb141c34985dca107) (ReplayFast.packedGroup 6 0x363e1e38d8e9d5f319c55d8bcd20aa2c9228bc5171d5d43c60fe8410a1db1bdc868868ca1bb1b7c28886aea0ff3ecc770502d89e6140c06f4f278dd63c9a7c9c53f0b313dae2be8a629b0f14446c34f5f983e15f451a4f0b83c6037a72dcf0d1dd9084e10983630279330659e89d31efa2fa2192c6c7051a367c57d8cc086471b1c191832521f9367e1c08f6a9b0f1b7c6cf84f69ae315e47ed8c1698873b4c7754b4b87d2037a57dc2671219146628c8e5a944b084c87c473f82b21cfa41ec26111751e962bf8c588bbb190448f457f96f215fc51285dd147e2bec3d283d1147e1adc2ac89b3107a1e646868b4b16451e965e38a3f06ea15642a389b3188627bc3d287990f5634348168b2302e205d462283eb0b5a3d025a5c3c319b128962ee8bb316f228945e34afb8afa311a512cc09147e3ed466a882b0f56066c8164997a1ea361a2eec9970afe28945e38c4f16f2311c62a86b70b7a1b4c41587f920ca17745918d71156e15e48768c448bbb0f1c8cc85dc944b265c7af857e932f2ecc4cb8b789443245c6b74997978e313c6048fb5128e20ac0f387ab205a05c40d990dd07962adc6b88b228aff15fc62c471d91f6148c1cb837d06f6014c729457f8afe289438e8b7906ea1adc51f8b23203215f40908c470ab226ca38ecb4b15f61adc1b69019144215644cb457f944a1c746278b23209239942bf8ab68e3b28945d9871d21e220ac3d58bc716f240b40b88b231812412466a8ab719f3079c86e4a2596f21adc67c8bc71e16313c51f90f10afa15ec4158c47188a202437c85111f262adc62a8cdf057609042fe907f09522892785cbb316f21adc67c8bc70d9e20ac3d5902d147e30240cd8cd499f32de45e3919b0d6e1b3c41588290ff21eac3d18061189e245c1e589b319f20f444658c470af231142888ccb1c9e148c785892499f30f2c816911502e2310c0db850f0a8e148c62384c10af233e4622519b96f22f1c1e58bb30d6e1b3c41587ab205a05c40d981e7128e30228ccc241072d084637c8210a1e31b4435b8b789767465c5d98b5e83eb00e40fa4bb3a32e43c45d95197978e0f4c5bc5195847a0b3a3a7c1eb0e9d442e2dd910aa0a34144412519382663b328c8c50f1cb52efe0f5834896df283c2be8b6e944328842be8bbea31f0aec2fe426d8232332c018425b8792148c8ba85150a2609b412d8030a31b074c0a94bff86de38ba1b0c361036d2ff65ff857917f946262208030a30f355c1208366a30b10d46c0cdcf1b01460e41a82411a531de41b34c4d884e000242bc2bb0c9a37a442b8e1c98970f4c0f98d2922292fb60b483b29783332c7294b719d8a2fb21b3cbc906ce22ea58ec86516852a9e1e68aa68e3b2f046268c4b18022dc438e8b1ca2ff0abc8bf82aaa3030abc155804d22ff03e404040f19dfe03c2871c6a921c534ce35486ad1a653b5e24c804903710a0e1b182828003000476b47f380021fca8aec00122b935be0008d6ea273000489c510f8002443a664c0011991063e000818e84df00041374277800209da72dc0011cb533060008cc0a10b00048424cc580023312672c00119c9394e0008e529dc300047704837800220da141c001050511b6000846ca0af000482b434f80020d3a7c6c0011f19214e00088529df3000477c422d800208b2762c0011d893b060008ec09cbf000472f49258002249275dc0011d7539260008e488deb000437a42e580020b92483c001120d45f600091de83ff00040ff40a38002028a140c001050102f600080bc8583000416043e180020f8206fc00101bd00c600080309f6700047d9504b84823412559c2b5066a235a2bfc2410b3900461ba913d07a61c6c69583fb0216066c0be80110afd1c761e986b70e3a1c5466a8171067a079c86e8ab2997f19047e04ab18c9232fa3b8c7711a0916761ab88ba80a301442ce420984122f22553c649015a0c12400c0ad036d1dc63b8880093cf1b142b0496b954e25ac55881eb13cd0e3e000838e8f830d243e08e1c86c33cf40dc4351800202b445d835106c22f240db84f10fe51cee39d814e90071704401492d86de412a000c001125945ee12088ba90271be44095175a2d20e528b7c64d1c3905de0bb91698d5a148a79ac3d31e6a3eb27e4c6b30c9a3f22870c64b1c3924be19a88bb879a02b43248306816702cc03840018a92000243cc3cb10d7148c3568390800315540004061878623ec870916920261ab41be82410ab2157c2a6916f1c920184497887911761b3c8ba886a91771ad435b88baa2eb20ac3fc8da30bbd21ae2be886aa2df23ec3568e4ea2d30f0c8098854a25b0ca48964d978c8a365a8b3c64f0ce5459664982bb17b945868ad82fe8fe702343f94ddb9bb62cda8afce5103463c623b8c77105b944a60b590089c7b0b5471e4edb8d6a44a276bcfb30a453b5676d8ed5099e3b5a76dc4d3099a3b6a8aec51f0a3a00c280ec64d203a456641887170ce5455e2308d749eb3035c7ac901a9bc337847024845879221128a0c1e520820ec23eac0850fa940c60758059062213548185101818e036c2824a3d947a28b2683cd070d9d1fbe80e87ef1bd12d560c4859516a92ac6558896b151229dc88089e6a1af3e8c4648f4e896b12d470a501b806e03a40af806e9c2704042824d6f8d5a144c28a8e4902ed34fe35086ab0c15)) (q (ReplayFast.packedGroup 6 0x18741f891490cc60d542ee8dc905550806030821d04da18741e1820119b109b610e855900c208742a6826d082a245c4898d1a84db22a4136438f8d5a14542898e49072509b676d86cf10561fe4196907b0a222f4454c91db086a3dfc1c9421d80c208741e18f4119b2075466c83650c3a17348d4421d843a13ec030421d843a018436684f90ac108761c1806104da030c066821d10cd09b6287826d1c9e33da136c0610c3a152428786c5071e28c41ef912f17a2476c36f861d21ba173c1c9826d153233140c4818f0bba466a1c7c21907da3e1c78c88f91d5503f678882aa80c303f4030838f0b2a03f61c790b3071e0de4363828d07620ed40ef83d101fa3c3425c9013029e310c1e581151ce61b3c41587f91f3630ac4e890df14c10e3e3048855071e0f0c38e48c18a1a1c2a304c0fd1ce21b4441587f915b2182448b8d6f0a4610d44888cb88c1339c4368882b0f5627cc2bd860919721ff66cc8cda8c13322460d8b8f17b246b456344b7922e473c2b040fd81fa12dc0308595921a1b1c14683790762421c1bc86c7051a0ec41da81df1e1a367c57d83251c9209dc21687fd0c2512de25b80fc89730de4363828d07620ed40ef8f0d07e2243406782be896f42cc1bc86c7051a0ec41da81df1e1a0f441f880cf121a090415f873b202616e41e58d4705bf274c61790df14c50afe1bc86c7051a0ed40a48e451c9103f62f782bf01fa018476d832d0ab21b3c418871705be2a5c7d78b6c85bf1b3c41a877923d62a6421a8cdb097103f615f86090bde03f46d541a18e16143429640fd8d9a1e9476d859510aa0e3c07e8bad1746336c66f8435048221e47fa8a1f23b62f442bd8b9081fb1be41c783c30d9e20a43d181a117ea276c638837513de0f44465840f082229b41a980fd040615ec06f84b7191506861e186cf10561eac3c381a119b6337c21a88c083431be463589d315b62fa4099837505761c6c1e083d11196103c531833503420b7a2cacedb0d9e20d43bc832d0b2a2eb44ca8a9716da336c66f833d086a09041fc834902ee23e60f58a3c8b2b1b3c41a877910521e8c415880923b2165466d8cdf0b7a207c21a8439048205dc76e89ab11f22ef48f38c129dbb46b41a48a2d03d6267a6d5c6090d9a0afc2b048fb8afa308a2cacc39106a1de441487a31dba476215fc547057d12e65708edd18710afe28791dd0bde12e420a8855057d12e63628dab078641ec47d86ab06fa165425c91dea0f7432c83d51c3a386298a6d5c50f0bde0afc19686d510561fe47cd86df1b562f448ed42bf94620afc54691f3867a164a7cdc5b91b46175a67bc3cb19ee3e6a525c5790afa292a8f8c39323df1ab472791daa3db15f44f851eba3d647a451851eb857e47a648b88a99f36110443c42bf8d6e1b3c41a877910521e8c418871710561eac5118a4d1152251c1e9913d073a459c04382bd057e0fe40de83410f85479e1ba90650a1a088a8f2c6b70d9e20c48f1c7171f5d477e7248396a3bb245c7278f9a951b278c2be8a8c97a72f742bc8bd2a3b7332c7624dbb9b762e5a8eccaaf154a25d488d8abe9dbb0cf476e83f88d2f04cc34b89eea22b245c8e7438f87861ab428a8513071d2306120917490bf217c2be88c08c13111c36a88310e2e188429186a90d3e1234304867292a746b489e83d3128e066c4f4911512a5475e7ed8b88a3ab047411151c38afa325a87ed0fd18bd27064e0857d12b531de63b8a530af2470a63bc57d0af62a6463b45c5944e15f45ee42238f4604cc4f783a104460c640bf87730e021714285869897331b9c37482fe84e33514120904284bf05dc291827104bd1126134844894572e642be8a1c93e7287453589f314761a2c5154211878a0d5c10851d3888e15248e88b331726294c6e990bd0aba27028e8c5790afa470e54c8a4a924b096c226843f04c224928b0c57d139543b68958d5716a53e0e155872305fd3bde77b8f831c0a3e147878e8b1eb315b47ac4dc9892237225a6d16105592a6e5e68a9b1ab62d3257ecb43161a2bf453c868b15d50cbe35991c2865b46bc5d140ef86ca0acc15880ef065e0cb487651cf879621e41c891cd889a10fc76251cb9a8a2c427cdcf9b04ce2dc25abcb43049635148958b56a3933b141c851c5a38a2bda2e6c3650dee336420b81d507e6198c14585cc931707ac4c551c7950e092c5b251c5952e092c5d14cd7889e410a487ccd704c20d6c48751c38d6a1adc5c04d499a9222ea5caca190afa2e522bfcf730afd0cae321832a84bf097c7d951c18d9a15fa583cb43160e2a02815cd8320562d0c583cb17235a2c1a56ccca917422b645f391ad185546fe07a8302a37b012415645958a1e15c42bb90dd0b2a02728ddc57d183d46de50b857d172546d6649857d14bd46ce3468295090e18328d8d15d031215da8d7cc2f195a2b6c5f491ad857622a28d4c3f30bbb03241458e6684030fb47a0820107e6198c2ee51a784ee182a330c66108de18328d2c2970769372e2e38d310846372a8d1c51504b11fae32387eaa3431be47e0519fa2ba15c28cec3571025295632385a484b309ac12c803093870fa40a183ae85231b1c33182910c1507be52a81eb03de270a1afc35f221e14028cdc4ff09e2037a10dc0cb01b6086a8ccc1eb10b1349e69380009d733ff475c50fd8afa290287cc57d1409) (ReplayFast.packedGroup 6 0x276c63881331a5e3e542da8ead03d629b235cc6ad23b50cae313832a86470c841914351879a0d4230bc6b50d7907d635481f48c13182412fc91704bd04be379878080b7016c097410f821e3fba231c05d08c504e6085813884df1c4c13744318d6e42f2136c33521e507d6218806680431ae4401400b8042185c030826d0042002c09185550daa20a441581f50f4a475c477c7f9209216f44888a8b150a10d435a8fbe8f4b155438891d683eb018413680210016048c36a88350ef22e7c0fa8e6504821e92091c55516863794577857915da144429184350896336c578400b8042185c01080610daa20ac3d587f904da048c00585550c422d0c4778afd07da3e1c755853d02662444766843512130544478c5150a4523be1e680f11d9a22944c08133164922961ad8d0504820e2625182b28247048c005c6b70042155436a88350ef220ac3d5882904da17bc6c18d450482229447c8389088e0d9c54c800b0d162f4a452cd450482008436a88350ef220ac3d5826d0f4a1c6c56b8c29113f3cd45f2471b8daa20a43d190490e362aaa3d2c5550c420f340788ecd06ce39da091c06116861adc01085550daa20d43bc88290f4620ac40487ab0ff209b42f781230b7a2444682881f0f4a011c57e8b07105e227c4bd91e715f120be3e1911b14e638dc58047c392ca1a2c4bc47a596861c4636a8251905620243fc85bd044f2444682817f886a0436120812a804309b436680210ac23dcc086861d1b6a04a47b986d510561fe4030817f03ea089c7b98ba2844f04a48248a85044e34520facb9f20922a4a0bfc61d1b6a04a45a18af1238a3412086c10d00421b3430e856104da36d40948d8302fe23e48d7417f83ea32b2086c0210d9a158436a826d00c218746da812910521e8c41587ab15fa2c244c3911b16350086823802104da04340bf822704a22e8a129c367048243b2128c26d004204340bf82270daa20a42f786b71a8a0944129838991d6268c3288c0a84a717bc005824306da20d43bc88290f4620c438b882b0f0e094c1c489d30ca3010c3d1836d1ff247521c4c82f1271094e4da890918d2459c7fd8e1d069219440f481590f860e82005c96f00162aea128cd450d6e089c36a82d3018a268c0058c0a818b351412086d51a5220d2005c04310521e8c1b68ff91056202408e813304460e84005863b1a3a031412942278daa20d43bc882b0ff220a42de89111a0a412447c843504820e146e786990d6a37641b38a8a82ff0434010826d1b062e8c36a882b0f320e2434a8c79048234546c188090ff224448248435150a04ae5538e6f1f39043603080210d9a1e9436a826d1bca043459e81099052400441588090ff206542de89111a0a207c2df8435008e148c2838699044e042409587410dfa016c02f852d114904360308b1b0d9a1e9401086d510561fe4091810d1a09048e0308b3c821b008403086d510621c5c41587ab021a2bf40918af51f5e29c2091c6d510561e64815812312f246b44b2412390521e8c418871722363ebc539410d80c200846f282d302190086823806116861b5441487a310621c5c41587990bde09440108c2918ce2e7c4e78ca90d6a0db46a28133024627bc1d083d9045605fc3b987111f5e094a010c06104da1b343d2825116861b5441a877910521e8c41587f90bde4124732824f0482091c1c285bf00420d9c38dc97315262af488d8aa080431b5441487a31bb239dc4d38b6911e223bc38d83a1023a1c3418c80208b7f10dc2df85d683eb01845a186d510521e8c8248e65070a07d4555897315262af44f783d3154107d636685610b4609b41e681f50b663c620fac19503ce06e40d980491dfe383c0fa8ecc911f28d44ad81f314a509b6030826d0c42155410c8f190c2e27143488881a3a623e43f28989141a07b45b147e58fca15f44c547e5942a07cc4ab46919b42196e4bf87e5140509b63668561208e13ec348826d0d9a1e9403085ef0daa20d43bc888f0cb618045d08a8f131a2d945df8a168c031b5441a877910621c5c41588090ff241246828911103e091c54a8a8712ce278c4408a8b049e10dc8b38ffb21be07ac09086008cb71b5441a877910561e6441486b71b06355c47c865b024206944e889a3069225ba32dc0430f460db47fc895b1482196c8ea48f98daa20ac3fc85bd230a2442447c6d5106a1de44478a7d1302281459d8bbf1625223e36a882b0ff22444433c4351532451a3a5cae915ea29c44bb8bbf13ed144e36a882b0f32144a348c061168609b436a882b0f32411c289c513209236f452f45139b7e27c2136c26d0ff63b6c289853d05bd144e36a882b0ff2192466f8911048210d42918a991ee21aa4356851319de02ac0248001050e403c15446018d22436c187812e84a334dc5a1410d9d2a1b5441588090ff220a42f785bd1222207c21a8047086e148c28385150d3205441138e6100b60434386874b208a09446c1827f1d02180414f8e8f08fa379a42ac08106b11c765a18d8316d226448cc8a1a8c13245c760435985160d3415440a58c9202941ac45dd866a24ea2cac3070b2a0c122e6caa7117616561a682d0897316c437d426d93b629b45d68c3921ce2fd2030c84500c108765a68049060d08068038f1e80c3018430c888e80c30804859820100c216541bc86c7051a0ec41da81df051a))) (q (q (ReplayFast.packedGroup 6 0x1a5c284865d123615824b5cb2512bb45ec682495590561e646ab824112aa158238ecf7312ba3dcc19789450d9e1c74489cb2711f23192389c7130016004c2c488450b820cbc36788310ec61b34464891308c244942fb874b0c661736132825d0b99244e2e08b2911f2255c2278c6891931fbc5598fc88e9739e4464471380160cbc367882b0026211441a87790f321c4c8c389828e271c4c0058945065e1b3c2c488450e3b2d04328c82b0f3220a46ab865120091c4e005832f0d9e20ac0098845106a1de43cc9187164d19d64e68c6522362f8a329c2ff060e1c8c7f945898026144e005832f08c71b3c41a877910561e64422838ba30e2d0a0c1c15102a6044c0c141cf98da275488d8bea8027002c19786cf10621d8c415879908c6194c00981cf0a2616245af8ae913122a1c5b38b6102424124010838b16ca2dac1208601889e189c821458980262de436685890be713ec2b0458980160cbc36788310ec6118c3298013039e144c41a877910521d2c2c485c10be6113c6e78fc5065e1b3c418871716b23ebc54245f3865e1b3c41887630c021f9a289c32f0d9e20cc38c88310ec620ac3cc8b43174a26445b48b8316ea04847bd81eb08c20e2c38e81650d2a17dc120833500d241b20e7c32f13c627dc5088a191436283c0e7904908c2170450b85f70be618fc31388c91eca11d2009c4630ca6002c19786cf10621d8c3898513002619d44898b0b12be15f427d8b1092bf2c3458a8021162d19d6366856100160cbc36784630ca61c4c289867512d613ec418871712be26b48b789b092bf20d43bc882b0f3234340f58349164119d6009871308c6194c005832f0a2613ec36788350ef220c43b1867512be17044ad8985004225f24afc98313ae25c46c181a5069119d636788350ef220a480088310ec620ac3cc8d0d03d6113c4af896f06922ca423081330ce925be53c80211501257e59f834914fd004e36680130ac125764c188f91399144e5a185131227351443ac24120f91c4e329846314da1c4c4fd89e51a8a0db4717824120fa28d2389c6cd0ac21c4c005832f0d9e20a43298a6d1226170443a89fd12b7113c4ab48758e26002c19786cf1052194c5368463122617044188875089e255c27d8a0892af20a46e786ba922725145038a4312ba23d66a286511b051c4e005832f0d9e20a43298a6d0f461c4a329c653118309a483e46538d9a194c2b0487382a2054c01580d90595194e231800b00262eb427d832f0d9e20c438b876323821f9c0e7865316ce42ec5b54653865e1b3c418871710561fe44888435106a1de42bd858921762a645c745899522263c5df8ba6839f287450880211431004e231800b0ca613ec009416392de1a2c4cd40138b460cbc36788310e2e1d8c8e0887302c630cc4898013217626a2009c5c10d9e20a480087a310621c5c41588090ff23414488881f0b7e10e485d88f518222ab42bd84610266362c12286970a5e14b432b81cf0b1214340094163865e1b3c41487a310561eac4a988c102c61b3c4188717217627720b1c32f0d9e20ac2bd91c1106a1de4419871910621c5c40487f903d6437c1fe816307b60f644ab8cb1106a1de4418876300420d2455d49579a0a207c2df90bb15460cec16a85fd1c6613448b548c1865e1b3c41487a310561eac4a9857b106a1de43fc899d03d6230456a834919492306488843515322f52439c873146e407451d4873865e1b3c4188a6910e621d638b87630c9a008470e89e890e71b3c41587ab13e5194e27d86528ceb373c296465388c6002c19786cf106a1de48e086531872276c87381eb15420d245f846538d9e20d43bc8829200220c438b882b0ff228e4535895f10e621d45328a4514be27c41a486751ff616ec6c28461026644942df8245049a07a429686531181118e366856109f6118a4aac643060e246c401c049016d1c4e38988f912b6290451a911b144d1c4e4ff89fb12aa446c4fc46bd940e23e452e45f58ac216d6321826106b60f24183891b07da12fc003446388c61116132907c85fb17043f7864d1f920ad42fa833505fa09d47f9426f84ca1af4222845504dd118e005832f0d9e20c43b1882b0f3247042da84630fce200c52f89cf1a1a2d0a231c6cd001618cc2da91c1065e1b3c4188763105620243cc87f90e262eb42df8d051222207c21c895716d62bd450e8b85174e264c08f846121be118c70f4957865e1b3c41587f9122210e4404881f1a0a16fc41a877910661c64418871722ce42ec579898f14322d9c5c0824703d63fec86f812107fa0584187805a8e271b3c418876310561fe43898d05122209044ab897712f2118470f8f9704ea11d400e917e92f3223c5944977911e2cfa4abc6cf10621c5c85d88f916811c4e5a18d830e26223c7c78e6b12ae25962308f9692af299409089d4911f351421a85d51b011c4e5228121137116d68e0800b065e1b3c41887630b6a1c4c3f3cba1173a2e7c0108b7e8e270cbc367882b0ff21c4c5d645b58d9a16d42b047a5911e34e43f38c1e8b6b470400585b510061e9249ccc27122730ac0108c0a90070cbc36788310ec631ac6588021194d1e9652f89cf1852439c5f245b584c2002c19786cf10561fe42da8713922210d413086bd879245d22dac3c9120a05448e086cd0c6616d46078c311cee118473c8ed88b6b) (ReplayFast.packedGroup 6 0x2662094d11b0251068619785550d9e20d43bc882b0f5629242be857b00222f2a0ccc0130aaa08644e2811b89423c6202ec5550025011e009800b065e1b3c41487a300ba046c02381a1146e15f40cc41a18d9e20a43d186750d9e20a43d1882b0f561fe4488843512a61554094ca991445046e19786cf1052046c29786bd11f215f42aa8b348237290c5938431136d011e005832f0d9e20ac3fc88290f4601744a28013079209846378129146e26944768c271a0a244402381a102360e541b58222834344640f681998aaa3082094c00b065e1b3c41587f910521e8c02e8261079219d403bc911086a45d202ec1cf1861004e005832f0d9e20c438b876300ba004c5af8b7316ea470403b8a8922de3dcc5bb407784ca3dcc17e8b7680270174009800b065e1b3c418876300ee06640d0812903e22d840108461041a2daa0f8c00b065e1b3c41887630026017403b8199034204a40f8871706761184106805d033206842e0800b065e1b3c41887630e2e004c03b812903e20cec23085f7224a196413c882b0f3208ac13d87772316411432b8021152a231c227822686772a2c8b78f73170909e6575802108c22bd4106c63f0c4e3d9423a8f9683e30cbc1328f7305fa2eba094c32f0d9e04a40f8820d150e41245b2420d8b820cbc36788310ec6083423085f70ebe20ac3cc8829224a195c32c822b04f61ddc822918b11de230c547822704b710d47d44227a24a118436788292002373c7df90150a5a342468b833b0e2908365bf9049151507c62e088310ec620ac3fc8aeb113a226c5788a7108c2449468285bf048a09342fb865915ce09ec3b987010a1a0ddc41241298b821b3419786cf10621d8c41588090ff2096c3388227025207c45b64129886a39ac4888b7f08c236bc094856083e30b4c2e08829200220c43b1882b1b9e20947e2837306e209e42309125202a17dc2968659039a09ec3bb90f51fd2462c3c981371a2e1c5410681f1068d09e640487f916fe09d60868d04844f20243fc822715e1096e11387e683d310d409541a180ba2eb20ccc05d00162ea2084c2651f4901de009800b065e1b3c418876310561fe43668a210796142c29184351cd6158476b8077175a24445bf857f0fcd01de5ce891117490176009805d021201dc5858c051a8a23e4120907d180101de005801300ee0174084832f0d9e06640d091c11ee61704418871712b629dc8b78b2083432ad45a190491a8a21d462441998b123142084c50b2381017603b801300160cbc367882900ba30e408485f5034206647b985c10d9e20c43b1895b12bd066661c84611636170419786cf10521aec28485070d9a23e44ab89a3182e39ac0998ec70ac206640a941a18b8220ac3d58b0d0d2e255c2278c0a82131b3c41587f91442142c2918435122230ba02ec05d1ee60174328825b0742170403b800b065e1b3c084895b10621d8c0108b448213170419786cf1062256c38b8763165245bc4b7405d8d9a194412d83a10b8201dc009819500160cbc36788350ef220a43d188310ec61d7c41587990e06118489285f70cae196402e827504f204240d08d57200a255c12084350902158403485a305520cd41fc83fd07b6057c3e341a19302446c58141098d9e20a4800882b10121eac3fc8911103e16fc47c81090f8610e488c813303d207c40d0470390561eac3cc869715762c943458a9a8d2f23e457e465184b60e8403b801300160cbc367882b0f561fe441886cd14420f2c2858523086a39ac2b089111dae19442bf865d95761a2c5e646518e2e1d8c32880211961194655d916f18d10e8612d80770026002c19786cf07421824367882b0f322d0443a8d568c131b3c41487a310561eac489852f11f21f0c88d8b048a5f25144e688f516710e8641487a310561fe4510850b0a4610d4488867484b701dc009800b065e1b3c41a877910521e8c418875f0d9a096c5a18d450e36090429783a11ee620a43d189cf18ce446c5f243a186da41f441487a310621c5c4e78c6715ae18cc65481331c3a1d2c1d0452fa0fa328a12dc6cd14420f2c29184351cd6158476b81cf0a16096c297857f88c21c0c874452f812a319a285c2690c11096e3668633012a273c6338ca915ae11841a4848102be3a8a03bc01300160cbc36788290f4620c43b183cd04b614bc6028c0317f639ec4d085c10afe2c2c1b686bb0742142c13c86510c860d6c7b9865d180201dc4804651a382301c13282fc8aff098430491c08a5f096c009800b065e1b3c41486cd0a5e15fc1e688350ef220c43b1882b0f560cbc8e082650c8e18246a7858905fa2f122c4c945163e26b43288c3e8a5f1e8c62089af22362f0a12dc013079a002c19786cf10561fe441486cd0b1230e412d852f0c860d6c7b986970e26118432e89aa8e2725746054697865e1b3c41485f5928a17d458a452f8d9a002c19786cf0026162461c825b10524004418876312be0db434b884f0a0e1c4c01084610a1226a460d81330a5e16042b88ee31d0e1cd40a78ec68e272324608469780160cbc36788310ec6004c2c48c390d9a096c4af8829128a17d64d288f51819096e418876310561fe448b82610bea096c3048435122224e22c4c013079a002c19786cf105220ac3fc86cd0b122114389864306b63dcc38e895512d611844c3865da0021e8c36681330a5a)) (q (ReplayFast.packedGroup 6 0x19404a850b10f210d436a8d73174502561138253012a0194005850f04a209c436a88350ef220c438b8baf173609ec7d7896684f707cc6818349211509c636a882b10122a1c5b58b491af2411c5b342518daa20d43bc827104a22b644c68b931c6e2a3a138c25116c9094e7b9800b0a1e01945d182518daa20ac3fc8da31221089e2a3800a812b111403280950daa20d43bc882b0f321c4410ec25315e103c6078805c812b2db4032c00b0a8e01946dc91e9012a087403286b70d9e20d43bc882b0f561e640058b4304a2355a04ac21d00ca1adc367882b0f56089c030850b012a44f44a3817119f1089e10e80650d6e1b3c41a877910561e641c5421d80ca002c138806500160874113884d1851089e55586b70d9e20ac3cc822716ad087610e8065186a1adc13d82610bba22ea13dc06516860194005854712b21adc367882b0f32308c5dc912b0af2090460c88bb154e029428b83df22f908760058547043909e651482758afa2f7a10ec0651b7247a410e42719472151c47d422780c230c428588791cc630a210ec21d0d6e019436788350ef220ac3d5879900162d0c1b68387044e09462a382511ab63cd44268be484a32b3c4b989bd1541089e5a18aab1ab63dcc614421d843a089c03285b51b71089e1ad883d0439025643c843517ca02545f5421d801625641ad86b700ca1b3c41587991686355c120805d0c3a0e24078420d8432401c78c406580ca213400541ed854e02da0b1cb111ab62aa203bc62f114901761ad864300ba01da091c1f3125e0ff2032c00b0a8e002c032812303da470a091cfb510561fe44228879086a2444196406580ca002c09186b70d9e20d43bc882b0f5608342a38163043a2f7429e900c843b46b41e9900d1595083635b86cf10561eac47c87c30a8e083453d868b160108367908d02824707b4617406580161adc36788350ef220ac3cc8065024608340f68b3d0c92143c4ac86cd1aae09040528ccb0a8e020410c87a5016e3c641fe821d066a1b141ac858b05fd07b635b81ed0d9d088e23e8f1308de141210ec0770c650836032800b0d6e1b3c41a877910561e640f78547041a094c4c0420d84a62ccc0f981f1928e2c0a0f7c6b70219048e2a4800a80cb1adc367882b0ff2002c032812312f6268c1b685bd20a22442091c6b70d9e20ac3cc812303db20ac3fc81e9922210d46c8419988fa383a091cb131a1a28d2032c6b70d9e20ac4048065185d03c61ad86430c3a087203bc35b0c86194a032ccdf0b7a05fc66d401386420a4a005c00b0026011e3158d968017011c00980650016286c2be8555172d002e0238065173e002c5d280f100260cbc36788350ef220ac3fc81231686155403b41239cc621e203bcb97132207cc5cf871b07fa0cd48bd8b8a80cb011c009812300ca15548db40658246019407880470026002c2aa832f0d9e20c438b8b9500ee2a348b784f91455048e032911500250196032804700261554091812993ee15f457741238432220408d4065808e004c005832f0d9e20ac4148065025223bc0914065865e2bc45ce8cd300ca3f145a9412980160cbc086c2510d9d03c6023801300160cbc367882b0ff226245b38b6916ca334c48880f1021a15545b1410d886a21e48a240f18d9e20ac3fc8b651a0a0904488880915d2471c0f48a0d1efa2d2202ec62f1f05011e009800b065e1b3c41a877910521e8c41587ab008e0174315844b0a1615543f5827116862bf4078882f1ab22c1a078cb4312f629d457c813305763b344398f6280bb011c0099115021a03c4009805d025235c460f412991f22c6a078c10d00ba011c009800b065e1b3c4158799185203c4555844710f22d5a078ce77079a03c40f7410d80ba011c009800b065e1b3c41587ab0ff206640868129222a182422385c110521e8c41587ab12ae1f0c88d8b0103e215e40a890211d0e2bfa094c65d12221a5c21a8878821b066402e80470026002c19783cd1a1604a4223810d03d907c609981ef89423b32086c6cf105620243fc810d0b82255c13a8a9916590436367882b10121fe4414852f1a0a16f408641ed888e1b3c41588090ff2244c2e0895704ea2c920ccc0470026002c19786cf106a1de441587ab0f320664223887916861c6c6ab81cf913e2b5a0ccc513008d04a61e68924808f004c00580470aaa06640e7844b0251073e19786cf0c5615540e785c10432112c315895703da196c78c41ed8c5611220e7c21903de3c620ccc013008e18ac2aa8219138a3c62023c01300160cbc0e78047033215540f841998d9e20ac3fc8911086a1554094ca991461011e0e78199008e004c005832f03da04a402e81f1888e31da094c32f0d9e20c441487a30e2e20ac3fc8911086a155409489630afa25b48b784f9138d07b636788310e2e15540f6857d157245bc27c8c6083db27a48b784f9148d073e00981cf14be15542be8c92839f011c02e8095086a2a645264199839e06620d0ca99161d06660058013033206842aa91d2839f002c009819903420cbc367882b0ff22444447855504321a4408d41a1834201dc51a8555237501de13083c9065e1b3c41587f900ed068613083c90342073c0f68555138107b648281510266155410c87a51d5a126c63b41cf865e1b3c41a877910521e8c41587ab0ff2244421a85550252258c2be857b0022) (q (ReplayFast.packedGroup 6 0xc7e6fe85728633102c81a415d9c1e3c640ae8ecc8627321c2c18c6e85fb3284647858318e90b0e40e813c857b3784761427b81aa088c7d142798d1a13fc27883310aca400c06f42758a66183a138c8270a3200c204ac917012909be0ea83f284bf097c3b3400384de2114001426f878621aa130c61b0c5a3554077425f9a1e0d7a12ec0e301d238d2129cf851d960e6c7a6425186260c6c18c8f668493032406c8216844f1b1c1d84035806e00d470a4223891e315a10ecce1072d081637c8a2480070f0c8098003012b110404a41cf839e327a0f8c6331f45073e8668c8c83430374872419b83c610bc06e83f282ff165c6d941639fda2102094c6bf1b89043e41b8ebb1241013e83e88ab089e19147978cef009e000412e90b6821b105443740f191762a9c18f858a80ef061c0184065a1922a62008c2bd1ac9002e0b1801100ca36ec0b1801100ca002c03b854d170501de032801100ee2eac5cb8b690d6a1b3c41588310ff21c5c2bc8b8d153210d422786771f5e2e7c19a8a9322f6177a03bc00b0a9a00440328b97118a2e0c35a86cf10561fe42bc8b8d1caa144454c8ccb086a113c5cf85df04820d44549824b16e22d0a032c16300ca230403280110daa20ac3cc844f20fa2a6412080770af22bbc8958b5080ef2bb48958b4e80cb00440328e5523d246dc42f85bd1a8e1ae4120839280cb0194008800b0daa20ac4148077021e06540ab854d01e20432087c5630af22e2479d886481e31eac3cc810f15e22a3c5a98d4120aa092415d81070fbe049c1eb80f0821f1fe447789111b322bb2086cb6511de2ba2032c01100160b4c36a882b10521fe43cc8809021a46dc09485bd1a8e244440f817f048e093c21a88bf142a15346e7857b023e2df46e98fc50aba2dbc2df870500ca1f846b484af099e0be2086c10f0daa20d43bc882b0f32066c086417f8afa043c36a88350ef205fc35a819b0a9a28420cdc6b50a9a0d9c6f28b7f048239920bfc5790afa043c36a88350ef220ac40487990ff220a4169810d236e04a442d885d142616f46a38911048e1574127843516de15346e78fbf0b7e284434c837300ca1c1425487e10f7e35a42c082f8821b043410e410f8daa20ac40487f916c62d942be85bd1a8e24440bf8a0c8023043c460801116861adc368882b0f32355c120907d021f058c0f881a10022043c8da86b70da220d43bc88290f4620ac3d58a4d0ac609e41ba83d3227a3eb41ce83fb073e34ac0cd810b13e205f479a875b1b0a265a087d1e90016055c00881a103e22d0c6a286b70da220d43bc882b0f56073c35b86d110561eac41487a306da40646a280431ff24124123889315420f4c89e8fad073a1c541cf8d2b06160b0c3c6877f0b76043c7e241f1801615640088c2303e215f451c41f1802230a40f888f3115107c600881a1155607be8248b428343211400881a1001607bc536855916860db435b86d110561eac80c911104e907be51c855911f5068600886b708c600440d08c350d6e1b3c415879921022d0c49d83351a910686008908106a237345a14177811e022c18240a1840a0282008c0110a9a002a032c81f0c6e17f418b8e168023002c2ac8011118201940088177034221142e291ad0eaa2b2a0d0c6b70da220ac2de8cdb086a2a642918a230a0e41920bbd1e90023004409ac44f11560316291907d1caa468a008c163034201940bb80110d6e1b4441487a310621c5c3b1882b0f56002c56c865d0aba47048b391e50042224453e8a9f06da35144a3839d0b2604d4696401180ca07bc0088b3321f22f240f381f080230194005817703de055c062855d23821adc368882b0f3240146a2804306da20d43bc88290f4620c438b875f0f5643f409a822314a615ec00885c4844715f48e88a6110da10d42c9847f0ce640c4242413587b604d41cf41ef8d6e336c44781ef227507a6404812a82ef002c2ac817700ca470c47c8a010ac61adc36888350ef220ac3d58c7f00222c020bbc00b0ab205dc19681a18d6e1b4441585bd19b623e421a85231532141c8328b010af22bfa0bbc17704820d420bbc6b71a8a337c59e406580ca058e2ac800a80cb01940b18a671461058e35b806514622a6421a8cdb1ebd0196005855900c903c63f88740812b1ae41c8406580ca0254227907d04be09048e54095889e41f412f8a99048235143a940658d6e1b3c41588090f321fe40328c1f0b7a24446828435048205dc095816280cb30bc35b88f919be336c12084350af205dc0d0405d816e129c6da400b80ca2eb4113805d1182019404a800b0daa20ac3fc81e9236d017602e8065012a002c4268077a36e2a34824812880bb017413780f100ba0984030800b12b2019404a86cd00ee1b5441a87790fca19241fe833520f20c1c39185490c6646f2078c065012a002c02e807700c208644ac864304c20d6c18387e50a92243c024865f0d010176005895900ca025410c86d5105620d43fc87990ef2094402e80f10ff601dc8db87e50c9202942a4891107fa470419a8223060e01246f840f1812a002c4ac80650daa20ac3fc879904a2017441a877901e22db432389590fca15241fe83350ca503c603286cd012a086400580770fca15243198f1880ef45145b1405d8432017407887fb0c3a01dc3d28f1884a309041328d05142e2bc46e0898c812b) (ReplayFast.packedGroup 6 0x53c783851f063d050e0a0800304ae02541bc86c7051a35dc1138afb1b3e050c8438f0d07e20c9413b80dd066208743054257820612dc1a88103812a0de40a0828d1aee30ec16381030b520faa081c061012a30ec081414184d2050404a86c31ace404c37486931bf2095a134c5570281063e2bc8aca828347a40a0850f012a1b241344141831e02541c48559028210541a84389831e13e42f9437b9e6e3162134c8c106f20dea0c7c095076e2434780826900c2441406a818f088e18cc7648f6c831f404c375818e86670a5c1998080870f23642e181b484cf030c040425786f2404c48686e504ae09a4133838886f7243412b837a86a3018452742799532126c2b04061908a23040304271896a39f2030c061012a0de4001827104f2009c01480cd01a2174472d8920866713ac1d842799caa404c48686e51d723922138c27909f609c213cc27109f21b342b08095187609c44868241093e050420a86cf10561fe41a84141921a095c80986e91caa2bec61d864106f2000c7d98e49028212ec27f87bb02de0a5c15082a504f20eba179c5b9107101b6199806c84e3018404a838d05e6090461d827121310dee81d8523085217421a8c10d17160dea179c38d04ae090404a83790dbe0e1c35886cf105620241798350871b243404a4389871e000481d8ffd07190e1e20a90dd15323ff4662437b90e215ec48c436b8d6a1acc6324351994e32c45f48adb1af232b2138c27105e71b3c66f882b0ff22e2c65a42718d1e351a119d1a7043b188469941898afa287a0aec57d14dd0556276815b1bb904b6324859482070d445374095812a15740ae409582ba157c2ac80950dd604b400183cb0dd205540c48393054a0a8434684df043a040c067866e8207057404a854d043a1bac096815500060f2c0c48393054a09040c783c9221208d41d08451086a39540ab83ed1c92040c0b683910785087604a86eb02ba063c374812d02aa000c1e5818907260a9415084bd0d1a095c1e4910908a239542a6815707da198c0058e83071239248cd8103236205b42cb82fd1d363c746668e5683130fb48f7800b1d060e220aac003012a04b40ae83a11caa15341e586e503121b2c0aa838f23de08ca100ca4108c229720aac15521de05ba0c4c0950dd605740c78e550a9a04b400183ed07920f2c37286e90c3a1f440058e8307120e3c8f7839304e246ca08cc1890231063e7b8839e82bb0804223812d0402063c001809507da0f2c37486eb1caa0dac31690110d82155c15b859b04320e1c10e837b05e639240ae839b07da155c10c810307873a7472c8ccd1e3d0e6e10c839a82bb28f45d9909302ba2f3c77f915686d704b427d836a84671abc1c982330ba10dae0018095025a0e841008451086a063c1f683c9079608641e182b70b360dec120839106d60e6e25e839a878708042288e550786026c15280c31d8a0e4a1e1c003012a063c09683a1040210d484b83cb0432114472a83ed0dca0874762856107860dae84b836a878744d41cd8eff0a763afc26c81f4874309a43f686ab07250dee1c9837b00250e6e89a8eff21ee3bda1c6ccc507250e1e346910d1d610806096820106fb40441b8c69f0a45063e09684f9031d0d7e026808084e33d5c1b8418f831e13ec096418f86fa0adc04a837d00060f2c1f6812d00161ba40948e8307120d7c2b0861d0dca1bac1c3825704ce0e3466282710736063c34686030561063e30e82950cc2063a1cdc00b16aa293a1c3c0950dd204a400183cb07da002c741838923e10df600180950dd204a40058e8307da0f2c1c4839e825b0df4223812c86fb04b42ad820180060e841cf412d8402155c096800307da0e1a096c37d04ce095c0018201025a0e842ac8001056e000c100812d07420df412b82670ab20f0c0058e8307da16a42d989df07363bfc77b43c3897a00021d0c00b12a10df6100812d00060e841be8559056d0df60058e8307da151c1c9855906fa054415e885123dd0e868b48392873f0e3c291439b8b6637da100c003012a0f241e586e50dd20e6c120825704d2099c1c68df9073e04a41f68e5500023ecc2a585d108ea10d435783910abe1b6410c8200873f025400183cb001644fa1c8ca3d176614f484983911716152c2af87ff179e0864755876b08c2120469d8eff02a635d406380ae873b1bac264910101f642121cdc3931bf247ba10dc21b10810e5e6a184c8825b1bc40944095825a025443c812c872b2f8461283d317350e4629e8e831be63372189c31319310dc6306867f056104b6096855906e1004e1598013055d0e2e6ef889486e3000c1f6812d07220df41b8855f1d060e2472a91de871343bc67843718006002a1b5c38906e104b6096855506d50e264d5900719aa26521bacc8106e715e464b436b872204b4001886b239a127410ec3ed06e504b610e855706d604b43248868825b0dac00180cd018608540678091011e0dd41b4800b129204b442888f7112a21ec784894c870f03540058e83220a3e221bac4fb043b000c1b580c3210e08741b9c41502aa08641b98df7119a23921b9c8490af2211a1b8c9610afa27220aec15d1d550dae1cb82671caa47221afc6bf13cd0d66064917286a315ec647434781b2031c1b4433ba20a3e82197c1cd1df50cb64658813041e46845da81db098e06d2190c6311aa9))))) (q (q (q (ReplayFast.packedGroup 6 0x4f41b281310071064e7a484d31e9900e609e835306ca1be42088781042618cc78c81c10072338414d8eb5079100e67c3835307ea0e6401c83af055e3d3c78382c91dfa064c7b141c1899611dc3368f9709aa3e8a01cc1e51ec60c540438e0f052a3ccc01c80e9038246ac0af8e9488b316cc04e43ad875e0abc1c9c7f5029d03861d684b6813b158403bc5570d8621f4379849507ce0fa403b848f013a445c06f84b70d860ed41c0834f091102766b3887d01aa139403b86c3092a0fa443e84b7013a417c6aa83f501c2100c15384fe81c301dc2478d55072610bc06580e0885f026c29140e1892a0fa481f8d55054a405c03b86c310fa12dc1da8381069e3bc46b380d5013a417c2cb848f07ce0fd406f80e100f21bd422c888d09c10e4e27682a880ef1254361834f10fa1bcc1d18393078e01dc24d86af1caa17421c9c6c310fa12546aa829f0e9a0fa41fa842f1fda0e4c283d05f09ff165c6a88ea71c1a3c5c77d87b71d2510be361887d092a0e8c6aa829d05320a7c3a683e907ce0d3c6b3866d085e037c07083db072613fc1fa8507003a3132283d1b908b2354475343938a220e4a27fcd6702c5116622c8f751ec21f6c798438b8716252227bc6150db913860e78a69147e29240108a6c871f45341c744bb83a2440a211c6c90975102e1c0840a84b3316c2708475085a15c2119c6190b8e37441468f5309d208cc1a9866a84670a342e386c70c3237447fb8ed31ea613a411982590846179481c90d089e31b0c30a86dd0dce20fc6bf86e10b8e0a346988ed308460962276c6c30a960d3c24784539faa148a134c2730e1e09a2221c44308a63aea25acfb71e850b6e70a84b505b63a12162c535058913960978143156112ee1c08f6e8767052c0eb83b312d112de39d8ffd029d0e4e1c98448892b152c24a8d551ace0c840b1813d053a440425d409d896e027224ac6f3092a0f1c6aa90bf0975132637386eb082d0e262cf838889773a646f744b78d523f1c24fcf07063d122672a8ccb1fcd04c614686c702623ad485a8e8d029e036c7bc86130912148a24dc5150a42126a03bc511092a332c54c831f088201da24dc00101520d8224ac3c707d243c2247c6c309031aa43568c42842b3c1c10a8448889b0a343638019089a45a4775447f878e081c71d446f956e092c5914021804242ea11ac735046a1322010c75700410dee1bd8cb688c7188467e44498a220c7a219c28d1aed10a654c82790ac2113421f849d14ae00c2205c51b22a10c0e047808b06050ff6055800087934604291407b80f60f221edcef122b60ec21e5c0d901b619ba1e4c0ab076f114402a438f87e20eca1c2c08f22a5029e053826300fa431a1a7c02b06fe0a14775433185fe456c15442e38252002a0a2ce0f02823942094c06102520f1c0a2858f0c920b8c1078e3b0aaa0ff2171c6d510560e1419884350ff2244409481450c9202b41e38d23036e05c417184091176090466e433182520e140fe81450daa20ac40487990c923e747b884a909b20d3c46b88bb056a09042fe8b4315320cc489583c8870b04a45e4814587b605121a8c6cd0ac105160948145041e1b3436a8829200220ac1038d910a4601942838edb0ff20d441c785bd1a0a20941c28ddb07962cac295898686a32a641db414586a204a42ac83c70aaa38ec0a283fda3420f7c05b414586a204a4371814487bf03ec040435186a20f6e36a843510561fe4488838e86a33644094908f078e1b5441587f906a238ec1c78d051222090421a83db0a46000406c86ad059a36a21c7c3df16850d4636a882b0ff220a476d8351071e10d42ea8a991b6217647df8aa4876f0f2c1db8d830b210f6e0d9832f9e86148a0e2c1c5065e3a920e2c1c503923b2a1a8cd05168641241a843b7876e2cda1e5c3cb15ed062641586d482eb16ec89241298016018409481750d6e06220bac12902ea0ff42de8cdb086a1b444158dcf104a0db40c4c189173504a60ba83db0c920f140949147229e413c35b914b21a50f6e1fe817507b6412454b857b0d6e1ff456443fd82ea1ee44338cda87b727d47188a1e82eb0f6c3248a6d17ea36dc1e285a502520b8c0ba8c8a87b70ff41ed8b4287fb2d0c8248a9713ea1adc38383f982420fce2ac897487bf412457043dba0922b4c2be89f48797412454b43c98af22f5a1e1c3c30af215ec4f643c3958215f44f543b7a0922b4a1d0c3650c3a39b21cfc5671531089e2e7822683eb13940fa439b9e1a036c1f6828d1dce358421943938e4e44da1c8c06109ed01060de8040871f24446af8cb4871b148c02a8d26871307441f54351954224b456e43319a8a2e5a196cd111ab90c961e38ede858f1b7c20a85111dc10afe77c919e851f14247e2409d8a22027486e426980320d8212bc8f1029d08ce30c8e6c844f0dfc147421d827a059c1d7421583c20faa0a2c3c70659050e1ab849481f303e4183409d813a0c7a0a0d075101904a637c8ede8207109c058cfe50161013e533804e812b292c51940618206152c001814102061b1404a8379051a0ec46bb814b1e1a05141db80611876243415f80c310f622544708949042a23f2081c141020604a437490130129040e0a080030206050c36f809506f21b1c1468d770762077c84383f101ba0cc410e8afb1b3e08cc192421d86f235dc36383b103be) (ReplayFast.packedGroup 6 0xd8e030803b02a50cee00a8f05039237ec740815b1d6602fc0ab80f5058a0c562508f4e858b429c1e385b31b2606bc08881b6839302fc00a8f0502ae03d415b84a30b663f84670801902b2364c0d7c5b306fa08b47e7850522020f1c26c81b70f7e0fba0acc5b3042e08648808d9b1b2502fe00a8f05017e02a40ac8fe11bf5056625f8f4b098e056400a8f05017e06a47748e81020e06540ab8d7d02b63acc85381c903ea034c2048f4d1e8a3cfc267856d061e03ac0044159802a3c1405f81af1afa1bfa05fc0151e0a055c07a80bf02b237ec00a8f0503a63acc0ad8e8083eb074c0fa41c9802a3c140ab81d303923d340fad09d0a76045424f859682b3055c0a7c33b009104fe2498f4e802b005475981591d0100567a7814f011a0c546fd815701ea12941528049054e3c947408e411e7e020c07281a307ee04fc7a2872b0e7a43ec2b28f491e9a064c7a8805f038600520a7c3151bf6055c085c10b022a03d41a9852282170cec8b88f4d1d0203d41a98f47008a3ba40cb8d7d19c201247928e4101ca042c7a58f4f054e3cfc1fb813f1e8a1cac0ef814d029e34841628f49032607d402f87d506223d421a9c09b093a01348bf82a11ccd01ce20d807308c90b2e17482ca8677129c7a742d785ae3c944108f3886573ba4759816b21f50c660b58eb281eb03d407d8e411bf60c6440680ff1e0a03d4720905d1d010c6607d80ff06310c8680d8e8086333c146fd831582be3a02180c2dd0f361e2216dc207010104be43e8267025e03540a142c1836e0ad446a42ad86de1b548c1882c80c70f4c0314283898215da08dc6470d4a1a6c35186a70dca1fec19582650bce035408d8271000e13040f6c1ed060d09c6353869b02863c341f6839b0f0907e6425902280c702b41e68bc9036e079c03141e390ea44aa0aac0e90601046e2f586e30d5d042e20e8cd11c860262051c4dd1e1502460aa82db04e101fe103835306ca01fc23d84dd03c6232c709407f8122081c0ab83c7032a0d5c1b1835306ca0fd41f084dd03c6232c2088fcf063201fc23f80a30116078424681bb094215442cb8e9f0d3e45741108e1b08ae0b3408d82831c0a37ac7008e0b1bda3844085863503f1046e10381e31196046c7e741e383c60ab4160411b840e046a141c0e922aa42ba0fdc1fb054e0a6c1508f331e9e3f647d141fb9c2217c4707829d1bf5024610383c70122138c14181e3119607ec20842c98ac6165a156c08d01a2028a14ac6331d290a46312856084f31afc27b426b857633fc7f842698c5a22dc0b680ee84cf18b412f422f802e099a08cc1470231085602f8089099a4352061c2e30d8e030a109ce651639030e17185d301861aa429184350ba60b8c06185b91ad9030e320861d042a0a3414882131ea6182c2238451088213a47b490e30a9a030c77086e50a86109402483868187018406184fb19e6020485082ac842b1bdc6da8fc08427187429184f921c5083617e812906e90706117806104e506e63c587ac801f4254835852709a6003c22e418b837212ec0db413188ee11d406590a481e7016402f8e0881c300ec0708561091e1b0c1a78d671caa332c0188ebb1d320ed40ef84eb22e60fc2070c0e11ace1582070c0e1051a15843618289050a00ec07986dd031602b43748f2d036e395409881d11dca084a0c5c0f300760832098c5610d86144409840f385320a7c14280f307fa062a079c28d1caa158436182850429038607080f30092158436186dd0dce0a140e0800100f20e5a0e0c28d0ac2395407986c3050a01340e040f38ac21b0c36e86e71caa00ec14280f31b0e1c3c7ea8cee81e71b0c1468289050a0acc1b480f30316085622881c18a42085401840e1838200ec146910101c20e3a116ce97108108561c08ffe8427236486241c1850a0a3431986c31caa04c62e886af19963aea01dc039038204c4315847b0ba60e6422587eb01fa3d3c7c78f6309661dcc3a184a31c1e00ec21e40fd9e0203f2098c03920fa04c40e7c0fb19c104c60e08039026241f410982b10c8a073c813421384d6178c11641cfa24242d2098c1310071070601c907d0532365a0c5c055000104c687f8560807301942aa803880cb00e42518064813b1274000406580720194363828d08c618841a78357055e11341394065813a00e403280a706ae04c41e382691f62100c0fe83ac82630d5c1fa813107d20ffc20181c10726141c224818b0056114a0e0cfb1055d04c61ab83af042a04c40e98fb104f104c60a78fb10a4600ac7ea82ae80cb027401c832107ea01941f483ff08061d3413481c080cb027414a829d06ca00e41908065078e09a40fe81cf066a04c20e7c449030e10a2098c59702623e7c2c981ce80cb027414a829d00720c84109806504f2085421485110702046213cc5971e32383c7cf8e9502be3a9a032c039013a084c190806507ea0384283421386a63fb476790ce813b00e404e82b11f62029e34f8480813b027401c80a70e9a0fa41908213078e09a60d984b51f95084e1fa81c180ca141a098c0d50b2e0bf419d40a7813a10041d483a3050a0fa401c87d90262029c7d980010d5e10fc2e84131850a04c41598d8704d104c6142832104f2126c7d8409d8072433c09e81d3029e04547e54039807202741f483e71cbd01de015801904e500e604e807708b2)) (q (ReplayFast.packedGroup 6 0x2ec2d180571c82035c75984730b46003c74080931e8e01140208f4b004a133c0e18581011200546fd805902aa43540ca90c1108601c40198571111614743e840d78176168c0078e8101263d1c02280411e96009426781c301120054082873f198e065429285271e921f4401682d68177003c0208f4b01263d1c20e8e81008a009426781c3011203d405d850509b63d2402f80d721aa458c85187cb20e210ec3be888b1c8211cc18c838e81af03a407683e881773a0400a8d7d017607647598105199a390406b80e901da37ec79f868506b6037e0d6910881af3a04082800f00823d2c01284cf0386022400a8cc70a4a149c09b40bb81260cba05ac74501ad003e0078dfb0176128c07a852502163d243e8801d01020c2426d802901be00bc6be816b016a3ba41c381db1c823d141878ced063a3cfc83b91231ea2161485040b5801e37ec01280bb094603d4292810b1e921f4400e808102d63acc05a80411e96024c7a3841d1d0200540cb81390fc63342085c0250632149c17b810a801f0c5403480bb0a4a024c6be800f11163d3c26d84770bf617fc7a88419063a0c5c7a2912d1e71003e04980bb0a4a3d1c012800f026f3d24072ce550fa1003e00a8e81008a02d4038871f061201047a584cf09ea003c2f78eb301ca3cfc22d8f510caa3d3c05f8c56817702d474080931e8e01140208f4b002a02ec75981371bf604fc0b98f4911160f220b9c30901ea136c29f87d108ee00a40b98f4f1e8a17ec18e8f50827f3a040498f47008a01047a58025099e005423d80710e3e41ac402848d1e9104de05d8eb307c2039607a830f06160c447a28f391ea2023c2b240bb81760c240208f4b01263d1c20e8e81008a00940e18089002a0414674872d026e37ec0728e4103263cfc185813f1e7202fc15582ed1e01064e11082a11e4a08941658f38827f01047a580f5061e0c2c1888f451e723d440fb84df0b46128c28241379fd21c9419040bf8d1219e40e44093817e122c0498ee9026e158c8614137812e3d242458dfb1d0201047a5901b0e3e1dec6b440978a7e121a049cdfb1d0201047a58f590049014e2628e40804b00947a6831500823d2c0498f490842133402f80891d0203d46be84dd0b5214143388053111606bc7a786890cf23cfc7a880ed0622458c89891e120e21e54258877d110a390434082ef0f4241047a240539e9a137418a85a901ea14140208f4b01263d2421084cd1d02131472081a30efa1cac3bd84b100a60ed41a94053808235f47a786890cf21a0404b888500a6178c17581c0804b3d347408015004a04dc6fd803701d201c43909071098a0cea09bc0f5004a0d4c0b580bf898a0e1c7204025862a01047a580931e921084266819308ce16a401280e901da3cfc85081fa804b13740208f4b01263d242668421017e3d1c2d4813f0eca1d243908e81008a017c044801501ea01c46fd81af22c60c240128eb3020a04dc0df808b01be028c0ee8f451dd20f6485c41bf81ea137402083150b5238fc282402583c205ac01241af837a06fc1954193817e01047a580931e92108426687cf0b5204fe8f080411e960b2425740bf81263d240208f4b1d02149429d83d503263aca049c13f0a6e139c238842d0cce148a020c041091a06bc8298f4c808312fc72080931e0a3a040d184bd1e8e011400a8041017e37ea0d7c0931e0a427c1d1874920e20df20c9cfeb19d1042e0858eb28127024c25f8e40812712f46c88092817f222c05f4093812612f407a8159032611ec39a888a832703d425e80931d02064c774819d02b237ec7a38045075905662d98fe102da128c00c804b0ac206bc0ac419381063a0400a81111d6604147eb8f4d039a214c184909f1e92064c2938cc701c6039c1f4cdfb07c33cfc1538f4e87a7117429387510fae2012088c11121550f268308070876b05ac1c343ad802a02fa1d1ce81002a149429f90671d65025e6fd8f25002a025c79f439b81063a0400a80f5020a07346638ef506121d243f990710efa3c121c3ce81034600f400a8eb3020a1f741c343938dde187468f43879d021cbc3be40e59d0233a482d874880833a0425e84bf06fa3d1c720872f0e6241c404180e521461d1c0208ee9070e1cf42158eb30a4a33a2020ce81002a041c6ff857900810e1e740838703ba15bc8bb85250a760e3e6748eb2870f3d2402f8e81002a03d47a6819303860c648b18ef506123acc0ec908486fb3a0425f833b8efa390218cc5250a4e0bdc7838eb283ef03d404780bd1e9a3a0400a910f09be3c1466480ed03863ba40cb856d03ee407c06b42f78a4e0c620c8c56303210b5e2168eb683933d441888f3e817f40bc07187cc80e700542cb8ea71e99005605f8e41039237ec00a8f0502ae03d42d982f7042e10340e98f4d1d660b5c23d848d092e3d240c98f470a4e01ca16bc1c91bf6005478280f502ae16cc17b821703aa086412480bf1c8235f488086410a02102479f833b0cf600fc16b433b802a3c1407a81570b660bdc10b81d51e8a08646be81c91bf6440432084091e7e0c3c2068f4d037602fc72080e300b2020c395878309ae3d3c0358f5085ef005478285b3039237ec6be8e8102b63acc85383c70676125c17b880710810bde1e380151e0a07246fd8e8102b63acc0e980bf02ae35f406884dd09b20d8c17b903d036d) (q (ReplayFast.packedGroup 6 0x234014895911ae01342db8031030e14040458929000d022e2a48959015a192402688d704160b4406e90ac80e315342a389590c9202b45e4818b10221fa446b404da2da0c1a014c5490a9a0134038808b0d92143c01480f9021e1b845bd906f016d03e606580290a9a0134038808b0d92143c02589211fca040c6a58f9c819700a42a6804d00e2022c364850f019603e4087c1030a4503e6364804b809602da065c0290a9a151c06586e116f61e0400a80b681970134038808b0d92143c0818d9080530134131828d084600a44ac86490116464418186850a8e37e2014c04d0a9a143c6ce80f9019600a401680b7054a0a5c23640cb8196151c08740cb8196046667080b6821f1b7c35186c91dda14a42a283a7016e0a9430740f9809a022c364853f234a02da026c54d0a92143c29180f9009a0a348c040f9809a256428780f90dc6148c0f6810f0982001c786827121063de2087c6e306ae200c18340f98c9201344ac8177011624842fc86c90a1e3644665842305c901364ac808b00e2152c02686330c860d6c17f8307009202dc364850f124208f42e884270a4501362a380710a96022c36489590a1e192472a804d12423eec2e8823d04720bfc08c8405216901364ac850f0dc6150c291804d01f101c6287807108aa148a038c08b00e224842e489590c8e09940bb810f0292250c2118d5302360a7466b411b84ca172c7788b988117364408d837f070204940459188824b151c1bf811b06f225642a4812d0c92213472a8ebb1bf239fc181411b8a1e332a07cc04901f2020208cc35b0df50456045808f011a0eec3418886822304f420786e51a9a153c01d410b83fa104a083c61718e903d61968d5a81db15ec52040e397d20a3c59e40df8d6a2afa06bc0611689034e12081e8819f3fc45f040bf80c22cda05ec51105062a6205dd12b17c102d66828b428167176440d8fae813f1adc334409980c2152c2ad80e0812f1b7c0fc40938a3e046203ac1d50765012e025833280e721dc15f40718dc2046a035cc4f00d618a46cb406b98b2017e36a882b0f32078c5e34045849616f41b782bb2256203c3ba879d0f2e011439c876921d6199416e86390c7a1f7c073819d063a13440e390d880b32fb42914057807e06040d34053872a0fb47684043819e034433740419c4a060a01ec69d204d00ce1e680ad05822a9a00ec02f003a09ca012cfbd1c2100560ea903e801f0c540198dfb004a003c78280411e960224740801501ea00f429280431e9a133c7a7853f09b616cc7598505020a073405f8689198e03ac79f4043807a14dc012403d804a010c238842d007a148a021c4db004900f601e80250a4a121a01ec025007a025c759403d804a131472084db00823d2c7a782291ea213440198dfb001e3c1401e8f4d0b5e016201ec0331bf6038c7408037002a07341cd8ef51dd21d240ce87c8806700940078f0501ea12440b68499009236440ac4025801e3c1407a8025007a00cc0b382b7094611cc1624033807a06540078f05004a074c74080f51afa37ec01b803311163d3c0b485b3216201ac6a683f51ea2010c2628e41098602640fa81b701a61cac7a68eff1e8a1ec41cc83e28087038c02940339d0200dc01980411e963d2400a9062807b003c78285b3001e3c1401281d301ea05a410b40338a4a003c782802503a642ac0b48111022a16cc18f8072804b003c7828025006614940b6814f001e3c1424c80f502b100ce0128e811d6604140208f4b1e921084266805f001e3c14044805707aa00cc3a491e120e235a4258856300863d342b68ee900e206540d48e41007a0264073809f0e023cfc16982210572375479c4071801e3c140e8847b21360632021cf4900823d2c759805700661d248f08d6907aa00947a782a51e4a010c2b58ee88087017c0208f4b01123a04082842100861c040078f0503ae47846b4856308f603d4038817b1d02010c8269071001e3c1400a8195035204947208243013d01c679e905f00320b6a019c0411e963d247598421099a0094740810500be022400a813b08ba40dc82c83991e9a3ba47a28f4f054a3c94021803309621f8438282250b6e3ce2019c0f5011a02f4020803280af3a0408280411e961084266801501ea1f3c3e991e11fd212c409d845d206e41641cc8f4d1dd23d1404680bd006716dc44240259d663d240208f4b1d0200546fd803700ae00cc01283d48067015c0198e811bf600dc759810500823d2c7a48421099a017c0078f050112005423d8f4f0b6601ac7a880591e9a073422e872d0e921d4411091e10fae12c423488850cb2331c07580e31e7e39041748dd480b33a04082800f1e0a01047a58089002a03d46be8737098a130c34080bf1c82038c663835d03963ba47a281ab01a61eea02bceb31e92003c78285250a4e3d340eb85ad1e4500ce7408dfb006e3acc08280411e963d24266800f1e0a00547a3888b07a600cc7a68525095a158c6b487e1218201d2019c045100a00963e987d71fd21ca40598ef4801f00940e180411e963a0400a80931e8e0114007803308f6128c2468dfb1e9203a403890c1042900ce74080931e8e011401280411e9600540198ee9020e065c2b680b5024d00ce01281c31d0200546be80bb0b46015c720803301d203b46fd8f3f098e369417a80de8067005474080250386) (ReplayFast.packedGroup 6 0x22652880210ab23052042c06116621b345c880851a8a21d464040578042018459886d510561e644048057040e3f74646808904822f6c0458c8104962f24564408b8b9a23445648c871af2322a044c06101122cc202bc6d510561e640308b3101120184598824120fa32041258ac9042241ea010c061166226fc0108c8f00ae294409086d510561e647f88bda810f341c5ed405780ae30740108c8f00c22cc4043824120fa3204824859d1591021e0108c8f00c22cc436a882b0f32022202bc021191e01844df8b3108f6015c63e907b010e090436a882d10561a543fc8d93086a176c2278c80810f41f464090490daa2b2441a87790245015e0308b310042323c4df90d30da620ac41988350ec21e6438c8779010e294468681eb0242047c7be885902c20fec30881cb061e0f943d9907320e2015a043c021191e018486986d310561e645988087190241f41208089a2562f6a043c021191e434c369882b00c22cc42ec8ac9055a2f6a010c021010e3072010c54b18ba01844df887d0036321c0108c8c810f155c2a58c5d137e0fd40448c8d1ace2e440438c7c8113152c62e808901161f1464380218042322a045c5570a96317423d89270dce1b8436d80991eca13c4643847512c902262ab8c7d183a26fc62e8b91010f312c5ed408585c6323a041cb910abe323c8248ac9005231748148c8a80fb018459840758a6a3892036c57504da0b6479540678ac201f404e405180c2025a022c045007f00fc028894b1016207a01fc94b00a2202c028803f07ea002c03389450c76447c49e40678112021c2e0863c807f00fc36a8050807f01d4033803f1056018440487ab010a207c036403f90561eac04188df0dee18fc27d8be10af2234c192803e81070184045406780ea02340288129127a020c04d806714aa024204dc0611165024641587ab0cfa2f842e6803e81070144094882b013624f440480871bd22514322800321121e643c380830122220a041c083010e0b8204dc051025220ac3c38083010e24dc449887505c102466ab887e811b01d4415808d2166202440f8090812f00a401c40918f5601b604b8b4280cf01b4033408d80c220ac0468091168620ac3d580978cfa2372048c80900a2021c3f7863b223e2512046c7ab00c2021634388ac80eb01d444488cf00c2021203ac09100a201d436886b5005223a203ac075070622e4028809f0f5a0232048c82b0f560184046c8a10cfa233a042c8a1010a021c407824b048241f4475408b8cfa22ca03cc3cd0a9606d41f581d7089101d603088a080db022404180870dbe02e40568ceb00da33d2028c0510aae253a036c929012d019e39380b880a324c402880610af2229c042808711a619f440787af04821da483e891d103e2452028c06111c622cc33e87af0ed214444a5881f145e24f201fc57d10c10076171801d1876412459b8051086a15e401f4051a0921b5441587f9008724445a1403f95322cc200ec01d20920184505402f80c2412459b401da09215f405f401b803601b400e8157011a00fc021862f09f600bc28785230c3a3fb425580750fb100be0ab8560803b010c2d9815700f2010c1248fed011a00fc00d80b70c3a18bc313836507ea19c42b0850f01160f142008523059a014425580f3003a0aa4149802b005e08842a08237080e0af40488539038a019c69e80a3061e0d143c8878f158a41c404d8e010f6a37b204dc0eb0cf6339c726401d82ae3fb428785230956092416680b70532007422985e1001e00ac11082310a62101c75f81c500ce38a433782bd04a2026c051ce891d7a056c701409b81e6026c07380eb1bc5026e1a587930f1e43d43c190a91da9022e05b880680f3006c036c0b70dee32fa021c01b007e187431383650dee2dec09e80b702ae35440ef8043074e0e941d582a9096e007428780b08087077c0a6802b00321d3422f401b807e18bc046836502ae006c036813d0086207404d406d807e18bc0ab808d01ee026c021c4fb1b25006e317822f0036037406d919a80370a9431780491de60d9410f801b059e01e4117829f0cf2010c1f38b4a808704f403683ae807f0d94021815701f600fc27c8e66807f010c0ab825f01160d941fa82970946012401f4043808602341b282b119fa0a1c14590690146247c30286030c0e033c66c813d20ae0a041e381d30406055c2a283890522083469e40cf8e9a443c6a840a3899209bc868404384be0d9406782b301de0ac414280a3002e010c7d5827281470d9406782b101de0d5407e83a70752055c07c80b70566097c37b803b02063eac346801d099203fc05188170a89040e06780ef06aa1e9a07ec25f06ca336409e81151e4e0f2c7c640f981de097c1b286f70a0603e466c811502220f2c79340f981f203bc1aa825f06ca075407e891f008640b207ec2b103aa0a141aa82b30c7e09cc00b902c819f13e406740f986ca22dc09e8f2709e63b9a067c157039e055c024825f01160d941fa803f9eee39447b183430f2241c401f8f32811b0d940ab8d670c36404431682670d8203bc0469009019e464c0ab808b157e012434140cf809204c404580f9019e1a0c54540f980921a0c54840cf8092022c34189651511023630d8d670c5a128c077408b83ca03f2038c0cf166d001e4ac88011caa01c41ab80711792143c66580ad0c92)))) (q (q (ReplayFast.packedGroup 6 0x1742aa804f09f21b5441587990ab61bec3768579005e019c89c82ef1eb900ce2aa8549088e005c02286d510561eac3cc807f1ee2018459b80a117c2090454c85231caa00cc34f86a90d5a33bc0548001050a08fc166904101b2095c1dc405d80c2017401d406780c2111c2a480a10482000403380ab218d00be0108579012a00bc1e1405f80c200ec36f859705fa36ca022c447153215542ad8021004f15e4650401780c219242ad8555004e005c3228641088e2a64291869f0d522964022864b204a4412022c0210af2326c568892b166e16f45f0804504d5009e2ae8027051a15243718447014e148a013c6410c92033c2aa86410c8a1b8c03084470a9200740138cad003a1b54415880900c2329c2e0805f0c720aec2ae88db0071033e5708adf203a2b8a00bc0170c8a19242aa809b00ff111c06740278daa20a400e836b004e309c5898c290b823efc5db4027803a0dac36a88310e2e20a4013807f1f5e329203fc5c122de2d147df8be6804f007436a88310e2e3ebc65440178c421904322855b00c232dc0758017004e01fc0748b4310ae2d12074c36f01d2441c65540e986de215c7178cae80ff19045f98bf70c9a01fa013cc2d01d230da00bc6490c8a1b8c2ad80610a92157401c8027011e005c457838b04e63ca2075c6490ab62b92074cb191c5e0dbc5dd407f8c8a15548b787c1103601fc0f9855d13bd01fe64a85d9166d002e005804f00fd02fe11a84db1bad002e03f8645017e0904030800b01d215648d084fd023103a60738b371a8a2e6a073c44f019f15e405c40bfa0fa01fa05ecd9d072101fe005807f017a033c05f812917d22b6c71180e710560f1c10787ab036605c482a8cac817b04a41ba81291c4620ac05f80cf025201fc3d580e7078e2b6c5f48cad20aa05c405e81b680ff04a403f815714c615f47f1407f825215641ba8d8f0ab215341038a9909821efc03f819b0279039e5d18a630862274a067c129019e325c07381291ed5039e05f8357117609040948d451745034e0038560819f467405f81291746298c1b686b7203204842ac89d2817f000c0948b3c8177038473c8dae816344ac120803281471554026409780c22cf203ccc91003a2b32035c0e9012d018e36a8d7b0905017e656864d1961013602f85570146013402f80790a96018c36f831302fd018e026807900c6017c0358c030a96157c47f809980c200ea03cc06300be01e404c80b11aaa02dc1528d6a8163026436f806b17f9026603580b100c6017c05d8d550abe239c04c40bb8c3e017a058c0b100c501e603180bb00be090480580ce80d7018c02f80bf048201ac2e98079019f157c3e2861f051a1b848bf8017013102fe0268c5300c6017c1fa86c30abe02c40258903013102c62e9806100be13c403588a280c7017c03c887d181201845918b79188e017c0318d570f321ef42af89b3232e4032031cc47164615f451f80b1189e2de42378063178d02c603c8dc700bd01e6629804d809a017c37980bb00f2008419280be80f301e402f404d80be033c026802100f315e4058404d80be155c36f8903181217bc05d805f188e14442be8a3f015a0f3454e855f1996045c03c89b3030a061c0f980d5044600c402691031e35033e5e38ab700c22c8c1b7910700d502fe51f857d016102ee05180d30c922adc05d8c09017e2de40678c5717661db2067c6eb0dc62b0c02f40bf80be02fc3248ab7017602cc60440bb8c92033c0018b430176017c43e80cf0c8a313c5ba8ab51c5a3142069c645189d033e05d86eb019e315c001805f10fa006c13489b2819f19c405d8003019e313c5918b7906da38bc3248ab6819f017c43e862904f502ee32480ba817f359c62b40bb80be1b0c05d8819189d02ee0018b2318aa2f1c5ff8ab68163155c623405f80c22c8c62c805f189e1b5441587f918aa244421a80b1147e15ec05cca99004102c662786d510561fe462a8911086a16f40308e6501a611ba02fcc5900be028e0308b2280a3163c028406d8aea01b471e8e46807b188c377803d0db9028605d8b36813f0c045f0409da28e412484c409b992e016e00e8ad280971a9c0258d6a807f00fc02d4097807e46aa048c03f0e15023601f8708811700fc3804089807e1bf2043c03f0e1902166a8816f13bd020e014856080fb3e3c0cc8f9680b3092c6898d5680af00cc3d483668043015c64780210ab6311202bc07d00ae32040108c4520fa15241209127010d015e02b90491591015e02c8c81004231142aa8c7d0b9a015a02cc021188a1554732824120f622ec19a835b0b26323202bc57d14a1008602b8c8f0abe008202bc6d510561fe40428057191a020c564835b00b2321c30e828d0ff6322c155904b1901020e02b8c8d00c22cc48248f731901016601f80850732018459886d510621d8c41587990042248c02c8a51023e15342228c5d190211840ba80831c3e0c6c21c84370456168202cc057191a0d6c0108085073201845988f731902020c21a80a11f3a2f2446b84d9120e016202bc6d510621c5c02b8c1d1916022c643916f15922324044408b810a1b54418871700ae30740458c810ff637448708ac8811700fc2f7806116621b54415879900420214146800f04560e6413f8773191620243fc89231a0a176404185bf0b7a09041278ac9086a1c04095811f14a1) (ReplayFast.packedGroup 6 0xab45f0401d806604d40068adb026a0072019c135001a2a7c01985810daa20cc3b785a703ce2f2201cc135001a32b2019c135001a00cc01080390af2324a01cc135001a00cc01080970daa20ac3d58061007215e45978bd319220dbc82a8569109d00e601c80070066026c01040398066013c01040338072028c0438451026a1b5441587ab00c2003436f851107d600cc0b88fe501e23abc09a800d17d214442b88415002e002c2a680a3010e11442208ebb21ba16e436f80331fca03c425483eb02e204d400686d51056202404e8029026a003436a88350ef220ac3d5879900c230a45a18c9315ae273c895882305aa381a04ec63d05762b6a04bc08708a2005c00580970dbe144463d8032809f00e409a800d009d00e6053808708a200e405485b9026a1b544148061001a24fc59e8277013a3a1c01040a9826a003400b800b010e110422882c706e9029e09a800d194e005c04386d510621d7c21a80728147005c00586c9014604d40068c6a8147005c00586c7010e10d409a86d510621d7c026800d1f52329a04dc135001a063a043c0870a46144404bc021026a00341b9409180521b3437d408d879a192405688bb014a0d6c1cb408780ce00ec1e68649015a22ec7b8834d09de07fc0548da4807713ec01d8087026a003456d4087826a003401491f3185d00e609a803880ff1444010403b826a00ea033c241026a003436a882b0f3201748958be880bb04d4043404b8482002c014804a8077003465840298052023403f8061001a006c7ee89d280530034014808d019e00ec36a882b101200e404886c7051a026c2bc80210dbe144463d8cad001a023465880cf00760034030808d0af2008428886df00ba019c0328d9f178102460068cad001a2b6c6538d791961023601d86d510561e64030907d0482039c050408b80c21eac3cc800d0afa2cdc5f0807103c6067c8da9055159501fe01d808b00fe2f842be8a2c811700ec030913a80ff00a436a882b00761eac3cc800d03c60dbc7f8807f0afa067c5659165078101fe0068a6280bb00ec20a80211a3233ea01dc0cf00c215642a3805d0076340403080cf0a8e156402e803b001a22ac086405d8d4a1b946da80b7040a10ba014c0cf078a0d5c36a882b0f5600a403f8241011619242c38331056a456c10e83d10fbe0172028c0a700a1022e2228087801a025a03fc4450daa20ac3cc800d00ba44ac04b405d888a00e60068be880531114014800d00fe098c49f802900c200e402e86e1016e330c5bd407f878a0d5c030838500721b8c34d86a705fe0d3c1ed405b801a03b200ec6d510561eac3cc8061001a02c459e400d803a1b5441587f9122210d454c800c803b0b8c36a882b003a2fd43fc800d221601fc3638cb4801b007436a882b0f32016c3d5800d01620084414857b010e027417186d5105600743d58799001a02c40148a48810f00842bd85bd14d9016e00e800d0daa20ac8a78649079a02b472a836119de00ac21a85950482358a021cf710001007636a882b0ff2018405a824110122d0c00685bd122210d4095914700c21b5441587f916863664488400d801a010c00e805b010e018400d8973159e3f748f6408780c2006c2ac897280b701840f7801d8086003409486d510561fe441485bd1222341421a82411f9a0e8402d801d15062a9456f86b31f7d016e27d804380862b8402186d500b620ac3fc88290b7a244421a8aa51f7e364406f40798ae2008202dc0611506010e00681290daa20ac40487ab0ff21764021805b00c22d0c05a89110c9e1934126824511622d04146800f161234748c782bb0ee610748f0808b095e0ddc0bc83c080b71b5441585d901ad010e36a882b0bb2035c8ac86d4801b0184021800d00b61b54824883123c62d12021c04300c22c6a021d049001b2abc0308a830daa20c438b805b15c600341a08676801b016c36a882b0f5620d43bc8aa506de034c03c87991fe2030c3fc80a31cca093c123889715c600344188717012219dc339805b0b46010c36a882b0f322a947f880c3112e399412782470ff2028c0439179011a423457187ab032a135c32784d51906208c0be856905f2151c55f40d387ae0fec0de83be801b0ce400640a38b7e028a061c11d07e5027635a828e80ff144420a8a991caa332c21a8ebb00fe175a03ccaa505c61b5441587f900c22b4c44c8a830af2442c0108adf0dbe144472a8a9919960bcc770405b80b6010c2d1801d13ea016c2be804280b7016c27d801c80b713ec03080c303122a0c2e9805b004215e45f0910b00f1016e3fc8d991222370a021c05b0daa010c069824b13ea2a94415879907f23fc2021c0610daa20ac3fc804300c2174c21a8a99004215ec04e89e081a7018410940cf802e002a053c0a70b3902a637185951dde06d2053c6e10dc60f1c05b82a10606105c20791170286137c67240458b1e011204ac0170ac101fe2dc90dc80e73ea402640678daa20ac40487ab0d9200a45f48579004224fc56d85110dbe35e40309195199602f46538b3d044e41540b8840b1ca5013e2bc8c5e808f36942b04045802e034a019ce8700e5005e2ad8016804f2d1c1b78bf8802f155402380171fb6008401382e306e500be5fc8b4719662b945ff8cba802f157422385230a2a1ab435486a50066395400b8a9919de00842a48f71008a)) (q (ReplayFast.packedGroup 6 0xa9c04080831e863f4a013c0090de6445c36c9011004e3f0401283c70ab6155c014802f0a0a131c7c580dd03420b34207829d05460e32017c0090ab6155c6fc402980121b6480880270ab6157c2ab80071bf20262010c98d1322259c0108770804f00943528522804b00241e3855b0abe1bcc2618b5d222e0d7c05b402192ce092c4c6401d80121afc30a82791b963f42008cea11395003630f8008801718b4004c0090062002a004c061001600240068055089e0312006c047001600740068f7320fa012c120912b0f3a1ce419e82dd0051002e008808500160e0c017400b808e0084005836f00ae09040264021809e002603d808b0022018401d8025004200a4006804b00fe148c227800b086a06540038067006632142de85d70fee43ac021850d0ff2206c3ac807f0cee19cc00e8039008e0cfc19b864f077a009c8c783dd001100ee0228010804b009401080171bf208cc01080171bf200ec02880108077008400b8df9004a0a343638007011e00441e3805f08fe081c4e18d9f1caa06cc7298ebb096a408c7f28da88043190401d80110af2008441d4025804a01a400d802580f6024403d80d500b615740f88007089e365c83e8645017e0a940124091800e0252034c0691fba0042031c6ab0d42182c2748598800f01842a58011109a152c003802e809b218c014402580c6035402d8299009a0092047d14104760b3a045c579007501367c8804d1f3101ee2ab85550022155c2a38f55041e0f1c2ac804903663c1c03d408798962fba00fc4dd003d013623e804c80fb1184026405d8ac6417a010c6df004100fe26d88148037018400d40318b9a0042013c5bd049606e482a401180620174045807d09f6012c03e857b00421b7c0478069002e0134043804300c2011c2e98029004e00340908ff110c600bc3ce87970f3e1e641278247064e1d7438b90eb0e321ef402785bf22ce07ac0088ffb007e0582047c55900f9022e823800a810f151c03e408580c2003202ec05d004215ec018405d80fa151c00b825900ba13ec02d80d5026a18cc7d3403386de0db4019407d80fa00ea041c1b10215002e0058cb2805f002c01740278016009a02fc00b00bd01f6005815c80f7002c04240698016277a033c00b020d018e0058cb680bb002c1bd405b8016441202ac00b11ed013e0058c3c8097002c65e404780162fe2021c00b18e900ee0058ca08073002c5d8403380162d6a018c00b14dd00a60058cba803b002c572400d968e002e00580670c020032005c00b0052007403083cf0d9a003401886df09720302018c00d0daa20ac0058061228e1e6400581e3229d0036018800d0daa20ac005801d0116298a018c00d0a8e156472e8030803b005c00580cf01960074132803306a2098c32482d300521b3401c8db50b6211e427e84fb1b4a0bec78c808105e205147078cfd02be0a5201cc01d04aa098c00580cf002e032c132803305320a9405b83511caa1b3427d863300b641fc02590b480671564005801d04ca090436a882b0f3201840068033140a44ac513403380c21b5441587990afa028200ec445019e1b54418875f0016005c065804d0c92003436680330072007403d80ab010613f41db8069073e018c010857b040100e67b8890b04b624d200ec01d002e033c22280330016032c006836b006300340058061008d007632480cf05a60074142804300620a6c14e804e8063033c00e8445001a156400b800b019600cc73c804d0d9a00c4319829505663e5c6618201034a3c62018c0cf050a39540188ebb05121114006919b01260dd200ec0cf0daa20c43af8017009a0074154806902d616342918435090900762ac80cf002e192400580cb006639e400e8445009a0034366835b0c6636d401c8f971eb6107c100915f052900ce22280cf00b600cc01d8e551d7500ee01986ad199500ce32480330156114401d805480b70034005810c808f330453140338066011a025c3d1001600a400682de808f002c067828d0d8e005c06580291dd635dc1d8814709d621541f84033819e005c00e9083051a1b1c0148559117a35dc6cf8df903be05ac13b8f0d1caa0aa483f823f05ce3eea00ec0cf0dc2386400e845108823aec01986c7051a14841728d9f00661b8400e844108a2033c70c8017088a148477085b90016032c36680830b56011c78383eb0042002c02d86d51052018400686b501c5011e0678e19003a11442208ebb086600ce00b86490016033c065801d0dd20294370844505a61b3401986330096011c027c157098a0512025c6cd002e114401480810ab21bea019c01d0dd219241ad84c5060d007600580cf002e032c07280331c32192400e80390c3a024201dc0cf002e395454c852319de01240b58fb88067386437486e1088a002c067801701961b3473c803300721a043194039819e002c00b80cb009a1b342b0807b00fa05ac2918001050a1632019c649003b1ba43708da48017005c36680a3003a00cc00383cd0c9202b4104800b060a012c023400b80660f3405680a3010e11042288017001600a40478ebb22b622d41d840338076007609a800d17d2028c01c801d002e002c36a80330af2008404384510882105475d90dd0b72144441588090f560aec31e84a90aee05c4411805c806704d40068c96803b00a409a800d00c2007460f8b371596) (q (ReplayFast.packedGroup 6 0x34fc031866a800f0004001828d001a00141578cfd016e002c02f800680170034004800100c203340ef814b028e019c0348df5227211ac0704007800201341d783b1216a3e4c39d4005802e000c004800501f61414068800100c2001c017801101c10016000804d00de171c01c88d10dce1b842f28297003a014c13a822f0885000e003802f002e000401280010022000c2e980611bf20382001c003002e0012001c017194e00040308c6b127e01f405d4001802e00bc00180091ee60004030800b00ca012c894815302a2005406c835b1d61000e003802f0002054c001802100524402001c00102a200b40a980d900261ba40898fdf01b63bb403a804f0d5e000c71080410b8e003c02886e7002e01ea007c02d0032000406c80db1dda031c03a8067015e40cc3fa805a800700040a8802d0056054c06c8013009e3f7c06d8eed022606ec8c68003052619b4713800e802700040a8802d0056054c0dd80db01b246347ef8003006a0124149866d04fa003e00790d700ba3e247028e8b1f023c3c26a831b006e057c0354003800e000400b91288003005c0009047005e00040018265003e3dcc014801306b2006a009c1cf0007000400f88d10046009c6d685ed002600bc0019180804f19140004023a226000200dc0431d61000e14980c906bd000600b8033004e000c01480010036055c0f980230a4a01f4018800b1e3201147cb4031807e01c478940238046001c63540238052005c0188033004e006c01d80070b7600040f98b8718e60db402c8d35157e15f40118241125e2922018c0270052005c000801b03e6055c01d8033008e002c032869b00962e1c63585bb00b23b3478c8d8d223a00f200dc01b005e001c4dd401b807600a400b80330006149403e802f13a626542dd805906da25d400d8d350062090473c8071086a023402b8f128037002c00d403b802e00cc01380030052018457b803b000201840f98055000e2caa02ac1570a4a01f40998ec71d52011602a84768067005c019403b805e261a019c033000600bc4ec4033804e000c0148ba90066001c6374033810e0002013c027000e0112013c027005e00ea018c0731c72357a013c033000600a409985250062009c2bc801700fe01f40368ec68007005c001802900ee00bc03c4077805e001c024800d006a1ba4373800900c20d6405f8071008601dc71d827307be0aca021c1010085000e00680090052000c01780571e3101ee70991bf0a0901e60048071179101b639a8c5b00f1016e036805b1f0d01de024800d1c35000e001821a80130e4c0044071800608b2037c279001101a6278800880cf000c1a34065a022002202fc00322910176001909280b7000c84840578006401a02ac0031d2d014e2a9800880a31bc4004404f8dae0022026c6c30011012e360800880931afc00440478dde0022022c0031825010e0018368807b000c10c403b800626aa01cc615001100d636e80088067000c5b64031800630ca013c0031849001607380018012157c00480030002001421a800718c6272c6b3862d173624240998052800b00240308b37000200bc66780090006272c0038c63007a325c3778c25073203d40998ad30e9e190c52d8fc3079a0e541f680411a4900060308b37000a009c64b8001000610d461280310482092c569805717c100c66c48be08003000c64f8027192e309459b800101662b4a000c0051266023412a82630001009e0028b37193e113c6ca80270b9a2b4c00f85e9193a090404f40278006309419e810915a500160018a5b184a00bc00182190006009c003900700624584090857d18c6326464f893300661e7c3cc87190f7a05940b08349000a04cc5698b9b0ff60382019c12100e100c60019007000e17bc01980311e2500ce0038e78806301f42be8c62805f157c00440298aae0022013c0090aae450a012cd67001100863188008803f18a4004401b80120e4c73c8f9680231b8c05b8049056e03ec1cb40038022131400486f300060f147dd812f0011000e00480110abe0adc003848701e602dc29080250ab6000c2ab83f50036113c0b19101097a37e41b18d51130e007c36c80bd004237c473a8ea91e263c0c71a8f15006a0414406814108421c7c1218088804335440108de71bc644cc6f54021806a0974037871f0e421dec83880211d1e385474887331ad2017473440218f6e1df47158e4b1c9a01746b4401f9d2a338c7078f191d9a457c186401b84c2002200ac02b00ee004a008c0b90012009c01085570abe156c00f83c5004a0a9c15280490022006c29185150322005409e8249073900560248015111a00a40368329073900a62bc89ec804300242af8027003e0a9c01285570de6105c00a840e80230024013855f003e0a9c2ab80070de60b2400880210dca369c4a0840e80430024003855f0ab6007c11780990012009c2ab80070abe0044164855b003e4024010401f8012009c012855b0006157c2ab8007017218b431481632202148c6fc82570d4a01946a880090aae001c316855b2202007c2af8011004300242af8557004a156c31681630042384c1618504804300242af899f0ab6000c4c385570c5a1bcc012816316f618a40d0813d066a0a741298020804f00a400440258012009c01280298de60dc436e402780121bcc1e3855b0abe445c0138049085e) (ReplayFast.packedGroup 0 0xa4017800500060024000828d001a33f419180070866)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34899 : (runProg 6 (evenMask 217) (s34899,get4 s34899 0) p34899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h74 h84 h92 h93 h102 h104 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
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
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s34899 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z790,Z4944,Z790,Z790⟩,⟨Z1635,Z5592,Z1635,Z1635⟩,⟨Z2649,(R (R Z6819 u28 28) u92 92),Z2649,Z2649⟩⟩,⟨⟨Z189,Z4193,Z189,Z189⟩,⟨(R Z942 u20 20),Z5205,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5827 u63 63) u127 127),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u104 Z2916 104),(R (R (R Z7097 u28 28) u74 74) u92 92),(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4510 u63 63) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1125,(R Z5333 u93 93),Z1125,Z1125⟩,⟨(R u104 Z2073 104),(R Z6112 u74 74),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3319,Z7377,Z3319,Z3319⟩⟩,⟨⟨Z625,Z4793,Z625,Z625⟩,⟨(R u121 Z1277 121),Z5476,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,Z6420,Z2401,Z2401⟩,⟨Z3522,(R (R Z7734 u28 28) u92 92),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z4967 u93 93),Z811,Z811⟩,⟨(R u1 Z1672 1),Z5633,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u84 Z2702 84),Z6905,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z287,Z4263,Z287,Z287⟩,⟨(R u84 Z1008 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R (R Z5852 u63 63) u127 127),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u121 Z2957 121),(R Z7152 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z452,Z4644,Z452,Z452⟩,⟨(R u71 Z1161 71),Z5360,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6192,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3352,Z7468,Z3352,Z3352⟩⟩,⟨⟨(R u46 Z661 46),Z4826,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1365 u28 28),Z5496,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2453 u127 127),Z6500,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3570,(R (R Z7767 u28 28) u92 92),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3939,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,Z5023,Z864,Z864⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5676 u117 117),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z6961 u28 28) u92 92),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4344,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1044,Z5285,Z1044,Z1044⟩,⟨(R u102 Z1957 102),(R Z5960 u74 74),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z3047 121),Z7242,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z522,(R Z4693 u117 117),Z522,Z522⟩,⟨Z1202,(R (R Z5411 u63 63) u127 127),Z1202,Z1202⟩,⟨(R u108 Z2225 108),Z6264,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3412,Z7581,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z713 7),Z4883,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5526 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R Z6596 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4067 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),Z5044,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1773,Z5799,Z1773,Z1773⟩,⟨Z2857,(R (R (R Z7043 u28 28) u74 74) u92 92),Z2857,Z2857⟩⟩,⟨⟨Z334,(R Z4416 u93 93),Z334,Z334⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z6036,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3195 126),Z7298,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4749,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1224,Z5434,Z1224,Z1224⟩,⟨(R u108 Z2293 108),(R Z6344 u52 52),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3452,(R (R Z7649 u28 28) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z749 71),Z4921,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1577 u63 63),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2596,Z6720,Z2596,Z2596⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3803,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z797,Z4949,Z797,Z797⟩,⟨Z1646,(R (R Z5597 u63 63) u127 127),Z1646,Z1646⟩,⟨Z2660,(R (R Z6841 u28 28) u92 92),Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4203,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z948 84),Z5210,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z1846 108),(R Z5832 u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u104 Z2923 104),(R (R (R Z7118 u28 28) u74 74) u92 92),(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u1 Z395 1),Z4599,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1129,(R (R (R Z5339 u63 63) u93 93) u127 127),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z6128 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,Z7423,Z3323,Z3323⟩⟩,⟨⟨Z638,Z4800,Z638,Z638⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5482,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2425 u63 63),(R Z6444 u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3530,(R (R Z7740 u28 28) u92 92),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R (R Z4975 u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5639 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2707 84),Z6920,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u102 Z291 102),Z4284,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5240,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1871,(R Z5857 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2961 121),(R (R Z7192 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4654,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u71 Z1169 71),Z5387,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2210 u44 44),Z6208,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3359,(R (R Z7502 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z680,Z4835,Z680,Z680⟩,⟨Z1385,(R (R Z5502 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u108 (R u104 Z2485 104) 108),(R Z6528 u52 52),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4024,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z881,(R (R Z5028 u63 63) u127 127),Z881,Z881⟩,⟨(R u102 Z1750 102),(R Z5694 u117 117),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6985,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4366 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1070 u93 93),(R (R Z5291 u63 63) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5976,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z3060 121),(R (R Z7251 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z535,(R Z4716 u117 117),Z535,Z535⟩,⟨Z1206,(R Z5418 u93 93),Z1206,Z1206⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6288 u52 52),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3424,(R (R Z7590 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),Z4887,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1544 126),(R Z5551 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2541 121),Z6632,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3633⟩⟩,⟨⟨⟨Z141,Z4096,Z141,Z141⟩,⟨(R u84 Z905 84),(R (R Z5050 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1791,Z5804,Z1791,Z1791⟩,⟨(R Z2874 u117 117),(R (R (R Z7058 u28 28) u74 74) u92 92),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z339 7),Z4435,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,Z5314,Z1105,Z1105⟩,⟨(R u71 Z2022 71),Z6052,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3203 126),(R (R Z7322 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4770 u93 93),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1232,(R Z5439 u117 117),Z1232,Z1232⟩,⟨(R u46 Z2302 46),Z6360,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3472,(R Z7671 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z764,Z4928,Z764,Z764⟩,⟨Z1585,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1585,Z1585⟩,⟨(R Z2610 u122 122),(R Z6742 u74 74),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3818,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z803,Z4957,Z803,Z803⟩,⟨(R Z1655 u92 92),Z5622,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2664,(R (R Z6847 u28 28) u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4231,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z961,Z5217,Z961,Z961⟩,⟨(R u104 Z1851 104),Z5838,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2941 57),(R (R (R Z7131 u28 28) u74 74) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4620 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),Z5345,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6148 u74 74),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3327,(R (R Z7445 u28 28) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R Z650 u93 93),(R Z4809 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R Z5487 u63 63) u127 127),(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R (R Z1337 u74 74) u92 92) u122 122)⟩,⟨Z2431,Z6460,Z2431,Z2431⟩,⟨Z3546,(R (R Z7747 u28 28) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),Z4983,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),(R Z5643 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2712 84),Z6926,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4309 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5249,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z1894 u38 38),(R (R Z5861 u63 63) u127 127),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3018,Z7204,Z3018,Z3018⟩⟩,⟨⟨Z500,(R (R Z4671 u63 63) u127 127),Z500,Z500⟩,⟨(R u71 Z1175 71),(R (R Z5396 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2216 108),Z6232,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3376,(R (R Z7528 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),Z4846,(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨(R Z1389 u92 92),(R (R Z5508 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R (R Z6548 u28 28) u92 92),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z885 u20 20),(R (R Z5035 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5698 u117 117),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2829,(R (R (R Z6999 u28 28) u52 52) u92 92),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z326 71),(R Z4390 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5296,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R (R Z5992 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7263 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z543,(R (R Z4732 u63 63) u127 127),Z543,Z543⟩,⟨Z1212,(R Z5424 u93 93),Z1212,Z1212⟩,⟨(R u108 Z2277 108),Z6304,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3430,(R (R Z7596 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z733 71),Z4891,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,(R Z5559 u93 93),Z1553,Z1553⟩,⟨(R Z2556 u117 117),Z6664,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3645⟩⟩,⟨⟨⟨Z163,Z4104,Z163,Z163⟩,⟨Z910,Z5193,Z910,Z910⟩,⟨Z1813,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1813,Z1813⟩,⟨Z2878,(R Z7065 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z362 71),(R Z4455 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1113,Z5321,Z1113,Z1113⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6068,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u126 Z3302 126),Z7336,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z599,Z4779,Z599,Z599⟩,⟨(R u57 Z1244 57),Z5448,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2342 u110 110),Z6376,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3498,(R (R Z7690 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z775,(R Z4933 u117 117),Z775,Z775⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5581 u93 93) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2632,(R (R Z6783 u28 28) u92 92),Z2632,Z2632⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z807,Z4961,Z807,Z807⟩,⟨Z1659,(R Z5628 u117 117),Z1659,Z1659⟩,⟨(R u84 Z2696 84),(R Z6894 u74 74),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4252 u63 63) u127 127),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1000 84),(R Z5222 u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u104 Z1857 104),(R (R Z5846 u63 63) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7139 u74 74),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z436 u74 74),Z4632,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u7 Z1146 7),Z5350,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),Z6176,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3337,(R (R (R Z7451 u28 28) u52 52) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z654,(R Z4819 u93 93),Z654,Z654⟩,⟨Z1341,Z5491,Z1341,Z1341⟩,⟨Z2449,Z6484,Z2449,Z2449⟩,⟨Z3564,(R (R Z7753 u28 28) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R Z4987 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1728,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1728,Z1728⟩,⟨(R (R Z2741 u54 54) u61 61),Z6939,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4319,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1030,Z5278,Z1030,Z1030⟩,⟨(R u102 Z1902 102),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3032 57),(R (R Z7228 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z515,Z4683,Z515,Z515⟩,⟨Z1191,Z5403,Z1191,Z1191⟩,⟨(R u108 Z2221 108),Z6248,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3385,(R (R Z7568 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R (R Z704 u74 74) u110 110),(R Z4872 u117 117),(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨Z1393,(R (R Z5517 u93 93) u117 117),Z1393,Z1393⟩,⟨Z2507,Z6572,Z2507,Z2507⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4056,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z894 84),Z5040,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1767,(R (R Z5707 u63 63) u127 127),Z1767,Z1767⟩,⟨Z2838,(R Z7007 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z330 71),(R Z4399 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1082,Z5300,Z1082,Z1082⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6020,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u108 Z3105 108),(R Z7276 u52 52),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z547,Z4744,Z547,Z547⟩,⟨(R u84 Z1220 84),(R Z5428 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6320,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3443,(R (R Z7633 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4897 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1558,(R Z5563 u93 93),Z1558,Z1558⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6708,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3656⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4114,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z932,Z5199,Z932,Z932⟩,⟨Z1817,(R Z5819 u117 117),Z1817,Z1817⟩,⟨(R u104 Z2910 104),(R Z7075 u74 74),(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4465 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1119,(R Z5327 u93 93),Z1119,Z1119⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z6096 u52 52),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u126 Z3306 126),(R (R Z7356 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z618,(R Z4785 u93 93),Z618,Z618⟩,⟨(R u121 Z1265 121),(R (R Z5453 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6404,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3505,Z7699,Z3505,Z3505⟩⟩,⟨⟨Z783,(R Z4938 u93 93),Z783,Z783⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5586 u63 63) u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2643,(R (R Z6796 u28 28) u92 92),Z2643,Z2643⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z794,Z4945,Z794,Z794⟩,⟨Z1640,Z5593,Z1640,Z1640⟩,⟨Z2652,(R (R Z6829 u28 28) u92 92),Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4195,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,(R (R Z5207 u63 63) u127 127),Z943,Z943⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z5828 u117 117),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨Z2917,(R Z7101 u74 74),Z2917,Z2917⟩⟩,⟨⟨Z387,(R (R Z4512 u63 63) u127 127),Z387,Z387⟩,⟨Z1126,(R Z5334 u93 93),Z1126,Z1126⟩,⟨(R u104 Z2075 104),(R Z6116 u74 74),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3320,(R (R Z7401 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z626,Z4794,Z626,Z626⟩,⟨Z1288,(R Z5477 u117 117),Z1288,Z1288⟩,⟨Z2402,Z6424,Z2402,Z2402⟩,⟨Z3524,(R (R Z7735 u28 28) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R Z4971 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5634 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2703,Z6906,Z2703,Z2703⟩⟩,⟨⟨(R u102 Z288 102),Z4268,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z1009 84),(R Z5232 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5853 u117 117),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u121 Z2958 121),(R (R Z7156 u52 52) u74 74),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z454,(R (R Z4645 u63 63) u127 127),Z454,Z454⟩,⟨(R u71 Z1163 71),(R (R Z5362 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R Z6196 u28 28) u92 92),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,⟨Z3353,Z7476,Z3353,Z3353⟩⟩,⟨⟨Z663,Z4832,Z663,Z663⟩,⟨Z1378,(R (R Z5498 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2454,Z6508,Z2454,Z2454⟩,⟨Z3572,(R (R (R Z7768 u28 28) u52 52) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4014,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z869,Z5024,Z869,Z869⟩,⟨(R u102 Z1744 102),(R (R Z5679 u63 63) u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u126 Z2813 126),Z6965,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4347,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1046,Z5287,Z1046,Z1046⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5964,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u121 Z3048 121),(R (R Z7248 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z525,(R (R Z4706 u63 63) u127 127),Z525,Z525⟩,⟨(R Z1203 u20 20),(R (R (R Z5414 u63 63) u117 117) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2233,Z6268,Z2233,Z2233⟩,⟨Z3413,Z7582,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z714 7),Z4884,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1539 126),(R (R Z5528 u93 93) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2521 57),Z6600,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4068 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),(R (R Z5046 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1777,(R (R Z5801 u63 63) u127 127),Z1777,Z1777⟩,⟨Z2858,(R Z7047 u74 74),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5311 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z6040,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3197 126),Z7300,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4750 u63 63) u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1225 84),Z5436,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2295,Z6348,Z2295,Z2295⟩,⟨Z3469,(R (R (R Z7650 u28 28) u52 52) u92 92),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z751 71),Z4922,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1578 u63 63),(R Z5572 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2602,(R (R Z6721 u28 28) u92 92),Z2602,Z2602⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3805,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z798,(R (R Z4951 u63 63) u127 127),Z798,Z798⟩,⟨Z1652,Z5619,Z1652,Z1652⟩,⟨Z2661,(R (R Z6842 u28 28) u92 92),Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4220,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z950 84),Z5213,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1847,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1847,Z1847⟩,⟨(R u104 Z2924 104),(R (R (R Z7128 u28 28) u74 74) u92 92),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u1 Z398 1),Z4600,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),Z5340,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),(R (R (R Z6132 u28 28) u74 74) u92 92),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3324,Z7438,Z3324,Z3324⟩⟩,⟨⟨(R Z646 u93 93),Z4806,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5483,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2427 u63 63),Z6448,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3531,(R (R Z7742 u28 28) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z825 1),(R Z4976 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),Z5640,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u84 Z2708 84),(R (R Z6922 u28 28) u92 92),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u102 Z292 102),Z4288,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5243 u117 117),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1885,(R Z5858 u117 117),Z1885,Z1885⟩,⟨(R u121 Z2962 121),Z7196,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z465 u42 42),Z4665,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u71 Z1171 71),(R (R Z5389 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2212 u44 44),Z6212,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3372,(R (R Z7512 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z681,(R (R Z4837 u63 63) u127 127),Z681,Z681⟩,⟨Z1386,(R Z5503 u117 117),Z1386,Z1386⟩,⟨(R u108 Z2486 108),Z6532,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4026,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,Z5030,Z882,Z882⟩,⟨(R u106 Z1752 106),Z5695,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2825,(R (R Z6994 u28 28) u92 92),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4367 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1072 u117 117),Z5292,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,Z5980,Z1977,Z1977⟩,⟨(R Z3069 u127 127),(R (R Z7254 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z538,(R (R (R Z4719 u63 63) u117 117) u127 127),Z538,Z538⟩,⟨(R Z1207 u20 20),(R Z5419 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6292,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3425,(R (R Z7591 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4888 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1545 126),(R Z5552 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2542 121),Z6644,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3635⟩⟩,⟨⟨⟨Z152,Z4098,Z152,Z152⟩,⟨(R u84 Z906 84),(R Z5051 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1794,(R (R Z5806 u63 63) u127 127),Z1794,Z1794⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7059 u74 74),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4447,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1107,Z5318,Z1107,Z1107⟩,⟨(R u71 Z2023 71),Z6056,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3208 126),Z7325,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u108 Z581 108),Z4772,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1235,Z5440,Z1235,Z1235⟩,⟨(R u46 Z2304 46),(R (R Z6364 u28 28) u92 92),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3489,Z7672,Z3489,Z3489⟩⟩,⟨⟨Z770,Z4929,Z770,Z770⟩,⟨(R Z1600 u93 93),(R (R Z5577 u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2611 u122 122),(R (R Z6754 u28 28) u92 92),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3821,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z804,Z4958,Z804,Z804⟩,⟨Z1656,(R (R Z5624 u63 63) u127 127),Z1656,Z1656⟩,⟨Z2665,(R Z6889 u74 74),Z2665,Z2665⟩⟩,⟨⟨Z247,(R Z4239 u117 117),Z247,Z247⟩,⟨Z969,(R Z5218 u117 117),Z969,Z969⟩,⟨(R u108 Z1852 108),(R Z5839 u117 117),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u57 Z2945 57),(R (R (R Z7134 u28 28) u74 74) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4624,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),Z5346,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6160 u74 74),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3328,(R (R Z7446 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z651 u93 93),Z4810,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),Z5488,(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R (R Z1338 u74 74) u92 92) u122 122)⟩,⟨Z2438,Z6464,Z2438,Z2438⟩,⟨Z3547,(R (R Z7748 u28 28) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3863,Z35,Z35⟩,⟨(R u65 Z847 65),Z4984,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,(R (R Z5646 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2713,Z6934,Z2713,Z2713⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4311 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5252,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z1895 u38 38),(R (R Z5862 u63 63) u127 127),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z3020 57),(R (R Z7217 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z503,(R (R Z4672 u63 63) u127 127),Z503,Z503⟩,⟨Z1177,Z5397,Z1177,Z1177⟩,⟨(R u108 Z2217 108),Z6236,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3378,(R (R (R Z7529 u28 28) u52 52) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R (R Z701 u74 74) u110 110),(R (R Z4848 u63 63) u127 127),(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨(R Z1390 u92 92),(R Z5509 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R (R Z6560 u28 28) u92 92),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4046 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z887 u20 20),Z5036,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1757 102),(R (R Z5701 u63 63) u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2831,Z7002,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z327 71),(R Z4391 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1076,(R (R Z5297 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z5996,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7265,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z544,Z4734,Z544,Z544⟩,⟨(R u84 Z1213 84),(R Z5425 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2278 108),Z6308,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3433,Z7612,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4893 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1554,(R Z5560 u93 93),Z1554,Z1554⟩,⟨Z2560,(R Z6668 u52 52),Z2560,Z2560⟩,Z3647⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4105 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z915,(R Z5194 u93 93),Z915,Z915⟩,⟨Z1814,(R (R Z5815 u63 63) u127 127),Z1814,Z1814⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z7070 u74 74),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4456 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,Z5322,Z1114,Z1114⟩,⟨(R u104 Z2062 104),Z6076,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u126 Z3303 126),Z7337,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z602,(R Z4780 u117 117),Z602,Z602⟩,⟨(R u57 Z1245 57),Z5449,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2344 u110 110),Z6380,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3500,(R (R Z7691 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z777,Z4934,Z777,Z777⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5582 u93 93) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2634 u52 52),Z6787,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z808,(R Z4962 u117 117),Z808,Z808⟩,⟨(R u1 Z1663 1),Z5629,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2697,(R Z6895 u74 74),Z2697,Z2697⟩⟩,⟨⟨(R Z270 u38 38),Z4253,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1002 84),(R Z5226 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 Z1858 108),(R Z5848 u117 117),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u121 Z2954 121),(R Z7142 u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z441,(R Z4633 u117 117),Z441,Z441⟩,⟨(R u7 Z1148 7),(R (R Z5351 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),Z6180,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3339,(R (R Z7452 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u46 Z656 46),(R Z4820 u93 93),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1358,(R (R Z5493 u63 63) u127 127),Z1358,Z1358⟩,⟨(R Z2450 u127 127),(R Z6488 u52 52),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3566,(R (R Z7756 u28 28) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z4988,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5651 u63 63) u127 127),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6940,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),Z4334,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1032,Z5279,Z1032,Z1032⟩,⟨(R Z1923 u117 117),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3033 57),Z7235,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z517,Z4688,Z517,Z517⟩,⟨Z1196,Z5405,Z1196,Z1196⟩,⟨(R u108 Z2222 108),Z6252,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3386,Z7571,Z3386,Z3386⟩⟩,⟨⟨Z705,(R (R Z4875 u63 63) u127 127),Z705,Z705⟩,⟨Z1461,(R Z5519 u93 93),Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z6576,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4061,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,(R (R Z5041 u63 63) u127 127),Z895,Z895⟩,⟨Z1768,(R Z5792 u117 117),Z1768,Z1768⟩,⟨Z2848,Z7010,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z331 71),(R Z4400 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,(R (R Z5302 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6024 u52 52),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u108 Z3114 108),Z7280,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z548,Z4745,Z548,Z548⟩,⟨(R u84 Z1221 84),(R Z5429 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6324,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3445,Z7637,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1559,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1559,Z1559⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6712 u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3658⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4116,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z938 u20 20),Z5201,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1818,Z5821,Z1818,Z1818⟩,⟨Z2911,(R Z7079 u74 74),Z2911,Z2911⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4467 u63 63) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1121,(R Z5328 u93 93),Z1121,Z1121⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6100,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R Z3315 u127 127),(R (R Z7359 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z620,Z4786,Z620,Z620⟩,⟨(R u121 Z1270 121),Z5473,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6408,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3517,Z7705,Z3517,Z3517⟩⟩,⟨⟨Z785,Z4939,Z785,Z785⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5589,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2645,(R (R Z6808 u28 28) u92 92),Z2645,Z2645⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z795,Z4946,Z795,Z795⟩,⟨Z1641,(R Z5594 u117 117),Z1641,Z1641⟩,⟨Z2657,(R (R Z6839 u28 28) u92 92),Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4196,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z945 84),(R Z5208 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z5829,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u104 Z2920 104),(R Z7107 u74 74),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u1 Z389 1),Z4592,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1127,(R Z5335 u93 93),Z1127,Z1127⟩,⟨(R u104 Z2081 104),(R Z6120 u74 74),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3321,(R (R Z7413 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z629,Z4796,Z629,Z629⟩,⟨Z1296,Z5478,Z1296,Z1296⟩,⟨Z2403,Z6428,Z2403,Z2403⟩,⟨Z3527,(R (R Z7738 u28 28) u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z4972 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R (R Z5637 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2704,(R (R Z6907 u28 28) u92 92),Z2704,Z2704⟩⟩,⟨⟨(R u102 Z289 102),Z4277,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1012 84),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u104 Z1863 104),Z5854,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2959 121),(R (R Z7178 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z461,(R (R Z4646 u63 63) u127 127),Z461,Z461⟩,⟨(R u71 Z1165 71),Z5384,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,Z6200,Z2189,Z2189⟩,⟨Z3355,(R (R Z7491 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u46 Z665 46),Z4833,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1379,(R Z5499 u117 117),Z1379,Z1379⟩,⟨(R u46 Z2458 46),Z6512,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3574,(R Z7821 u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4016,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z871,(R Z5025 u117 117),Z871,Z871⟩,⟨(R u106 Z1746 106),(R (R Z5686 u63 63) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6972 u28 28) u92 92),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4356 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1047,(R Z5288 u117 117),Z1047,Z1047⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5968,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u121 Z3058 121),(R (R Z7249 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z529,(R (R Z4707 u63 63) u127 127),Z529,Z529⟩,⟨(R Z1204 u20 20),(R (R Z5416 u63 63) u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2241,Z6272,Z2241,Z2241⟩,⟨Z3415,(R (R Z7588 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z716 7),(R Z4885 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1541 126),(R Z5529 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2524 57),Z6620,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4088,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),(R Z5047 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1787,Z5802,Z1787,Z1787⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7050 u74 74),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,(R (R Z5312 u63 63) u127 127),Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z6044,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3199 126),Z7301,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4768,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1226 84),Z5437,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2297 46),Z6352,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3470,Z7653,Z3470,Z3470⟩⟩,⟨⟨Z754,Z4924,Z754,Z754⟩,⟨(R Z1579 u63 63),(R (R Z5573 u93 93) u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2607 u122 122),Z6725,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z799,Z4953,Z799,Z799⟩,⟨(R Z1653 u92 92),Z5620,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2662,(R (R Z6845 u28 28) u92 92),Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4224,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z952 84),Z5215,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z5836 u63 63) u127 127),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2926,(R (R (R Z7129 u28 28) u74 74) u92 92),Z2926,Z2926⟩⟩,⟨⟨(R u1 Z401 1),Z4603,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1135 7),Z5343,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2099 57),(R Z6136 u74 74),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3325,Z7443,Z3325,Z3325⟩⟩,⟨⟨Z647,Z4807,Z647,Z647⟩,⟨Z1319,(R Z5484 u117 117),Z1319,Z1319⟩,⟨Z2428,Z6452,Z2428,Z2428⟩,⟨Z3534,(R (R Z7745 u28 28) u92 92),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5641,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u84 Z2710 84),Z6923,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u102 Z293 102),Z4291,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z1019 84),Z5244,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1888,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1888,Z1888⟩,⟨(R u121 Z2963 121),(R Z7200 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,Z4668,Z493,Z493⟩,⟨(R u71 Z1172 71),Z5390,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2213 u44 44),Z6224,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3373,Z7515,Z3373,Z3373⟩⟩,⟨⟨Z686,Z4844,Z686,Z686⟩,⟨Z1387,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1387,Z1387⟩,⟨(R u108 Z2487 108),(R (R Z6536 u28 28) u92 92),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4034 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z883,(R Z5032 u117 117),Z883,Z883⟩,⟨(R u106 Z1753 106),Z5696,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2826,(R (R Z6995 u28 28) u92 92),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4368 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5293,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z5984,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,(R (R (R Z7255 u28 28) u52 52) u92 92),Z3071,Z3071⟩⟩,⟨⟨Z540,Z4724,Z540,Z540⟩,⟨(R u84 Z1209 84),(R Z5422 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6296,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3427,(R (R Z7594 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),Z4889,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1546 126),(R Z5553 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),(R Z6648 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3642⟩⟩,⟨⟨⟨Z159,Z4099,Z159,Z159⟩,⟨Z907,(R (R (R Z5053 u63 63) u117 117) u127 127),Z907,Z907⟩,⟨Z1805,(R Z5807 u117 117),Z1805,Z1805⟩,⟨(R Z2876 u127 127),(R Z7061 u74 74),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4449,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1108,Z5319,Z1108,Z1108⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6060,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7326,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u108 Z590 108),Z4777,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u57 Z1239 57),(R (R Z5442 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,Z6368,Z2310,Z2310⟩,⟨Z3491,(R Z7687 u52 52),Z3491,Z3491⟩⟩,⟨⟨Z771,Z4930,Z771,Z771⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5578 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2612 u122 122),(R (R Z6769 u28 28) u92 92),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z805,Z4959,Z805,Z805⟩,⟨(R Z1657 u92 92),Z5625,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2694,(R (R (R Z6891 u28 28) u74 74) u92 92),Z2694,Z2694⟩⟩,⟨⟨Z259,Z4248,Z259,Z259⟩,⟨(R u84 Z997 84),Z5219,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1854,Z5841,Z1854,Z1854⟩,⟨(R u57 Z2946 57),(R (R (R (R Z7135 u28 28) u52 52) u74 74) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4627,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),Z5347,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6168 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3333,(R (R Z7447 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z652,(R (R Z4812 u63 63) u127 127),Z652,Z652⟩,⟨(R (R Z1339 u74 74) u122 122),Z5489,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2440,Z6468,Z2440,Z2440⟩,⟨Z3550,(R (R Z7751 u28 28) u92 92),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z4985,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z5647 u117 117),Z1712,Z1712⟩,⟨Z2735,(R (R Z6936 u28 28) u92 92),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z305 7),(R Z4313 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1023,(R Z5254 u117 117),Z1023,Z1023⟩,⟨Z1897,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1897,Z1897⟩,⟨(R u57 Z3021 57),Z7220,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z512,Z4676,Z512,Z512⟩,⟨Z1182,Z5398,Z1182,Z1182⟩,⟨(R u108 Z2219 108),Z6240,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3382,Z7540,Z3382,Z3382⟩⟩,⟨⟨(R Z702 u110 110),Z4870,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1391 u92 92),(R Z5513 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u108 Z2499 108),(R (R (R Z6564 u28 28) u52 52) u92 92),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3609⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4048 u63 63) u127 127),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u84 Z891 84),Z5037,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u106 Z1758 106),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2832,Z7003,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z328 71),(R Z4392 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1077,Z5298,Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z6004,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7272,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z545,Z4735,Z545,Z545⟩,⟨(R u84 Z1215 84),(R Z5426 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z6312 u28 28) u92 92),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3437,(R Z7616 u52 52),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z739 71),(R Z4894 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1555,(R Z5561 u93 93),Z1555,Z1555⟩,⟨Z2570,Z6672,Z2570,Z2570⟩,Z3649⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4107 u117 117),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z917,Z5195,Z917,Z917⟩,⟨Z1815,(R (R Z5816 u63 63) u127 127),Z1815,Z1815⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z7072 u28 28) u74 74) u92 92),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4457,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1116,Z5324,Z1116,Z1116⟩,⟨(R u104 Z2064 104),Z6080,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 Z3304 126),Z7347,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z609,(R (R Z4783 u63 63) u127 127),Z609,Z609⟩,⟨(R u57 Z1248 57),(R Z5450 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2345 u110 110),Z6392,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3501,(R (R Z7694 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z779,(R (R Z4936 u63 63) u127 127),Z779,Z779⟩,⟨Z1606,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1606,Z1606⟩,⟨(R Z2635 u52 52),Z6794,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z809,Z4963,Z809,Z809⟩,⟨(R u1 Z1666 1),(R (R Z5631 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u84 Z2699 84),(R Z6898 u74 74),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R Z271 u38 38),Z4255,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 Z1003 84),(R Z5227 u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u108 Z1859 108),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2955 121),(R (R Z7143 u52 52) u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z443,(R Z4635 u117 117),Z443,Z443⟩,⟨(R u7 Z1149 7),Z5357,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z6184,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3341,Z7458,Z3341,Z3341⟩⟩,⟨⟨Z657,(R Z4821 u93 93),Z657,Z657⟩,⟨(R Z1363 u28 28),Z5494,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2451 u127 127),Z6492,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3568,(R (R (R Z7757 u28 28) u52 52) u92 92),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R (R Z4990 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1738 u38 38) u42 42),(R (R Z5652 u63 63) u127 127),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6949 u28 28) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4340,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1038,(R Z5281 u117 117),Z1038,Z1038⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5872 u63 63) u127 127),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u57 Z3034 57),(R (R Z7238 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z518,(R (R Z4691 u63 63) u127 127),Z518,Z518⟩,⟨Z1197,(R (R Z5407 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u108 Z2223 108),(R (R Z6256 u28 28) u92 92),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3388,Z7572,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),Z4876,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5520 u63 63) u93 93) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z6580,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4063,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z5042,Z897,Z897⟩,⟨Z1770,(R (R Z5795 u63 63) u127 127),Z1770,Z1770⟩,⟨(R Z2850 u63 63),Z7016,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4407 u93 93) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5303 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6028,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z3119 u92 92) u122 122),Z7295,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨Z551,Z4746,Z551,Z551⟩,⟨Z1222,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1222,Z1222⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6328,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3446,(R (R Z7644 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4902 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1565,(R Z5566 u93 93),Z1565,Z1565⟩,⟨(R (R Z2585 u54 54) u58 58),Z6717,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3661⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4120 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z940 u20 20),Z5202,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1822,(R (R Z5822 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u104 Z2912 104),(R Z7083 u74 74),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4468 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1123,(R Z5331 u93 93),Z1123,Z1123⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6104 u74 74),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z3317,(R (R (R Z7360 u28 28) u52 52) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z621,Z4790,Z621,Z621⟩,⟨(R u121 Z1271 121),Z5474,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6412 u28 28) u92 92),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3519,Z7712,Z3519,Z3519⟩⟩,⟨⟨Z787,Z4940,Z787,Z787⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5590,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2646,Z6812,Z2646,Z2646⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3801,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z796,Z4947,Z796,Z796⟩,⟨Z1642,Z5595,Z1642,Z1642⟩,⟨Z2658,(R (R Z6840 u28 28) u92 92),Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4200 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z947 84),Z5209,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z1845 104),(R (R Z5831 u63 63) u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u104 Z2921 104),(R (R (R Z7108 u28 28) u74 74) u92 92),(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨(R u1 Z392 1),Z4596,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1128,(R Z5337 u93 93),Z1128,Z1128⟩,⟨Z2083,(R Z6124 u74 74),Z2083,Z2083⟩,⟨Z3322,Z7417,Z3322,Z3322⟩⟩,⟨⟨Z632,(R (R Z4798 u63 63) u127 127),Z632,Z632⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5480 u63 63) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2412,Z6440,Z2412,Z2412⟩,⟨Z3528,(R (R (R Z7739 u28 28) u52 52) u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z819 1),(R Z4973 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1694 65),Z5638,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u84 Z2705 84),Z6910,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z290,Z4283,Z290,Z290⟩,⟨(R u84 Z1015 84),Z5235,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u108 Z1864 108),(R (R Z5856 u63 63) u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u121 Z2960 121),Z7181,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4648 u63 63) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u71 Z1167 71),Z5385,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,Z6204,Z2207,Z2207⟩,⟨Z3357,Z7494,Z3357,Z3357⟩⟩,⟨⟨(R Z673 u30 30),(R Z4834 u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1384,Z5500,Z1384,Z1384⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z6524,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3579,(R Z7832 u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4020,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z873,Z5026,Z873,Z873⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z5692 u63 63) u127 127),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u126 Z2816 126),(R (R Z6982 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4359,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1049,Z5289,Z1049,Z1049⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5972,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u121 Z3059 121),(R (R Z7250 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z531,(R Z4709 u117 117),Z531,Z531⟩,⟨(R Z1205 u20 20),(R (R Z5417 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6284,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3422,(R (R Z7589 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),Z4886,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1542 126),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2535 121),Z6628,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4092,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),Z5048,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1788,(R Z5803 u117 117),Z1788,Z1788⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7056 u74 74),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4424,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1104,(R Z5313 u93 93),Z1104,Z1104⟩,⟨(R u71 Z2021 71),Z6048,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3201 126),Z7313,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z577,Z4769,Z577,Z577⟩,⟨(R u84 Z1227 84),Z5438,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2299 46),Z6356,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3471,Z7659,Z3471,Z3471⟩⟩,⟨⟨Z758,Z4925,Z758,Z758⟩,⟨Z1584,(R Z5574 u93 93),Z1584,Z1584⟩,⟨(R Z2608 u122 122),(R (R (R Z6738 u28 28) u74 74) u92 92),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z800,Z4954,Z800,Z800⟩,⟨(R Z1654 u92 92),(R Z5621 u117 117),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2663,(R (R (R Z6846 u28 28) u52 52) u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4228,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,Z5216,Z958,Z958⟩,⟨(R u104 Z1850 104),(R (R Z5837 u63 63) u127 127),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u57 Z2939 57),(R (R (R Z7130 u28 28) u74 74) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4618 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1137 7),Z5344,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6144 u74 74),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3326,(R (R Z7444 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R Z649 u93 93),Z4808,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1336 u92 92) u122 122),Z5485,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2429,(R (R Z6456 u28 28) u92 92),Z2429,Z2429⟩,⟨Z3545,(R (R (R Z7746 u28 28) u52 52) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z4979,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),(R (R Z5642 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u84 Z2711 84),Z6925,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨Z294,Z4308,Z294,Z294⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z5246 u63 63) u127 127),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1893 u38 38),Z5860,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7203,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z497,(R (R Z4670 u63 63) u127 127),Z497,Z497⟩,⟨(R u71 Z1174 71),Z5391,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2214 u44 44),(R Z6228 u52 52),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3375,(R (R Z7525 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z692,(R Z4845 u117 117),Z692,Z692⟩,⟨(R Z1388 u92 92),(R (R Z5507 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u104 Z2489 104),(R (R Z6544 u28 28) u92 92),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z884,Z5034,Z884,Z884⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5697 u63 63) u127 127),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2828,(R (R Z6998 u28 28) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z325 71),(R Z4371 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5294 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z5988,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z7256 u28 28) u92 92),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z541,(R (R Z4731 u63 63) u127 127),Z541,Z541⟩,⟨Z1210,(R Z5423 u93 93),Z1210,Z1210⟩,⟨(R u108 Z2273 108),Z6300,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3428,(R (R (R Z7595 u28 28) u52 52) u92 92),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z725 7),(R Z4890 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1547 u93 93),(R (R (R Z5558 u63 63) u93 93) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2548 121),Z6652,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4100,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z908,(R (R Z5056 u63 63) u127 127),Z908,Z908⟩,⟨Z1808,(R (R Z5810 u63 63) u127 127),Z1808,Z1808⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7062 u74 74),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4453 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1110,Z5320,Z1110,Z1110⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z6064 u28 28) u92 92),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u126 Z3301 126),(R (R Z7333 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z4778,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨(R u57 Z1242 57),Z5447,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,Z6372,Z2336,Z2336⟩,⟨Z3495,(R (R Z7689 u28 28) u92 92),Z3495,Z3495⟩⟩,⟨⟨Z774,Z4931,Z774,Z774⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2613,Z6773,Z2613,Z2613⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z806,Z4960,Z806,Z806⟩,⟨(R Z1658 u92 92),Z5626,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2695,(R Z6892 u74 74),Z2695,Z2695⟩⟩,⟨⟨Z268,(R (R Z4249 u63 63) u127 127),Z268,Z268⟩,⟨(R u84 Z999 84),(R (R Z5221 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z5842 u63 63) u127 127),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u57 Z2947 57),(R (R (R Z7136 u28 28) u74 74) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4628,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),Z5349,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),Z6172,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3335,(R (R Z7450 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z653,(R Z4814 u93 93),Z653,Z653⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),(R Z5490 u117 117),(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R (R Z1340 u74 74) u92 92) u122 122)⟩,⟨(R Z2448 u127 127),Z6472,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3563,(R (R (R Z7752 u28 28) u52 52) u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z4986,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1715,(R Z5648 u117 117),Z1715,Z1715⟩,⟨(R (R Z2740 u54 54) u61 61),Z6937,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4316 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1027,(R (R Z5257 u63 63) u127 127),Z1027,Z1027⟩,⟨(R u102 Z1899 102),(R (R Z5868 u63 63) u127 127),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z3022 57),Z7227,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z514,(R Z4679 u117 117),Z514,Z514⟩,⟨Z1186,(R (R Z5402 u63 63) u127 127),Z1186,Z1186⟩,⟨(R u108 Z2220 108),Z6244,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3384,Z7546,Z3384,Z3384⟩⟩,⟨⟨(R (R Z703 u74 74) u110 110),Z4871,(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨(R Z1392 u92 92),(R Z5515 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u104 Z2500 104),(R (R Z6568 u28 28) u92 92),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3610⟩⟩,⟨⟨⟨Z88,Z4055,Z88,Z88⟩,⟨(R u84 Z892 84),(R Z5038 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1765,(R (R Z5706 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2837,Z7006,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z329 71),(R Z4396 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1079,(R Z5299 u117 117),Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z6008,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u108 Z3103 108),Z7275,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z546,Z4736,Z546,Z546⟩,⟨(R u84 Z1219 84),(R (R Z5427 u93 93) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6316,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3441,Z7617,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z740 71),Z4895,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1556,(R (R Z5562 u93 93) u117 117),Z1556,Z1556⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6704 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3651⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4108 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z928,Z5196,Z928,Z928⟩,⟨Z1816,Z5817,Z1816,Z1816⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z7073 u74 74),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4464,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1118,(R (R Z5326 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6092,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u126 Z3305 126),(R (R Z7353 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z615,Z4784,Z615,Z615⟩,⟨(R u57 Z1254 57),Z5451,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2346 u110 110),Z6400,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3503,(R (R (R Z7695 u28 28) u52 52) u92 92),Z3503,Z3503⟩⟩,⟨⟨Z780,Z4937,Z780,Z780⟩,⟨Z1614,(R Z5584 u93 93),Z1614,Z1614⟩,⟨(R Z2637 u52 52),Z6795,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z810,(R (R Z4965 u63 63) u127 127),Z810,Z810⟩,⟨(R u1 Z1668 1),Z5632,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u84 Z2701 84),Z6903,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R Z272 u38 38),Z4261,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u84 Z1006 84),(R Z5229 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1860,(R (R Z5851 u63 63) u127 127),Z1860,Z1860⟩,⟨(R u121 Z2956 121),(R Z7149 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z446,(R Z4636 u117 117),Z446,Z446⟩,⟨(R u71 Z1158 71),Z5358,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z6188,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,(R Z7459 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u46 Z659 46),(R (R (R Z4825 u63 63) u93 93) u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1364 u28 28),(R Z5495 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2452 u127 127),(R (R Z6496 u28 28) u92 92),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3569,(R (R (R Z7766 u28 28) u52 52) u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3895,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,(R (R Z5001 u63 63) u127 127),Z859,Z859⟩,⟨(R u106 Z1740 106),Z5675,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u126 Z2809 126),Z6953,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4341,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1041,(R (R Z5284 u63 63) u127 127),Z1041,Z1041⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5956,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u121 Z3046 121),Z7241,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,(R (R Z4692 u63 63) u127 127),Z519,Z519⟩,⟨Z1198,Z5409,Z1198,Z1198⟩,⟨(R u108 Z2224 108),Z6260,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3390,(R (R Z7578 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4882 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5525 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2515 57),Z6592,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4064,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,(R Z5043 u117 117),Z899,Z899⟩,⟨Z1771,Z5796,Z1771,Z1771⟩,⟨(R Z2851 u63 63),(R Z7020 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4411 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5306 u63 63) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6032 u74 74),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7297 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z557,(R Z4747 u117 117),Z557,Z557⟩,⟨Z1223,Z5431,Z1223,Z1223⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6340,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3447,(R (R Z7646 u28 28) u92 92),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4903 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1574,(R (R Z5568 u93 93) u117 117),Z1574,Z1574⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6719,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3663⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4191,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z941 u20 20),Z5203,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z5826,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u104 Z2914 104),(R Z7084 u74 74),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4496,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1124,(R Z5332 u93 93),Z1124,Z1124⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6108 u74 74),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z3318,Z7370,Z3318,Z3318⟩⟩,⟨⟨Z623,Z4792,Z623,Z623⟩,⟨(R u121 Z1276 121),Z5475,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6416,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3521,(R Z7716 u52 52),Z3521,Z3521⟩⟩,⟨⟨Z788,Z4943,Z788,Z788⟩,⟨Z1634,Z5591,Z1634,Z1634⟩,⟨Z2647,Z6818,Z2647,Z2647⟩,Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34899 ok34899)
