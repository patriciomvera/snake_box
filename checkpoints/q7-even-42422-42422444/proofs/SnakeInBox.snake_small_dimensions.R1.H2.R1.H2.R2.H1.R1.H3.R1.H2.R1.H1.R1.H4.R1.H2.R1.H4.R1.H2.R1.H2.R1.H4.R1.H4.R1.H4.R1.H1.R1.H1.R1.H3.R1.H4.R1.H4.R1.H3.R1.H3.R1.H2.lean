import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s20856 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98963160465432) (lf 155653) (lf 155653)) (node (lf 55528357404677) (lf 8043645209526441345082) (lf 55528357404677) (lf 55528357404677)) (node (lf 7449731147) (lf 7305586274501646270484) (lf 7449731147) (lf 7449731147)) (lf 3195211)) (node (node (lf 1155085) (lf 7084369465202851627036) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 8053981256) (lf 7449600047) (lf 7449600047)) (node (lf 14967070927) (lf 7231916392896497319958) (lf 14967070927) (lf 14967070927)) (lf 98965106622488)) (node (node (lf 29138736029715) (lf 100063611633708) (lf 29138736029715) (lf 29138736029715)) (node (lf 11437512780695877238806) (lf 6272568599774962565128) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 811091) (lf 7674728328156437577760) (lf 811091) (lf 811091)) (lf 837768496066019380)) (node (node (lf 88521223397517) (lf 98962757976116) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 1044942874816839688) (lf 5033730115) (lf 5033730115)) (node (lf 3162391) (lf 127556637884486) (lf 3162391) (lf 3162391)) (lf 6711476235))) (node (node (node (lf 1335435) (lf 105560230330392) (lf 1335435) (lf 1335435)) (node (lf 12282355879) (lf 102262098395194) (lf 12282355879) (lf 12282355879)) (node (lf 1712335) (lf 6493992585651732906004) (lf 1712335) (lf 1712335)) (lf 3457381)) (node (node (lf 1695883) (lf 8486367050803601473564) (lf 1695883) (lf 1695883)) (node (lf 62125695672337) (lf 119853881786458) (lf 62125695672337) (lf 62125695672337)) (node (lf 195719848542276) (lf 7674737329858134196246) (lf 195719848542276) (lf 195719848542276)) (lf 9060614168)) (node (node (lf 47830433718291) (lf 6711476268) (lf 47830433718291) (lf 47830433718291)) (node (lf 105565532897460) (lf 7305631303900850290696) (lf 105565532897460) (lf 105565532897460)) (node (lf 7986798647) (lf 7674728330355460833316) (lf 7986798647) (lf 7986798647)) (lf 98963563118603)) (node (node (lf 6375858207) (lf 1035926877187637300) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 6272559594774731063308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 3195173) (lf 1044949476047454278) (lf 3195173) (lf 3195173)) (lf 119853479051275))) (node (node (node (lf 9463472261) (lf 7517011992) (lf 9463472261) (lf 9463472261)) (node (lf 828759099600830600) (lf 105560230510656) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 52232641470487) (lf 127555698065428) (lf 52232641470487) (lf 52232641470487)) (lf 3482023)) (node (node (lf 3288604689) (lf 981870487385358364) (lf 3288604689) (lf 3288604689)) (node (lf 3959840787) (lf 8053981290) (lf 3959840787) (lf 3959840787)) (node (lf 131407143526599) (lf 7305703371390492999706) (lf 131407143526599) (lf 131407143526599)) (lf 85768618082315)) (node (node (lf 18143619751945) (lf 8053882924) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356244535) (lf 7231871349203642138632) (lf 35738356244535) (lf 35738356244535)) (node (lf 135255903944894) (lf 1044943976341749798) (lf 135255903944894) (lf 135255903944894)) (lf 100064618807350)) (node (node (lf 35736342700049) (lf 8486367065097252634678) (lf 35736342700049) (lf 35736342700049)) (node (lf 1035941177349128326) (lf 828750301761896460) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3211569) (lf 126451354222603))) (node (node (node (lf 1368199) (lf 1035913683047645212) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 119852807929928) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610245066907) (lf 828750302432985110) (lf 122610245066907) (lf 122610245066907)) (lf 3187075)) (node (node (lf 3422724115) (lf 98961818288172) (lf 3422724115) (lf 3422724115)) (node (lf 169328347742228) (lf 5903624711100845686792) (lf 169328347742228) (lf 169328347742228)) (node (lf 62129856929871) (lf 7305676353091263610912) (lf 62129856929871) (lf 62129856929871)) (lf 9328721964)) (node (node (lf 120409073868947) (lf 837768492509249588) (lf 120409073868947) (lf 120409073868947)) (node (lf 7084410014100092207262) (lf 7674638242969750470664) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 3293449) (lf 7453376415266868084784) (lf 3293449) (lf 3293449)) (lf 105562176667712)) (node (node (lf 3422871587) (lf 100063611895862) (lf 3422871587) (lf 3422871587)) (node (lf 1712331) (lf 127555697999884) (lf 1712331) (lf 1712331)) (lf 3309887) (lf 98959536521240)))) (node (node (node (node (lf 286739) (lf 100062269456408) (lf 286739) (lf 286739)) (node (lf 10773348927598900822020) (lf 981886979388538938) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16040730831) (lf 6272586620770541846548) (lf 16040730831) (lf 16040730831)) (lf 3359063)) (node (node (lf 10537279629) (lf 8486322014807327686684) (lf 10537279629) (lf 10537279629)) (node (lf 16040468655) (lf 119854284357718) (lf 16040468655) (lf 16040468655)) (node (lf 14899871904) (lf 882806692101259286) (lf 14899871904) (lf 14899871904)) (lf 102263909990424)) (node (node (lf 10182728842672787832836) (lf 102261292744748) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015777091735) (lf 7305586267904576503816) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023651) (lf 7674737335355692335136) (lf 2023651) (lf 2023651)) (lf 98965375221812)) (node (node (lf 87971467575444) (lf 98964100153396) (lf 87971467575444) (lf 87971467575444)) (node (lf 5570617411) (lf 1044943974328483848) (lf 5570617411) (lf 5570617411)) (node (lf 3408153) (lf 130857454469230) (lf 3408153) (lf 3408153)) (lf 9060614216))) (node (node (node (lf 1597603) (lf 6711476248) (lf 1597603) (lf 1597603)) (node (lf 12416508069) (lf 102262635315258) (lf 12416508069) (lf 12416508069)) (node (lf 5839151171) (lf 6494001592850987663380) (lf 5839151171) (lf 5839151171)) (lf 3424615)) (node (node (lf 1433759) (lf 85767678918684) (lf 1433759) (lf 1433759)) (node (lf 11216124835161333678096) (lf 119854284488794) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 195719848296484) (lf 6051252716781923729434) (lf 195719848296484) (lf 195719848296484)) (lf 85771235459100)) (node (node (lf 47832446984211) (lf 6711590956) (lf 47832446984211) (lf 47832446984211)) (node (lf 1414164371814629402) (lf 1044923083607244808) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16577781943) (lf 7305703377987562766374) (lf 16577781943) (lf 16577781943)) (lf 98965375615028)) (node (node (lf 14966595743) (lf 1035926877456089140) (lf 14966595743) (lf 14966595743)) (node (lf 1614019) (lf 7453151215494289850380) (lf 1614019) (lf 1614019)) (node (lf 3211559) (lf 1071984268622544976) (lf 3211559) (lf 3211559)) (lf 119853881704459))) (node (node (node (lf 10000375941) (lf 126451891093528) (lf 10000375941) (lf 10000375941)) (node (lf 1044936280432230536) (lf 8486484164185122619456) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 65427317907479) (lf 7453376399873705295892) (lf 65427317907479) (lf 65427317907479)) (lf 3424627)) (node (node (lf 10805715085) (lf 85769423978524) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 6051162634893771505672) (lf 12148170899) (lf 12148170899)) (node (lf 8781695141208057757862) (lf 7453376403172240179226) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 85769020735499)) (node (node (lf 1261025489527668744) (lf 8053981228) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 35738356211743) (lf 1044926382142177288) (lf 35738356211743) (lf 35738356211743)) (node (lf 3293443) (lf 891813892698193962) (lf 3293443) (lf 3293443)) (lf 981886982408585274)) (node (node (lf 10805829789) (lf 100061330079798) (lf 10805829789) (lf 10805829789)) (node (lf 44535120437257) (lf 7305649320498383061004) (lf 44535120437257) (lf 44535120437257)) (lf 3424565) (lf 9060679786))) (node (node (node (lf 40133852274697) (lf 6715425576528734748700) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351106279510458404) (lf 119853479051336) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 120410617757850) (lf 828752501456273430) (lf 120410617757850) (lf 120410617757850)) (lf 9059893259)) (node (node (lf 5570224147) (lf 98963160465452) (lf 5570224147) (lf 5570224147)) (node (lf 101167217918100) (lf 828743704423596040) (lf 101167217918100) (lf 101167217918100)) (node (lf 61030076833871) (lf 7453277327278972731424) (lf 61030076833871) (lf 61030076833871)) (lf 6711246859)) (node (node (lf 8043618172539877081226) (lf 837768493851426868) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028256) (lf 882806691161735176) (lf 175926223028256) (lf 175926223028256)) (node (lf 3293453) (lf 8191291214212866113584) (lf 3293453) (lf 3293453)) (lf 1035933474257109003)) (node (node (lf 12013838499) (lf 981884782378696758) (lf 12013838499) (lf 12013838499)) (node (lf 1712325) (lf 7453376395475658784780) (lf 1712325) (lf 1712325)) (lf 3440961) (lf 119852807585816)))) (node (node (node (node (lf 1138821) (lf 100063611633688) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 102262635036730) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 6272613642368306118676) (lf 14966972615) (lf 14966972615)) (lf 3473755)) (node (node (lf 81605370723245044590002182) (lf 7084387479601361141788) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 8053882966) (lf 12819226791) (lf 12819226791)) (node (lf 6778806339) (lf 1071957876451164182) (lf 6778806339) (lf 6778806339)) (lf 119855827861528)) (node (node (lf 10537312403) (lf 102262634922028) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 1044917586049024008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1859763) (lf 1044949473497317408) (lf 1859763) (lf 1859763)) (lf 981883683873701940)) (node (node (lf 1302559) (lf 98963160743988) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 8191291192222633558024) (lf 13624713411) (lf 13624713411)) (node (lf 3244315) (lf 8191246189211708604484) (lf 3244315) (lf 3244315)) (lf 119856096297046))) (node (node (node (lf 2483101701) (lf 6711590936) (lf 2483101701) (lf 2483101701)) (node (lf 15637815461) (lf 105559827742784) (lf 15637815461) (lf 15637815461)) (node (lf 1728659) (lf 7010528441314304147476) (lf 1728659) (lf 1728659)) (lf 3441003)) (node (node (lf 1187857) (lf 85769021095964) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 126451354222692) (lf 1466419) (lf 1466419)) (node (lf 61029808136231) (lf 1044923084815204378) (lf 61029808136231) (lf 61029808136231)) (lf 864776894657298443)) (node (node (lf 84023517546408279781031942) (lf 8053768236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911211163) (lf 828752500516749320) (lf 105015911211163) (lf 105015911211163)) (node (lf 3080313) (lf 127555698212902) (lf 3080313) (lf 3080313)) (lf 981884783385329718)) (node (node (lf 12819095703) (lf 98964100481076) (lf 12819095703) (lf 12819095703)) (node (lf 47834058006599) (lf 7305586270103599759372) (lf 47834058006599) (lf 47834058006599)) (lf 3162411) (lf 126450683117579))) (node (node (node (lf 13221798021) (lf 810733698323677212) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 1035933474257403968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12618104419007622332438) (lf 7674755343157132083220) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3252619)) (node (node (lf 11879456905) (lf 1035913684256079900) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 828739306377019400) (lf 12550824099) (lf 12550824099)) (node (lf 1908966) (lf 7674584212968361459744) (lf 1908966) (lf 1908966)) (lf 98959536521227)) (node (node (lf 85231410240267290920763402) (lf 8043600170231632674868) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575607) (lf 7305676339897124077576) (lf 12953575607) (lf 12953575607)) (node (lf 3482023) (lf 1044949474168406058) (lf 3482023) (lf 3482023)) (lf 102263910334522)) (node (node (lf 12953329821) (lf 100062672257078) (lf 12953329821) (lf 12953329821)) (node (lf 1477224663142137864) (lf 828755799320117260) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3408183) (lf 85764859985944))) (node (node (node (lf 106507) (lf 810733700605444124) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 126450683117640) (lf 3288719403) (lf 3288719403)) (node (lf 52232909938767) (lf 828753600967917590) (lf 52232909938767) (lf 52232909938767)) (lf 9060515851)) (node (node (lf 14161191059) (lf 864791188308672556) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 7453151213295266594824) (lf 1499191) (lf 1499191)) (node (lf 131407076245678) (lf 882806692772347936) (lf 131407076245678) (lf 131407076245678)) (lf 9329000492)) (node (node (lf 2214830107) (lf 864790090273521716) (lf 2214830107) (lf 2214830107)) (node (lf 106115691389089) (lf 999900281473581064) (lf 106115691389089) (lf 106115691389089)) (node (lf 3244303) (lf 127556101013566) (lf 3244303) (lf 3244303)) (lf 105562176946240)) (node (node (lf 15235080355) (lf 100063612010550) (lf 15235080355) (lf 15235080355)) (node (lf 114362766885004) (lf 5682272796012252938260) (lf 114362766885004) (lf 114362766885004)) (lf 3457347) (lf 8053424152)))) (node (node (node (node (lf 1204359) (lf 105557948629016) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 8486484160886587736122) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62127843434569) (lf 7674566191972782178324) (lf 62127843434569) (lf 62127843434569)) (lf 3514795)) (node (node (lf 1433745) (lf 837755300651417628) (lf 1433745) (lf 1433745)) (node (lf 35737416622125) (lf 7517061206) (lf 35737416622125) (lf 35737416622125)) (node (lf 7181459523) (lf 7674728322658879438870) (lf 7181459523) (lf 7181459523)) (lf 126452897726488)) (node (node (lf 12147990677) (lf 105560230330412) (lf 12147990677) (lf 12147990677)) (node (lf 106115288719541) (lf 6125039683181291503624) (lf 106115288719541) (lf 106115288719541)) (node (lf 8121147495) (lf 1044931881579446308) (lf 8121147495) (lf 8121147495)) (lf 98963160465415)) (node (node (lf 2080595991) (lf 8486484157588052852788) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 5534689831825006821388) (lf 14161600707) (lf 14161600707)) (node (lf 3178785) (lf 1044957172494745668) (lf 3178785) (lf 3178785)) (lf 7114244107))) (node (node (node (lf 4630618117) (lf 119853881704472) (lf 4630618117) (lf 4630618117)) (node (lf 12416589961) (lf 105561169920064) (lf 12416589961) (lf 12416589961)) (node (lf 1728661) (lf 7674638249566820237332) (lf 1728661) (lf 1728661)) (lf 3375473)) (node (node (lf 5435957261) (lf 1035913683047989276) (lf 5435957261) (lf 5435957261)) (node (lf 3557187603) (lf 8053981284) (lf 3557187603) (lf 3557187603)) (node (lf 131407277777123) (lf 7305658335394219212826) (lf 131407277777123) (lf 131407277777123)) (lf 85771235688476)) (node (node (lf 819742003734659206) (lf 119854821228588) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466155389082) (lf 1044925282630533128) (lf 104466155389082) (lf 104466155389082)) (node (lf 16510730462) (lf 8191237165519779430438) (lf 16510730462) (lf 16510730462)) (lf 100062269456395)) (node (node (lf 35736342749213) (lf 864791188845625398) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217821735768159698950) (lf 6272586616372495335436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3440941) (lf 9060679780))) (node (node (node (lf 319495) (lf 85766739165212) (lf 319495) (lf 319495)) (node (lf 837765199679471754) (lf 1035933474525855808) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6376087579) (lf 6272586621870053474326) (lf 6376087579) (lf 6376087579)) (lf 3449251)) (node (node (lf 14027202705) (lf 819754091852234796) (lf 14027202705) (lf 14027202705)) (node (lf 29140480991253) (lf 7674476113383164837896) (lf 29140480991253) (lf 29140480991253)) (node (lf 1630363545428901930) (lf 7674593220167616217120) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 102258474057739)) (node (node (lf 120407194837147) (lf 819754095744565300) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 828759097586614280) (lf 12819325103) (lf 12819325103)) (node (lf 3178761) (lf 7305793455477668479024) (lf 3178761) (lf 3178761)) (lf 102263642062906)) (node (node (lf 2885984291) (lf 100062269718582) (lf 2885984291) (lf 2885984291)) (node (lf 14698537163) (lf 7305703363693911605260) (lf 14698537163) (lf 14698537163)) (lf 3440955) (lf 1035913683047514136))) (node (node (node (lf 1155211) (lf 810733701947621404) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 126450951569480) (lf 3154468903) (lf 3154468903)) (node (lf 1827035) (lf 7305676347593705472022) (lf 1827035) (lf 1827035)) (lf 85771235328024)) (node (node (lf 12013756563) (lf 100062269456428) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 8781316786604770230280) (lf 65424633159703) (lf 65424633159703)) (node (lf 1657386792661942320) (lf 7305766425083811184672) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 9329115180)) (node (node (lf 2214830093) (lf 864790091615698996) (lf 2214830093) (lf 2214830093)) (node (lf 106115624272032) (lf 7305793433487435923464) (lf 106115624272032) (lf 106115624272032)) (node (lf 3358995) (lf 127556503666756) (lf 3358995) (lf 3358995)) (lf 119855827861576)) (node (node (lf 29140078338083) (lf 100063075188790) (lf 29140078338083) (lf 29140078338083)) (node (lf 6376005711) (lf 6272568606372032331796) (lf 6376005711) (lf 6376005711)) (lf 3342663) (lf 98960878764056))))) (node (node (node (node (node (lf 286725) (lf 98963563118616) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 864793389747929146) (lf 55528894275589) (lf 55528894275589)) (node (lf 6375989319) (lf 7674521155976508391444) (lf 6375989319) (lf 6375989319)) (lf 3342667)) (node (node (lf 80999653353768227677749252) (lf 819740898920677404) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 119853479051350) (lf 11879702699) (lf 11879702699)) (node (lf 1827025) (lf 7305703369191469744150) (lf 1827025) (lf 1827025)) (lf 98959536357387)) (node (node (lf 29139004465171) (lf 102259413696556) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503480342) (lf 6493929528659879837704) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 811059) (lf 8191237162221244547104) (lf 811059) (lf 811059)) (lf 864790088797028363)) (node (node (lf 86322065875085) (lf 1035926877187407924) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570601027) (lf 7453376393276635529224) (lf 5570601027) (lf 5570601027)) (node (lf 3227927) (lf 999913478834339920) (lf 3227927) (lf 3227927)) (lf 9328951368))) (node (node (node (lf 1597579) (lf 105560632983576) (lf 1597579) (lf 1597579)) (node (lf 15503646887) (lf 102262635266106) (lf 15503646887) (lf 15503646887)) (node (lf 1712273) (lf 7305649324896429572116) (lf 1712273) (lf 1712273)) (lf 3539301)) (node (node (lf 1302663) (lf 864776897476165660) (lf 1302663) (lf 1302663)) (node (lf 62126769446929) (lf 119854284439642) (lf 62126769446929) (lf 62126769446929)) (node (lf 195719848542244) (lf 8191246163922941165590) (lf 195719848542244) (lf 195719848542244)) (lf 9060679704)) (node (node (lf 30238650343447) (lf 7516782636) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 7453205256490795139080) (lf 1531963) (lf 1531963)) (node (lf 7986667575) (lf 7674737337554715590692) (lf 7986667575) (lf 7986667575)) (lf 98965375549492)) (node (node (lf 10805829787) (lf 98963160858676) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 6493920523659648335884) (lf 1613893) (lf 1613893)) (node (lf 3227941) (lf 1044957172628963398) (lf 3227941) (lf 3227941)) (lf 119856096378970))) (node (node (node (lf 10000343173) (lf 8053882904) (lf 10000343173) (lf 10000343173)) (node (lf 1044936280432230564) (lf 105560633163840) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 47834326425623) (lf 7674701299961603538964) (lf 47834326425623) (lf 47834326425623)) (lf 3539313)) (node (node (lf 5436088337) (lf 981870488727535644) (lf 5436088337) (lf 5436088337)) (node (lf 12282405043) (lf 5460866824533992112136) (lf 12282405043) (lf 12282405043)) (node (lf 131407143526567) (lf 891813891624452122) (lf 131407143526567) (lf 131407143526567)) (lf 85771235917852)) (node (node (lf 1261025489527685140) (lf 126450951569452) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35738356244527) (lf 7305658325498614562824) (lf 35738356244527) (lf 35738356244527)) (node (lf 3162371) (lf 8191291208715307974694) (lf 3162371) (lf 3162371)) (lf 102263641669690)) (node (node (lf 10625473221738958618640) (lf 864791191127326774) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 44535120453701) (lf 7305631306099873546252) (lf 44535120453701) (lf 44535120453701)) (lf 3309873) (lf 126451891093515))) (node (node (node (lf 1630343) (lf 85769020866588) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 6711590984) (lf 26941055131661) (lf 26941055131661)) (node (lf 122060489244874) (lf 7231844335302459260950) (lf 122060489244874) (lf 122060489244874)) (lf 3219847)) (node (node (lf 5570207763) (lf 981883680853491756) (lf 5570207763) (lf 5570207763)) (node (lf 101716973740181) (lf 6051198663690790535176) (lf 101716973740181) (lf 101716973740181)) (node (lf 62129856929839) (lf 1044928582776078368) (lf 62129856929839) (lf 62129856929839)) (lf 9060401196)) (node (node (lf 6862900449933387776138) (lf 8043618184630142189620) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 8191147077034557440008) (lf 1581121) (lf 1581121)) (node (lf 3178765) (lf 7674737344151785357360) (lf 3178765) (lf 3178765)) (lf 981890277923356679)) (node (node (lf 6644097059) (lf 981884781036519478) (lf 6644097059) (lf 6644097059)) (node (lf 1663173) (lf 7305766414088694906892) (lf 1663173) (lf 1663173)) (lf 3350935) (lf 100059182366744)))) (node (node (node (node (lf 548883) (lf 1035927976698888216) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 102261292859450) (lf 12148056227) (lf 12148056227)) (node (lf 13893198023) (lf 6493947549655459119124) (lf 13893198023) (lf 13893198023)) (lf 3408215)) (node (node (lf 10537246853) (lf 819740901202378780) (lf 10537246853) (lf 10537246853)) (node (lf 11745452199) (lf 126450683117654) (lf 11745452199) (lf 11745452199)) (node (lf 1859683) (lf 891813891356016662) (lf 1859683) (lf 1859683)) (lf 105562176487448)) (node (node (lf 10182836929063844724740) (lf 1035930175722176556) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015642841255) (lf 7453160220494521352200) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 8191246169420499304480) (lf 2023635) (lf 2023635)) (lf 98961818288135)) (node (node (lf 87971467575436) (lf 981883680853770292) (lf 87971467575436) (lf 87971467575436)) (node (lf 6644359235) (lf 8781541966586139164680) (lf 6644359235) (lf 6644359235)) (node (lf 3490073) (lf 1044943977952362558) (lf 3490073) (lf 3490073)) (lf 9329049672))) (node (node (node (lf 7158066364012550996100) (lf 7114129432) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532105) (lf 102262635364410) (lf 11208532105) (lf 11208532105)) (node (lf 5839151123) (lf 7305658332095684329492) (lf 5839151123) (lf 5839151123)) (lf 3457383)) (node (node (lf 1695903) (lf 981870486714122268) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 119854821359706) (lf 12953460911) (lf 12953460911)) (node (lf 1892455) (lf 6272613645666841002010) (lf 1892455) (lf 1892455)) (lf 810733704162213916)) (node (node (lf 84022336846697872777953286) (lf 126450683002924) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1414164371814563866) (lf 6125057697579801018376) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 25233924214) (lf 882806693175001126) (lf 25233924214) (lf 25233924214)) (lf 837769595577647158)) (node (node (lf 10671579287) (lf 1035926878395613236) (lf 10671579287) (lf 10671579287)) (node (lf 1613957) (lf 7674512144379207122956) (lf 1613957) (lf 1613957)) (lf 3227943) (lf 119856096428122))) (node (node (node (lf 13221601413) (lf 7517061144) (lf 13221601413) (lf 13221601413)) (node (lf 1044936280432214152) (lf 981890278997311552) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 65426780905495) (lf 7674737328758622568468) (lf 65426780905495) (lf 65426780905495)) (lf 3473779)) (node (node (lf 11879456909) (lf 85769960849436) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 6124949611188743929864) (lf 12550856883) (lf 12550856883)) (node (lf 9076843046387410583718) (lf 1044943975536443418) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 85771235967004)) (node (node (lf 1269787) (lf 6863008549512073887796) (lf 1269787) (lf 1269787)) (node (lf 11732412989545260630046) (lf 6494019600652427411464) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 3318163) (lf 909828291207708714) (lf 3318163) (lf 3318163)) (lf 981886982677020730)) (node (node (lf 12953329823) (lf 981884780365283382) (lf 12953329823) (lf 12953329823)) (node (lf 1477224663142154308) (lf 1044925282898968588) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3473717) (lf 8053932043))) (node (node (node (lf 9739988966106397196292) (lf 6862999529118679597084) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351106279510458380) (lf 119853881704520) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 745501) (lf 7231862349700968775702) (lf 745501) (lf 745501)) (lf 100064618266635)) (node (node (lf 82814444134824463330082835) (lf 98963563118636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 828761849185206420) (lf 7010429355525432049672) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 61030076833839) (lf 7674638256163890004000) (lf 61030076833839) (lf 61030076833839)) (lf 9328951340)) (node (node (lf 1286173) (lf 837768494254080052) (lf 1286173) (lf 1286173)) (node (lf 1441187619047604256) (lf 891813890416492552) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 3326221) (lf 1044949474571059248) (lf 3326221) (lf 3326221)) (lf 105560230330375)) (node (node (lf 15235063971) (lf 1035927976699265078) (lf 15235063971) (lf 15235063971)) (node (lf 14027366541) (lf 7674737324360576057356) (lf 14027366541) (lf 14027366541)) (lf 3473729) (lf 6711246872)))) (node (node (node (node (lf 1204357) (lf 102259413696536) (lf 1204357) (lf 1204357)) (node (lf 30239724199971) (lf 981886979388653626) (lf 30239724199971) (lf 30239724199971)) (node (lf 16040714439) (lf 6493974571253223391252) (lf 16040714439) (lf 16040714439)) (lf 3178845)) (node (node (lf 1187979) (lf 837755297430192156) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 126450951569494) (lf 16040452263) (lf 16040452263)) (node (lf 6778806307) (lf 7305766419586253045782) (lf 6778806307) (lf 6778806307)) (lf 119856096296984)) (node (node (lf 12147925139) (lf 105557948629036) (lf 12147925139) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 828747002958528520) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728691) (lf 7305658340891777351716) (lf 1728691) (lf 1728691)) (lf 981883684142137396)) (node (node (lf 2214846487) (lf 98963563397172) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 1044949471886704648) (lf 14161584323) (lf 14161584323)) (node (lf 3277083) (lf 1044943978355015748) (lf 3277083) (lf 3277083)) (lf 6711590923))) (node (node (node (lf 4630585349) (lf 7114244120) (lf 4630585349) (lf 4630585349)) (node (lf 12416491657) (lf 1035933474257174592) (lf 12416491657) (lf 12416491657)) (node (lf 14698569923) (lf 7010555462912068419604) (lf 14698569923) (lf 14698569923)) (lf 3457387)) (node (node (lf 1140957193) (lf 85769423749148) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 126451891093604) (lf 3691421747) (lf 3691421747)) (node (lf 65427854647335) (lf 6272631660065350516762) (lf 65427854647335) (lf 65427854647335)) (lf 85766739034119)) (node (node (lf 86871553228934) (lf 119853479051308) (lf 86871553228934) (lf 86871553228934)) (node (lf 102816351084699) (lf 7231862342004387381256) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577847487) (lf 7305766428382346068006) (lf 16577847487) (lf 16577847487)) (lf 981884783653765174)) (node (node (lf 14966579351) (lf 837769592960401462) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 7674521151578461880332) (lf 56630151028807) (lf 56630151028807)) (lf 3195179) (lf 7114358795))) (node (node (node (lf 1105927) (lf 819740897712635932) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 105560230625344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856248573974) (lf 8191291198819703324692) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3375481)) (node (node (lf 14026940553) (lf 85769424027676) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 7231754255613330292744) (lf 12550824083) (lf 12550824083)) (node (lf 61030076604459) (lf 828753601639006240) (lf 61030076604459) (lf 61030076604459)) (lf 98965375057964)) (node (node (lf 85232590957989897410068490) (lf 819754094939258932) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575599) (lf 7674611221371986198536) (lf 12953575599) (lf 12953575599)) (node (lf 3514795) (lf 891813893100847152) (lf 3514795) (lf 3514795)) (lf 1035930175722176523)) (node (node (lf 12953329809) (lf 100063074910262) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 7305676342096147333132) (lf 1663051) (lf 1663051)) (lf 3522871) (lf 864776894657298456))) (node (node (node (lf 221195) (lf 8043591149838238384156) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 7114358856) (lf 3288719399) (lf 3288719399)) (node (lf 1576312102422429726) (lf 7231871356900223533078) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 9060565003)) (node (node (lf 10403111059) (lf 100060390408236) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680295) (lf 7674512142180183867400) (lf 34638307680295) (lf 34638307680295)) (node (lf 62129856716849) (lf 891813892027105312) (lf 62129856716849) (lf 62129856716849)) (lf 8053424135)) (node (node (lf 15944730714125) (lf 8043645206227906461748) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 127555697967112) (lf 106115691323553) (lf 106115691323553)) (node (lf 3260687) (lf 891820490707484740) (lf 3260687) (lf 3260687)) (lf 105562445381696)) (node (node (lf 15235113123) (lf 1035927976967716918) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 5903633724897170210836) (lf 1695823) (lf 1695823)) (lf 3162439) (lf 819754091852234776)))) (node (node (node (node (lf 1335431) (lf 981890277923356696) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 981886980865081402) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62127843385361) (lf 1044923084412551188) (lf 62127843385361) (lf 62127843385361)) (lf 3375461)) (node (node (lf 1695889) (lf 864776895194464284) (lf 1695889) (lf 1695889)) (node (lf 62126769446959) (lf 8053932118) (lf 62126769446959) (lf 62126769446959)) (node (lf 15504007363) (lf 8191237156723686408214) (lf 15504007363) (lf 15504007363)) (lf 7113736199)) (node (node (lf 12147925125) (lf 105560632983596) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 6493974564656153624584) (lf 12416639157) (lf 12416639157)) (node (lf 8121147479) (lf 127555698196516) (lf 8121147479) (lf 8121147479)) (lf 98965107064884)) (node (node (lf 4228112411) (lf 981883681927544884) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 5682263784414951669772) (lf 15235342531) (lf 15235342531)) (node (lf 3211553) (lf 7674755370644922777670) (lf 3211553) (lf 3211553)) (lf 9060614230))) (node (node (node (lf 2483200005) (lf 119854284357656) (lf 2483200005) (lf 2483200005)) (node (lf 15637881009) (lf 981890277923536960) (lf 15637881009) (lf 15637881009)) (node (lf 1613973) (lf 1044931880505704468) (lf 1613973) (lf 1613973)) (lf 3408241)) (node (node (lf 2214731785) (lf 85769021210652) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 126451354255462) (lf 3959873587) (lf 3959873587)) (node (lf 135805726957799) (lf 6494019610548032061466) (lf 135805726957799) (lf 135805726957799)) (lf 85770967367708)) (node (node (lf 18143619768341) (lf 126450683117612) (lf 18143619768341) (lf 18143619768341)) (node (lf 102816283967642) (lf 6272640657369000624136) (lf 102816283967642) (lf 102816283967642)) (node (lf 16510730430) (lf 7453376409769309945894) (lf 16510730430) (lf 16510730430)) (lf 1035927978913873974)) (node (node (lf 35736342749209) (lf 864791189785149494) (lf 35736342749209) (lf 35736342749209)) (node (lf 113263053914246) (lf 6493947545257412608012) (lf 113263053914246) (lf 113263053914246)) (lf 3457325) (lf 8053882891))) (node (node (node (lf 581639) (lf 85767678689308) (lf 581639) (lf 581639)) (node (lf 95668988559498) (lf 1035933475465379904) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107521051) (lf 7305604289999667413014) (lf 6107521051) (lf 6107521051)) (lf 3473785)) (node (node (lf 7674638256168252833928) (lf 837768490630152236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169328347856932) (lf 8190984947447971807240) (lf 169328347856932) (lf 169328347856932)) (node (lf 1630361895557480490) (lf 8191102054232423186464) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 102263909990444)) (node (node (lf 102814874558611) (lf 819754096281436212) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325087) (lf 7231916385199915925512) (lf 12819325087) (lf 12819325087)) (node (lf 3211529) (lf 7674728336952530599984) (lf 3211529) (lf 3211529)) (lf 102263910498362)) (node (node (lf 3422855203) (lf 1035927976699150390) (lf 3422855203) (lf 3422855203)) (node (lf 14698504387) (lf 1044931879968833548) (lf 14698504387) (lf 14698504387)) (lf 3473723) (lf 85769020735512))) (node (node (node (lf 1269899) (lf 810733702350274588) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 126451891093576) (lf 4228243499) (lf 4228243499)) (node (lf 14967070879) (lf 7453250300183650320406) (lf 14967070879) (lf 14967070879)) (lf 9060057112)) (node (node (lf 14161240211) (lf 1035927976698888236) (lf 14161240211) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 5903633718300100444168) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 202317723467824) (lf 1044939577892519968) (lf 202317723467824) (lf 202317723467824)) (lf 819754091852234759)) (node (node (lf 1946329101) (lf 864790092018352180) (lf 1946329101) (lf 1946329101)) (node (lf 106115624206496) (lf 7453367386077380771848) (lf 106115624206496) (lf 106115624206496)) (node (lf 3178773) (lf 909835988728627270) (lf 3178773) (lf 3178773)) (lf 119856096297032)) (node (node (lf 55528357404707) (lf 100063612059702) (lf 55528357404707) (lf 55528357404707)) (node (lf 7449747535) (lf 6493929535256949604372) (lf 7449747535) (lf 7449747535)) (lf 3457353) (lf 98961818288152))))) (node (node (node (node (node (lf 286731) (lf 98964099989528) (lf 286731) (lf 286731)) (node (lf 10773132750418740527108) (lf 864793391090106426) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7449731143) (lf 1044917586854330388) (lf 7449731143) (lf 7449731143)) (lf 3178833)) (node (node (lf 9887580933094851559428) (lf 819740899860201500) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702695) (lf 1035947767908483158) (lf 11879702695) (lf 11879702695)) (node (lf 1826977) (lf 7674638250666331865110) (lf 1826977) (lf 1826977)) (lf 100064618266648)) (node (node (lf 29139004497941) (lf 102260353220652) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091763) (lf 828744803935240200) (lf 105015777091763) (lf 105015777091763)) (node (lf 679987) (lf 1044942876427452448) (lf 679987) (lf 679987)) (lf 864790093830291508)) (node (node (lf 88521223348365) (lf 98963160629300) (lf 88521223348365) (lf 88521223348365)) (node (lf 6644342851) (lf 7674737322161552801800) (lf 6644342851) (lf 6644342851)) (node (lf 3277079) (lf 127557308973136) (lf 3277079) (lf 3277079)) (lf 126452897726536))) (node (node (node (lf 1335443) (lf 105561169854488) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 1035930175990972474) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728595) (lf 7674584206371291693076) (lf 1728595) (lf 1728595)) (lf 3359079)) (node (node (lf 1433735) (lf 864776897878818844) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 119854821310554) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1603336999258325028) (lf 1044943975268007958) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 9329115160)) (node (node (lf 47830836387863) (lf 8053653548) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638576050203) (lf 7674566185375712411656) (lf 34638576050203) (lf 34638576050203)) (node (lf 2023655) (lf 1044943976207532068) (lf 2023655) (lf 2023655)) (lf 98965107179572)) (node (node (lf 10805829783) (lf 98963563511860) (lf 10805829783) (lf 10805829783)) (node (lf 55530236715075) (lf 7010429357724455305228) (lf 55530236715075) (lf 55530236715075)) (node (lf 3309861) (lf 1071984267951456326) (lf 3309861) (lf 3309861)) (lf 1035947767908483083))) (node (node (node (lf 11074084997) (lf 126450951569432) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881714614408) (lf 105561170034752) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 65427317907527) (lf 7305793440084505690132) (lf 65427317907527) (lf 65427317907527)) (lf 3359091)) (node (node (lf 5436219409) (lf 1035913683048103964) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 5534653800828964536328) (lf 12550840499) (lf 12550840499)) (node (lf 135805726941383) (lf 127555698114586) (lf 135805726941383) (lf 135805726941383)) (lf 1035913685531148316)) (node (node (lf 1261021641035644936) (lf 126451891093548) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35738356244511) (lf 7674593206973476683784) (lf 35738356244511) (lf 35738356244511)) (node (lf 3195139) (lf 7305703380186586021930) (lf 3195139) (lf 3195139)) (lf 102263910105146)) (node (node (lf 10625612834976808763408) (lf 864791191529979958) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 40136939708425) (lf 7674566187574735667212) (lf 40136939708425) (lf 40136939708425)) (lf 3375413) (lf 126453166309478))) (node (node (node (lf 1122313) (lf 85769423519772) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 7516897352) (lf 24741897609229) (lf 24741897609229)) (node (lf 122060489244826) (lf 7305631311597431685142) (lf 122060489244826) (lf 122060489244826)) (lf 3416479)) (node (node (lf 1812127763) (lf 98962757812268) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 6124985639985762959368) (lf 101716973625493) (lf 101716973625493)) (node (lf 62129856897103) (lf 7231916398394055458848) (lf 62129856897103) (lf 62129856897103)) (lf 9328836652)) (node (node (lf 8043492070650799079562) (lf 837768493448773684) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356162593) (lf 1044931879700398088) (lf 35738356162593) (lf 35738356162593)) (node (lf 3195149) (lf 8191246178216592326704) (lf 3195149) (lf 3195149)) (lf 105559827677195)) (node (node (lf 11208532131) (lf 981884781439172662) (lf 11208532131) (lf 11208532131)) (node (lf 13624713357) (lf 7305793435686459179020) (lf 13624713357) (lf 13624713357)) (lf 3375425) (lf 102258474057752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100062672109592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 102261695512634) (lf 12148056197) (lf 12148056197)) (node (lf 14966972619) (lf 6051252713483388846100) (lf 14966972619) (lf 14966972619)) (lf 3490135)) (node (node (lf 702640716170477700) (lf 819740901605031964) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819226795) (lf 7114358870) (lf 12819226795) (lf 12819226795)) (node (lf 6913040483) (lf 936849887629803542) (lf 6913040483) (lf 6913040483)) (lf 9060286488)) (node (node (lf 10182836931262867980292) (lf 102261695397932) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 7674521149379438624776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023603) (lf 1044943975939096608) (lf 2023603) (lf 2023603)) (lf 98965106901044)) (node (node (lf 86321998758028) (lf 98962758090804) (lf 86321998758028) (lf 86321998758028)) (node (lf 97322144410151951708749891) (lf 8191264170624869285896) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 3522841) (lf 1044949475510583358) (lf 3522841) (lf 3522841)) (lf 9060679752))) (node (node (node (lf 872488965) (lf 7516782616) (lf 872488965) (lf 872488965)) (node (lf 12416589989) (lf 105558888218688) (lf 12416589989) (lf 12416589989)) (node (lf 1794259) (lf 7674593213570546450452) (lf 1794259) (lf 1794259)) (lf 3359083)) (node (node (lf 1695919) (lf 85768618442780) (lf 1695919) (lf 1695919)) (node (lf 12953460881) (lf 119854821408858) (lf 12953460881) (lf 12953460881)) (node (lf 61029808365607) (lf 6493974574551758274586) (lf 61029808365607) (lf 61029808365607)) (lf 819740903416971292)) (node (node (lf 84023517438318590189256710) (lf 7114244140) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1414162721943142426) (lf 6272631650169745866760) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 25233924214) (lf 891813892429758502) (lf 25233924214) (lf 25233924214)) (lf 100064618414134)) (node (node (lf 12819095707) (lf 98963563561012) (lf 12819095707) (lf 12819095707)) (node (lf 47833655337027) (lf 5682272791614206427148) (lf 47833655337027) (lf 47833655337027)) (lf 3260711) (lf 119855828107354))) (node (node (node (lf 11074183301) (lf 8053932056) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 981890279399964736) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672326) (lf 8191246162823429537812) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3506547)) (node (node (lf 14026940557) (lf 1035913683316555804) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 6272523563778688778248) (lf 12282388643) (lf 12282388643)) (node (lf 9076870068535266164902) (lf 6272631663363885400096) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 85770967646236)) (node (node (lf 50029725442067) (lf 7084369478396991160372) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691405495) (lf 828755799051681800) (lf 106115691405495) (lf 106115691405495)) (node (lf 3326211) (lf 127555698245674) (lf 3326211) (lf 3326211)) (lf 102261292744711)) (node (node (lf 106113677893777) (lf 100062269603894) (lf 106113677893777) (lf 106113677893777)) (node (lf 1477220814650114056) (lf 7305658327697637818380) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3522869) (lf 9329115242))) (node (node (node (lf 9740205138888510980100) (lf 7084360458003596869660) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351104630041640972) (lf 119854284357704) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 23354621980) (lf 7305649325995941199894) (lf 23354621980) (lf 23354621980)) (lf 9060286475)) (node (node (lf 10134659219) (lf 98964099989548) (lf 10134659219) (lf 10134659219)) (node (lf 99517749035156) (lf 7231790284410349322248) (lf 99517749035156) (lf 99517749035156)) (node (lf 16040911055) (lf 8191147090228696973344) (lf 16040911055) (lf 16040911055)) (lf 126450682658827)) (node (node (lf 18143888236565) (lf 837768494790950964) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187619047604256) (lf 909828288926007304) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 3162383) (lf 882809992917844030) (lf 3162383) (lf 3162383)) (lf 105560230330379)) (node (node (lf 11476983971) (lf 100062672486454) (lf 11476983971) (lf 11476983971)) (node (lf 1712269) (lf 1044943974596919308) (lf 1712269) (lf 1712269)) (lf 3522881) (lf 126450682658840)))) (node (node (node (node (lf 1335429) (lf 102261292744728) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 102262098280506) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040845519) (lf 828750302298767380) (lf 16040845519) (lf 16040845519)) (lf 3318163)) (node (node (lf 1187975) (lf 837755299309240348) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 126451354222678) (lf 16040583343) (lf 16040583343)) (node (lf 7181492323) (lf 1044939577221431318) (lf 7181492323) (lf 7181492323)) (lf 9060515864)) (node (node (lf 99516339626117) (lf 105558888153132) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 7305604282303086018568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135255098540210) (lf 7305676355290286866468) (lf 135255098540210) (lf 135255098540210)) (lf 98962757812235)) (node (node (lf 4228128799) (lf 98964100268084) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 1044957168468213768) (lf 15235326147) (lf 15235326147)) (node (lf 3293467) (lf 8191291225207982391364) (lf 3293467) (lf 3293467)) (lf 126452897726550))) (node (node (node (lf 1409392645) (lf 119853479051288) (lf 1409392645) (lf 1409392645)) (node (lf 15637880997) (lf 105560230395968) (lf 15637880997) (lf 15637880997)) (node (lf 14698569875) (lf 7305703368091958116372) (lf 14698569875) (lf 14698569875)) (lf 3539307)) (node (node (lf 2214731789) (lf 85769960620060) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 7517061220) (lf 3959857203) (lf 3959857203)) (node (lf 13208400242012121219142) (lf 6493992588950267789338) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 85770967253020)) (node (node (lf 100065692762246) (lf 119853881704492) (lf 100065692762246) (lf 100065692762246)) (node (lf 104466155454634) (lf 7305649318299359805448) (lf 104466155454634) (lf 104466155454634)) (node (lf 16577716415) (lf 7305793449980110340134) (lf 16577716415) (lf 16577716415)) (lf 100062269456391)) (node (node (lf 14966841503) (lf 837769593363054646) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 5903651734897633214476) (lf 56630687899719) (lf 56630687899719)) (lf 3244331) (lf 7517011979))) (node (node (node (lf 73735) (lf 837755296490553372) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 105560633278528) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1794139) (lf 1044949472692011028) (lf 1794139) (lf 1794139)) (lf 3408249)) (node (node (lf 11879587985) (lf 85769960898588) (lf 11879587985) (lf 11879587985)) (node (lf 6863008549520194945170) (lf 7305541231908302716936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1630363545429098570) (lf 7231871362397781671968) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 100059182366727)) (node (node (lf 87421711769747) (lf 8486322028001467220020) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575583) (lf 8191120055436793167880) (lf 12953575583) (lf 12953575583)) (node (lf 3547567) (lf 127555698294832) (lf 3547567) (lf 3547567)) (lf 102261695397899)) (node (node (lf 864779649745649808) (lf 100063611781174) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 58829174300739) (lf 1044928581433901068) (lf 58829174300739) (lf 58829174300739)) (lf 3359035) (lf 85766739034136))) (node (node (node (lf 352267) (lf 810733701544968220) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 7517012040) (lf 4228259887) (lf 4228259887)) (node (lf 1576312102153994270) (lf 7305658333195195957270) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 9060679691)) (node (node (lf 12013723795) (lf 100061329932332) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 8191020976244990836744) (lf 30239992635415) (lf 30239992635415)) (node (lf 202317723713616) (lf 936849888300892192) (lf 202317723713616) (lf 202317723713616)) (lf 9060679724)) (node (node (lf 18143888187405) (lf 864790091213045812) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 7305766411889671651336) (lf 106115288670369) (lf 106115288670369)) (node (lf 3293455) (lf 936856486981271620) (lf 3293455) (lf 3293455)) (lf 9060401224)) (node (node (lf 8338730055520019054755) (lf 1035927977370370102) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465227) (lf 6051207677487115059220) (lf 5436465227) (lf 5436465227)) (lf 3227975) (lf 837768490630152216)))) (node (node (node (node (lf 1597575) (lf 105559827677208) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 981886981401952314) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1513254010252492816) (lf 6125057704176870785044) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3391845)) (node (node (lf 1302667) (lf 864776896133988380) (lf 1302667) (lf 1302667)) (node (lf 35737416605713) (lf 8053981270) (lf 35737416605713) (lf 35737416605713)) (node (lf 15504007331) (lf 1044942875756363798) (lf 15504007331) (lf 15504007331)) (lf 7113736203)) (node (node (lf 810733704834072708) (lf 105561169854508) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526455) (lf 828750301493461000) (lf 12953526455) (lf 12953526455)) (node (lf 8121147447) (lf 7305766427282834440228) (lf 8121147447) (lf 8121147447)) (lf 98963160465419)) (node (node (lf 4228112407) (lf 981883682330198068) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 5903624713299868942348) (lf 14161633475) (lf 14161633475)) (node (lf 3244321) (lf 8191264204709729747014) (lf 3244321) (lf 3244321)) (lf 9329049686))) (node (node (node (lf 4630683653) (lf 126450683117592) (lf 4630683653) (lf 4630683653)) (node (lf 15637815433) (lf 105559827857472) (lf 15637815433) (lf 15637815433)) (node (lf 14094467220) (lf 891813891221798932) (lf 14094467220) (lf 14094467220)) (lf 3441009)) (node (node (lf 3288473609) (lf 85769423863836) (lf 3288473609) (lf 3288473609)) (node (lf 3691405347) (lf 126451891126374) (lf 3691405347) (lf 3691405347)) (node (lf 131407277777063) (lf 828755800259641370) (lf 131407277777063) (lf 131407277777063)) (lf 85771235803164)) (node (node (lf 13745439023113) (lf 7114358828) (lf 13745439023113) (lf 13745439023113)) (node (lf 855786745484361882) (lf 6494001586253917896712) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16510599358) (lf 7674737338654227218470) (lf 16510599358) (lf 16510599358)) (lf 100064618692662)) (node (node (lf 18143888220177) (lf 8043645207327418089526) (lf 18143888220177) (lf 18143888220177)) (node (lf 126457193447558) (lf 7305604284502109274124) (lf 126457193447558) (lf 126457193447558)) (lf 3522861) (lf 9329115236))) (node (node (node (lf 1122439) (lf 981870486713892892) (lf 1122439) (lf 1122439)) (node (lf 102266259726474) (lf 105561170198592) (lf 102266259726474) (lf 102266259726474)) (node (lf 52232909840411) (lf 1044919786011836438) (lf 52232909840411) (lf 52232909840411)) (lf 3506553)) (node (node (lf 1543675923) (lf 864790088797028396) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856916) (lf 1044912088490803208) (lf 169328347856916) (lf 169328347856916)) (node (lf 1957999) (lf 1044926383752790048) (lf 1957999) (lf 1957999)) (lf 105557411594251)) (node (node (lf 120407060603027) (lf 7084387492795500675124) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292335) (lf 7305703361494888349704) (lf 12819292335) (lf 12819292335)) (node (lf 3227913) (lf 8191237171017337569328) (lf 3227913) (lf 3227913)) (lf 105562176553024)) (node (node (lf 6644080675) (lf 100062672371766) (lf 6644080675) (lf 6644080675)) (node (lf 981897982089117834) (lf 891813890684928012) (lf 981897982089117834) (lf 981897982089117834)) (lf 3522875) (lf 85769423388696))) (node (node (node (lf 1400971) (lf 810733702887145500) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 7517061192) (lf 4228243495) (lf 4228243495)) (node (lf 1827023) (lf 8191120063133374562326) (lf 1827023) (lf 1827023)) (lf 9328492568)) (node (node (lf 7748434236364146507923) (lf 100062672109612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 6051207670890045292552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 974947) (lf 7305793446681575456800) (lf 974947) (lf 974947)) (lf 819754091852234763)) (node (node (lf 10477894764999764770828) (lf 864790092555223092) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115221553312) (lf 7674728314962298044424) (lf 106115221553312) (lf 106115221553312)) (node (lf 3195157) (lf 936857586492899398) (lf 3195157) (lf 3195157)) (lf 6711476231)) (node (node (lf 55528894275619) (lf 100063612108854) (lf 55528894275619) (lf 55528894275619)) (node (lf 5302214727) (lf 828744804740546580) (lf 5302214727) (lf 5302214727)) (lf 3490121) (lf 98962757812248))))) (node (node (node (node (node (lf 548875) (lf 100060390408216) (lf 548875) (lf 548875)) (node (lf 10773348923200854310916) (lf 102260353335354) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027448519) (lf 6051225691885624573972) (lf 14027448519) (lf 14027448519)) (lf 3342673)) (node (node (lf 9887652990688889487364) (lf 819740900799725596) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819243183) (lf 119853881704534) (lf 12819243183) (lf 12819243183)) (node (lf 1712289) (lf 1044931880639922198) (lf 1712289) (lf 1712289)) (lf 100064886702104)) (node (node (lf 29138736029701) (lf 981886979388424236) (lf 29138736029701) (lf 29138736029701)) (node (lf 105015777091751) (lf 7231799291609604079624) (lf 105015777091751) (lf 105015777091751)) (node (lf 1666396739890462770) (lf 7453376406470775062560) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 98965106786356)) (node (node (lf 720662262378037388) (lf 98963563282484) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033746499) (lf 8191246156226359771144) (lf 5033746499) (lf 5033746499)) (node (lf 3293463) (lf 127558248497246) (lf 3293463) (lf 3293463)) (lf 9060565064))) (node (node (node (lf 1597587) (lf 119852807815192) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1035930176930496570) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107619411) (lf 6272640663966070390804) (lf 6107619411) (lf 6107619411)) (lf 3408231)) (node (node (lf 1695879) (lf 864776898415689756) (lf 1695879) (lf 1695879)) (node (lf 11216124826914795126800) (lf 1035947769116541018) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1603336999258325028) (lf 1044949472826228758) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 85764859985931)) (node (node (lf 47832447000599) (lf 119852807929900) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414164371814629418) (lf 8191075019440519381000) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 2023607) (lf 8191291207615796346916) (lf 2023607) (lf 2023607)) (lf 98964099989515)) (node (node (lf 12819112095) (lf 98964100382772) (lf 12819112095) (lf 12819112095)) (node (lf 55530236715013) (lf 7305577262904345001996) (lf 55530236715013) (lf 55530236715013)) (node (lf 3162407) (lf 8191291228506517274698) (lf 3162407) (lf 3162407)) (lf 1035947770391609434))) (node (node (node (lf 13221568645) (lf 126451354222616) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279761125512) (lf 981890278594658368) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 52232641372183) (lf 8191237155624174780436) (lf 52232641372183) (lf 52232641372183)) (lf 3391859)) (node (node (lf 9731940489) (lf 85769021325340) (lf 9731940489) (lf 9731940489)) (node (lf 12148170915) (lf 5903588682303826657288) (lf 12148170915) (lf 12148170915)) (node (lf 135805726941351) (lf 7305793443383040573466) (lf 135805726941351) (lf 135805726941351)) (lf 85769020735495)) (node (node (lf 1261025489527685128) (lf 8053932076) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 35738356211759) (lf 8191102041038283653128) (lf 35738356211759) (lf 35738356211759)) (node (lf 3227907) (lf 1044931881982099498) (lf 3227907) (lf 3227907)) (lf 102263641784378)) (node (node (lf 106113677910173) (lf 864791192066850870) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453641) (lf 8191075021639542636556) (lf 44535120453641) (lf 44535120453641)) (lf 3391797) (lf 9329049706))) (node (node (node (lf 40133852209157) (lf 85769960390684) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941055082509) (lf 8053768264) (lf 26941055082509) (lf 26941055082509)) (node (lf 122060489179290) (lf 1044923084546768918) (lf 122060489179290) (lf 122060489179290)) (lf 3383707)) (node (node (lf 3422740499) (lf 1035926877187244076) (lf 3422740499) (lf 3422740499)) (node (lf 101167217918116) (lf 6493920521460625080328) (lf 101167217918116) (lf 101167217918116)) (node (lf 62129856897071) (lf 7305703374689027883040) (lf 62129856897071) (lf 62129856897071)) (lf 119856096297004)) (node (node (lf 8043618172539944263818) (lf 8486340042399976734772) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926223028272) (lf 855785093397463048) (lf 175926223028272) (lf 175926223028272)) (node (lf 3244301) (lf 1044943977012838448) (lf 3244301) (lf 3244301)) (lf 105562445217856)) (node (node (lf 11476967587) (lf 981884781841825846) (lf 11476967587) (lf 11476967587)) (node (lf 1663117) (lf 1044942875085275148) (lf 1663117) (lf 1663117)) (lf 3408193) (lf 4832198680)))) (node (node (node (node (lf 1106053) (lf 100063074762776) (lf 1106053) (lf 1106053)) (node (lf 98967120789636) (lf 102262098165818) (lf 98967120789636) (lf 98967120789636)) (node (lf 16040714443) (lf 6125039689778361270292) (lf 16040714443) (lf 16040714443)) (lf 3391835)) (node (node (lf 385055) (lf 819740902141902876) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 7517012054) (lf 16040452267) (lf 16040452267)) (node (lf 7181475939) (lf 127555698081814) (lf 7181475939) (lf 7181475939)) (lf 9060401176)) (node (node (lf 99516339626131) (lf 102262098051116) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 8191029983444245594120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859795) (lf 7674755349754201849888) (lf 1859795) (lf 1859795)) (lf 981883680853491719)) (node (node (lf 87971467526284) (lf 1035926877187522612) (lf 87971467526284) (lf 87971467526284)) (node (lf 13356277955) (lf 1044946173351772168) (lf 13356277955) (lf 13356277955)) (node (lf 3195163) (lf 7674737355146901635140) (lf 3195163) (lf 3195163)) (lf 9329115208))) (node (node (node (lf 1409359877) (lf 8053653528) (lf 1409359877) (lf 1409359877)) (node (lf 11879620745) (lf 981890277923422272) (lf 11879620745) (lf 11879620745)) (node (lf 1728707) (lf 6494019607249497178132) (lf 1728707) (lf 1728707)) (lf 3391851)) (node (node (lf 7600842271574581133446) (lf 1035913683047874588) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995960976) (lf 126450951569508) (lf 105564995960976) (lf 105564995960976)) (node (lf 56631493189671) (lf 7305631313796454940698) (lf 56631493189671) (lf 56631493189671)) (lf 837755301926486044)) (node (node (lf 84023517546408279848181766) (lf 7516897324) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015911276699) (lf 6493992579054663139336) (lf 105015911276699) (lf 105015911276699)) (node (lf 25233924214) (lf 936849888703545382) (lf 25233924214) (lf 25233924214)) (lf 100064618528822)) (node (node (lf 14966579355) (lf 98964100431924) (lf 14966579355) (lf 14966579355)) (node (lf 56629748359235) (lf 7231799293808627335180) (lf 56629748359235) (lf 56629748359235)) (lf 3309863) (lf 119856096542810))) (node (node (node (lf 13221666949) (lf 8053981208) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 981890279936835648) (lf 58827831877675) (lf 58827831877675)) (node (lf 12618104422856248672278) (lf 1044943975133790228) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3539315)) (node (node (lf 10805715081) (lf 1035913683719208988) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 6493884492663606050824) (lf 12282388627) (lf 12282388627)) (node (lf 9076870067985174806694) (lf 7010501426313609642016) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 85771236081692)) (node (node (lf 50031738724379) (lf 819754093999734836) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575611) (lf 7231889363602151653384) (lf 12953575611) (lf 12953575611)) (node (lf 3449251) (lf 1044943976610185258) (lf 3449251) (lf 3449251)) (lf 102261292744715)) (node (node (lf 10805813393) (lf 1035927976699035702) (lf 10805813393) (lf 10805813393)) (node (lf 1477224663142154248) (lf 6494019602851450667020) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 3359031) (lf 9329115248))) (node (node (node (lf 79174032212100) (lf 810733699665920028) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351106279510409228) (lf 119854821228616) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1826911) (lf 7674584207470803320854) (lf 1826911) (lf 1826911)) (lf 9060401163)) (node (node (lf 10403094675) (lf 837769590141796396) (lf 10403094675) (lf 10403094675)) (node (lf 101167217803412) (lf 7305577260705321746440) (lf 101167217803412) (lf 101167217803412)) (node (lf 16040911023) (lf 8781442900588476366880) (lf 16040911023) (lf 16040911023)) (lf 126453166161964)) (node (node (lf 18143888236557) (lf 864790089333997620) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 936849886690279432) (lf 175926222913568) (lf 175926222913568)) (node (lf 3211535) (lf 891817192172601406) (lf 3211535) (lf 3211535)) (lf 105560632983559)) (node (node (lf 12013854883) (lf 100063075139638) (lf 12013854883) (lf 12013854883)) (node (lf 1613965) (lf 1044949472155140108) (lf 1613965) (lf 1613965)) (lf 3547567) (lf 7113900056)))) (node (node (node (node (lf 1597573) (lf 102262634922008) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 102262635151418) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712209) (lf 7305631310497920057364) (lf 1712209) (lf 1712209)) (lf 3342687)) (node (node (lf 1302673) (lf 837755300114546716) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 126451891093590) (lf 1450033) (lf 1450033)) (node (lf 6913024067) (lf 7305793441184017317910) (lf 6913024067) (lf 6913024067)) (lf 9328951320)) (node (node (lf 10537312389) (lf 981890277923356716) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 6051252706886319079432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023543) (lf 1044928583044513828) (lf 2023543) (lf 2023543)) (lf 98965375451188)) (node (node (lf 6375612447) (lf 981883681524891700) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 1071984263790706696) (lf 13624729795) (lf 13624729795)) (node (lf 3391773) (lf 1044949475913236548) (lf 3391773) (lf 3391773)) (lf 126450683002891))) (node (node (node (lf 2483134469) (lf 1035947767908483096) (lf 2483134469) (lf 2483134469)) (node (lf 15637717129) (lf 105560633049152) (lf 15637717129) (lf 15637717129)) (node (lf 1728709) (lf 7453277320681902964756) (lf 1728709) (lf 1728709)) (lf 3285391)) (node (node (lf 3288473613) (lf 85768618557468) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 8053932132) (lf 3557187619) (lf 3557187619)) (node (lf 13208400238163494748198) (lf 6272640667264605274138) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 85766739034123)) (node (node (lf 100066162565254) (lf 119854284357676) (lf 100066162565254) (lf 100066162565254)) (node (lf 104466155454618) (lf 7674584199774221926408) (lf 104466155454618) (lf 104466155454618)) (node (lf 16040845503) (lf 7674728331454972461094) (lf 16040845503) (lf 16040845503)) (lf 100064618643510)) (node (node (lf 1318945) (lf 837769594302578742) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 6051225687487578062860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3391789) (lf 9329049700))) (node (node (node (lf 188423) (lf 864776894657429532) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 105561170149440) (lf 102816082649251) (lf 102816082649251)) (node (lf 6376087627) (lf 8781587009179482718228) (lf 6376087627) (lf 6376087627)) (lf 3424633)) (node (node (lf 14027071633) (lf 85769960947740) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 7453115184498247565320) (lf 1482805) (lf 1482805)) (node (lf 1630363545429098538) (lf 7305658338692754096160) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 100064886702124)) (node (node (lf 102815008792731) (lf 819754095341912116) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325111) (lf 1044928581165465608) (lf 12819325111) (lf 12819325111)) (node (lf 3383707) (lf 7305766433879904206896) (lf 3383707) (lf 3383707)) (lf 102262098051083)) (node (node (lf 2617548835) (lf 981884780365398070) (lf 2617548835) (lf 2617548835)) (node (lf 12175256455500754599946) (lf 7231916387398939181068) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3391803) (lf 85768618082328))) (node (node (node (lf 614411) (lf 8486313007608072929308) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 8053882952) (lf 7449485359) (lf 7449485359)) (node (lf 14967070927) (lf 7674593214670058078230) (lf 14967070927) (lf 14967070927)) (lf 85770966892568)) (node (node (lf 14161207443) (lf 981884780365135916) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 1044916486537379848) (lf 34638307581975) (lf 34638307581975)) (node (lf 202317723713584) (lf 127555698163744) (lf 202317723713584) (lf 202317723713584)) (lf 8053424139)) (node (node (lf 2214830101) (lf 8486367063997741006900) (lf 2214830101) (lf 2214830101)) (node (lf 106115624272048) (lf 1044939576281907208) (lf 106115624272048) (lf 106115624272048)) (node (lf 3326223) (lf 999906881764573252) (lf 3326223) (lf 3326223)) (lf 9328836680)) (node (node (lf 1351717) (lf 1035927977907241014) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 6124994653782087483412) (lf 5436465223) (lf 5436465223)) (lf 3293511) (lf 864790088797028376)))) (node (node (node (node (lf 1204363) (lf 1035933474257109016) (lf 1204363) (lf 1204363)) (node (lf 12282290339) (lf 1035930175722520634) (lf 12282290339) (lf 12282290339)) (node (lf 1513271052884099088) (lf 6272631656766815633428) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3424613)) (node (node (lf 1433739) (lf 864776897073512476) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 1035947767908565082) (lf 62126769446957) (lf 62126769446957)) (node (lf 126459072495778) (lf 7453376400973216923670) (lf 126459072495778) (lf 126459072495778)) (lf 9329000472)) (node (node (lf 30238247673875) (lf 119852807815212) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953526453) (lf 7231844327605877866504) (lf 12953526453) (lf 12953526453)) (node (lf 7986798679) (lf 7305793448880598712356) (lf 7986798679) (lf 7986798679)) (lf 98965375500340)) (node (node (lf 6375596055) (lf 981883682867068980) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 6124985642184786214924) (lf 15235375299) (lf 15235375299)) (node (lf 3277089) (lf 8191291226307494019142) (lf 3277089) (lf 3277089)) (lf 9060679766))) (node (node (node (lf 4630814725) (lf 7114358808) (lf 4630814725) (lf 4630814725)) (node (lf 15637880969) (lf 1035933474257289280) (lf 15637880969) (lf 15637880969)) (node (lf 52232641470535) (lf 936849887495585812) (lf 52232641470535) (lf 52232641470535)) (lf 3457393)) (node (node (lf 5435957257) (lf 85769960734748) (lf 5435957257) (lf 5435957257)) (node (lf 3691405331) (lf 126451891175526) (lf 3691405331) (lf 3691405331)) (node (lf 135805324288199) (lf 7010528444612839030810) (lf 135805324288199) (lf 135805324288199)) (lf 981870490002604060)) (node (node (lf 18143619768329) (lf 7517012012) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 828753600028393480) (lf 1564735) (lf 1564735)) (node (lf 15973728446) (lf 8191246172719034187814) (lf 15973728446) (lf 15973728446)) (lf 100064887128118)) (node (node (lf 35736342732825) (lf 864791190724673590) (lf 35736342732825) (lf 35736342732825)) (node (lf 126457663250566) (lf 6272613637970259607564) (lf 126457663250566) (lf 126457663250566)) (lf 3178801) (lf 126450951569419))) (node (node (node (lf 1237127) (lf 85768618213404) (lf 1237127) (lf 1237127)) (node (lf 102266058326154) (lf 105561170247744) (lf 102266058326154) (lf 102266058326154)) (node (lf 12765570287405265141786) (lf 6272613643467817746454) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3539321)) (node (node (lf 1812111379) (lf 98960878764076) (lf 1812111379) (lf 1812111379)) (node (lf 1387137825643986964) (lf 5534689829625983565832) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 62129856929895) (lf 6494019613846566944800) (lf 62129856929895) (lf 62129856929895)) (lf 9060286508)) (node (node (lf 120409073885339) (lf 837768491569725492) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292319) (lf 7453277314084833198088) (lf 12819292319) (lf 12819292319)) (node (lf 3260681) (lf 1044942877501194288) (lf 3260681) (lf 3260681)) (lf 105562444988480)) (node (node (lf 2886000675) (lf 100063075024950) (lf 2886000675) (lf 2886000675)) (node (lf 14027415749) (lf 936849886958714892) (lf 14027415749) (lf 14027415749)) (lf 3277119) (lf 85769960259608))) (node (node (node (lf 1663115) (lf 6863008536317934354460) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 8053932104) (lf 7449468967) (lf 7449468967)) (node (lf 1826975) (lf 828759098526138390) (lf 1826975) (lf 1826975)) (lf 98959536357383)) (node (node (lf 1220629) (lf 100063074762796) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 6124994647185017716744) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 974899) (lf 7453367399271520305184) (lf 974899) (lf 974899)) (lf 819754097556504628)) (node (node (lf 88521223397525) (lf 981883680853655604) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 8191237149027105013768) (lf 4765294659) (lf 4765294659)) (node (lf 3227925) (lf 999907981276201030) (lf 3227925) (lf 3227925)) (lf 9060515912)) (node (node (lf 55528894341157) (lf 864793387868880954) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989323) (lf 7010438369321756573716) (lf 6375989323) (lf 6375989323)) (lf 3162443) (lf 1035926877187244056))))))
set_option maxRecDepth 524288 in
private def p20856 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6c409b4253817a09c413082528c9b15342e2464b852a14e2306c48d1b8117c630685f08b6b157403545078aaa141a129c1d90062094c2da806a8aff15fc08445b180ea09840ec85b0872b382c0354393872a0e4c28a4645816e00dc1338644862b16ac10c430d861a143418a45959c8e16522d8c2710b6119160388e1a8c8301c4712463780b237fa319c1931c2918b61ff8e1e8ae7064c2b9462b832639222c3c1930b0d18a60388e4c8c3f09e4710406d80aa01b2035c05500d5054603981508433016410c408780e2021a129c07504a5054e0398152810701c404143b980b60ee210ec059043904b602b812c825f015c097412b80ae04aa1ebc07707ad0216038808484ab01d412a458b8cb2162a30cc6590c5117fe32c861e8b6f19942db45978cca165a2a3c6510a8d168e32885a28aff19442bf456d8cc215b22a1c6610a8517be33085fe8bdb17bc2f645dd8bde17722e6c5ef0b9916f62f785bc8b1b17bc2c6460d8c3218322fec6190bf90e36320838c8c4b190431946218c8218aa2fdc6410bf5185e32086208a9b199c2a640eb8cce03aa30ac6670c59184e33386248bc7178c30b46078bc6181a2d2c6150b49167e31b859e8a8b198c2a245a18cc61682283c64f0a0d17c632685068af3192c283454d8c8a141a236c61308d90e362f8838c81d715e4075400d8a9a00322a4c5490019151e2a3800c8a8b151400645438a8600326f5c0591bd5376e03e8dda851701f41454dd580fa37526e1c0631b85089e030822684b301f412c425b80fa096a12ec07d04b9097e03e825e826f017c09b413980be04e2046c079011904d602f81348267017c0994dbb80f636ea0b2c07b02c9058e03d8162877b018c1de43bf80c60efa6e7c3971b9d36be0238dca8b7f01846d745b18b62094a2bec02f017a16fc2ad86630afa04222ddc6410b75395605e85be9c330c7c10745b39c3216ca723c5e1069537be723834a8783018c1e045e18c2a1782301c5e30c0516be0068def0b5d15ce06e813b0255086e02c821a812315cc0484e259c4a021a729c2ab015d3946066818e8be717cc2ac4601896a191c313456f812218042b74deb84f237aa727c07d050602ba300c6630c020f5a2e1c0910b8604b21eec07f07b9000e17b80029c97392c1ee4e4d805a021a2dac55d0b69392e00e80ae8aef15dc0484e4980aa04fc096456d8ada02426ffcdff0435391e72380909c3b046421e46478cca191c28345698ad216ba706c055006201aa2c3c13f017609cc001c0550b0e18542d782190012000c706458780aa15842c38e1c9c8f15cc2efc6370bbd384600680911c221512722c05f036604ca2fcc5e30bf1389671280909c8715bc048458f864a02442c781509b8f024420e8dc70ad9390671f836e84a301d412845d78cca175a2b4c6150ad138fe32b85e89bdf18542a4460f8cca183a2eacdef0ba9195e32c86568aeb15d40484e3d82760b726e8c2b505b916c62d88dd1054917961b385e50ba938ee30482da9c7307441bd4e17856a0b6a064c0c91c2d38de20480ae9c47031c71145d3812e02742e941f1856a07c271ac6610b6116ae32885aa9c6716742aec6510ab916fe02c85be8263015c04885c3026107c616d81f1065138c633385d49c5f01c413380869c5b18242964e2b8086372a2dfc02f00d515963318564854f16fc1534e29894638162838e050c35388603a805903be388412985a90cc616ca713c1d106f938962b686610ac5388e03c8041011915c62b88090876f02441db85710beb19442fa4e2183be086a70fc387088e0ee270ec06b000204aa70dc083054a159470cc6630b8116162c280908b0719442c145c38b0619442b845858ae61614095454b8a96170a70bc079030a174a2c0c6610b01385602b8031017604fc704c06b0c7f024431f85588b2718dc2c945a79c12169a709c6610b4d17ce33085f28b1f163c708c6630add383e2cc81c282cf01ec0b34e0d825601ac705c5811c1319842ac4e078cc615f2702c6670c8937f603e8dfc9b9b01fc6e64e038a9616ba700c1d1091118be332862e9bff16bc048854b0ae937f6146825c9bd7077c10c45bf812216fc31fc6610ad9174e024808c8aa3154431f416980f605a22aac5550ba507c66f585d483df07bc0f885149bf714642954de79bce17526fcc2b51bef14bc16e86098caa171e33285c68a9f195c2a785e906cd155e30485570ca614ba6fac51f076a11326f9c2c305d137c607f82dc83d307a401545e58aae17926f7c5570bca0da26f6c5e50b9f199c2e74deb8cce17126f4c2b305b9192609382fe8b17192428345538aa6162a6f3c6670ca5379633386089bc70cdc19c82d104b537866ef85148b9319642e44ddf804a009c24f4ddd8112073c0c54ddb83e60a3c12d4dd9839a02240c54dd7824e113a6eac28d04b10a8e15181c106dd0a2e145825a9ba70cdc19d807d03ce0a3412d4dd18cc216fa1ddc0630775161631b858483d70b1417341e983d207ac28a4dcf80c6102c1dd4dcd881a0f726e5c0cf00df01740374dc981aa0aba6e3c6610c09371629284d09b87101c1dd4dc18a5a128c6dfc6550c3b199430e4dbd8a3614ba6ddc0fb02c936e628e852e9b6f10bc218802a9b6b14bc27f82da9b670a7c27d4db185760d041934daf83da0a2c1134dad853e09a26d5c3b50795) (ReplayFast.packedGroup 6 0x4cc18b4b01953224bc74f814b029e377445e47ab863a0de23c8c1d3084612223a5c6550c3a1282399c5250a711cae24784a08e27149c1a8853c8dcf069c73c46d78592044c17646cb8f4a1afe088818e8d5f137c24a84d48d5b123c25186a99cda188a22dc45b196a1abc2358e210e951a4e6f2844e88b7116c7528cb508d61b3a33ec33f0a75116e00f867d196a116c3568e210e66053c03e807b197a093c39f445b8cfa32d422d846b0272007c71082bb0142008c00886a90d26121c3c8877b0776372c0938c8b160a0f1c64646a9803e0de419f8e2105fe1a4c093879088b7388435f801f00fe01f403d86cb049e32f422d8d4a8d0f137429f467d9c421b9c2358cb50d51117632a85c71ba1007e604801f08ba1b5c65a831f0da619f415d86870d511c0625186ff8c2e172a22ec45d18111af6159810505b91aae18f811c8d3f0acc58082de8d1301e403d818c803f302400f845d8e560c7c3448701056611743578687820a2c0416e445d8e020acc03c807b1b7219542e38bf905b9007e65a831f02720044010869f06ea0dc422e8687003e2eec70c8bb6803f007c008811d00f2053c1928713174a098c619468786e20dd400f8011023a01e403e80210d561bfc3438105174230bc1338e19183d1aae00f8011023a01e403e807b0d56053c5e787131742099c35e47139c421a4c08287128d7b2fc46188c1f05ee08a461346ab9772316465d8cbf05ee099c65b82291965117603c807d00f61ab435582bb08ba2e6c1968bb91976176413386798b92385a22ec6790d7a049c5cd807f00fa01ec63d848508ce31f422e86be8d3f0c7c60481390d3e1ab43d58b9b849e1b2a3d5c6ab0f563744580c5cd0cbe36e23d5c6790126004403e87ab18be049c35e47ab827605040378b008d3f007c008831f023a04e403c807b177e093c3d58b9b180e2eb45da813b0d3d1eae18f8e21003e004408e8bbf049e1eaa603c26304ca05d4656822d19512e6e03c807b1736098c1328c0b045a301a5e7c07900fa2f3c0b98c2e977701e403d826504c22eea608c48f09452ffe1278bbf80fa32ac5df816f02e630425dfccab00f201f45d0816d177d1eae3d586ca97f303fc0c64bf197f22fc41b88bfe97e32fc45cc816f17e52fe65fc832517e11926291864898131d6c6048cb50d9e053c752c7af1c4301fc03d8e20996b074474e4c0980f201ec60486cf063e1ca475386f91d4a2edc0ff87bc976f01e403e807b176e32cc1318cb49d4f0c7c0088021041d3a961ba818a98131be4752816b00f2007c008807d00f60c7c352811d0e5204145cd8c0704ca3022752c16b00f2007c008807d00f608b418f86a5023a1ca40828b9b1816098c6044ea38d9e11ac3d74ea18972145274fc24f065a135c2edc6250bb532ae03c807d00f62ee4655817518111eae0a787aa85ff147417f45558bae174217fc2ff0a5e155432f4e9d80f201ec0c54139803e027409c4e9b89fa14042264e998a2a07cc19d4e9780b2075c2a14e9580ee0ffc2b64e9384fa06842b84e91816e0304563420583ae0812198c1ad0662058a747c0d51d1b069c0574e8b81aa06a60d480ae9d13104c1df4e8786ea0dc46ab4db586d2179c2f485c70cae36d2022c04500dd3a162548e839b7e14b2740ce79015e01ec19d4e5b9cb6135a73fc4f71cfb154432d4e7b8f6236e2181c60300190bee17d84ff060539e603e828d015d39de2a2855a9ceb01ac2ad85650c51170e02b85c284a3098c0ef82509ce7014401545b384e20a942d98250855313cc154440b835603cc09c439788160e5a6eac3311ba939c61a682cb066939be24684a28c27184c30d4e29891a38a21e0c0ef02c50e5e1cb83c09cdb173416d4e6b858a0cea734c42d0879399e03880750ed1399616282ec9cc7057c23247538ea60b7271fc3a309411efe08b843c8ea713fc2974611885a118a195c32b0c2218943a987be89b301dc03a84d88f871e9424447c18a3614bc3d8ce3f06d11e960e781c9015d1e5e31886570a5d1bb608c82ec86571bb41954769853e09aa376c07300ee11bc23c87a50f2e1776213845e86571efc3d887bf0f8201dc03a853d0a720cfc26e829509b213c431a84090bda1774244832b036e1da41b5829f0dd91ec63e185170a5a1954317875284db16f413647539cba1ec2195c07300ea0cfc195834f0ea5398615a832c9cbf079c12d4e5d80ee01d472c4e5b8cae18c272cc48f09b517de02c85f70bea380c72bc571000a086a6eccdd9015e01e40c54e4d8512392620484f09c8f01ec23e8479015e00640b24e33835603cc0b1425588c236ea129c0f9058a058a0f8c19d05ee04aa085c25304f2077c0178e5501ba15642ad8e131c6a381c6f5825505ee07c40854e2581de068c0bf81628cc30e3c3304da782c6059c07d84629b3b15940434d9b88260e82262c4c507f2100c6cd44c59b4e0fdc6ce44c18982131428a4e21885a11a22f8c4270be2114270fc287055d163e293853887370e6c1cc851484f701d413d858e8b4f075c70685a70431386e16182e69c2b15641fc856c9c1f0a241574ded9bda0d9a6ffc0a903a9199e0da83608b370c940cd81508af3070c04285650b350e361c685788ccb10441df46639c66070a330c4110775196616d85c70bce0d9a328c56d1c1d15fe0e1857f0b39192e32583608c9f)) (q (ReplayFast.packedGroup 6 0x876005827f023e121410e83c300ba3abc758805f00ba10ec5c08b07163e064c061832587ee01741928b4f00ea382a192c0a50036096a10ec11f04fe01740058b6f172610ec5be837f00be2c342428b25032601845a280a50036096c11d823516a62d8459b807503be0984060803f1d520ec4371411f84fe018c02e8b85023e12cc13f805d00c62e1c2428b210186002c0308b4300be2c240518019087638645bc821d095a19d435187ad0e4a049c21387410a4e2eec0b48759162a374415a85cb0b8a18947188de51d3637d419284dd07f614ec074833f03be0c9a192c06300ba2e2c29b8b750f920c9426b44ad8a3614ac32a86530b8e379422684270d221c440938dd10e621d241c1c5271775087602e8063170e028c70c80c300be2c240c9806116862dac052809500a604641728e47166a2c5401f81d700e603941c1851b0a56196c32986211bca113421484270a8e152434885711c06049c1fd821d1d3612d21c1c6a30d9a049c0df874106321dc208fc79f096609fc02e806316d62e1c2428b210186002c0308b4300be2c2402984f905e20be417a82f70a562dd432a865b0b8e17ec1e6866f0d1e386429b853517160fec256864707061d1c1728b35007e075c08f47478e1a0c846e8834f0e8d12b60318061091612b4267879489f3017403184851642030c02f8b09032613e45ba805d00c6017c58480a30032386429b85350cde1cbc5c58bbb07f605a409880e5162913e602e8063014a028c00c801b0e5e149c5dd874702d22c54192825916a112ce13f805d00c611e45c3427f8016018c02f827f07920f1421c84b31b3e32842428d09027e1a8c347851b0a56194c6f2844d084e11e434844b380c6017c24184871946342c09f86a30d1e146c29586531bca11342138691094b0f84231427f801612cc241848515d6129421d868f0d46146c33480bb00c6018402f8af51b1e326469b83b50762110c295865b0ca6154407380e904fe09cc27c86a095eb146c1e3852b0caa194c30e8de51d36128434a4aeb80c610ec3dcccfd078e3402259c4b30f720f1c21d8ae79b2a121c68147b980c61ee2259c06309661ee621d8d90896702ec252806100be10ec34786690d46366464d8d771a720ed41d8851b088614ac32980e701d209cc257c23b1ab9129621d806300be12941e38d91192e121474f44a5894a365464c8485027e3402252c483090e326c09f8d0283c735d42418d768017002c031805d15de078c62583c9017e01740318aef00be30046268485182e04fc0308c2b0d4619a4029868f0d2a146c29586550ca618746f28e9b089a1294214842b0062075c73b8e0c83c7018c00584831899002e00583c5078e017c0f18483090a306405d8bcf00c230b402f8c030d1e19a435183b50886112c1d8852b0ca6039c074827f04fa315c29b8c4283c7314c1f48c468017017457a805d00c22b9402f8adf15d21214570819309062bcc6198cab07ee0f0c061800b076a110c22581e3071203a4038807715860f94578438980ba0184572827304762b9a0f1c05d00c22b940eb81e301ce186c32984a50a561ee2074c1930c6d039e0f181e10a99002e02e806115ca017c56f80530cde1e7c1c48aeb04fa0bdc2b881310bea002c07380e9077212cc2578eb295d701745758af8871312c413f85710bea0ee4005838b071204c417c82f51d6714ac2a6865295d714dc5754ba197420ee2758c43b16d13abe030805d08762d02756c2670c813aae29883d10bfb17f432e4ea984e6014c72185751736151470184b3095e039c07482190a9a047c329852b0d4513362e382e08993133428484c8984b08d46124ea7991204fc6784ea59afa32be1e28d74977b2ef4657817317852ef60ba816d17793a7e09f8cfc9cdb018c02f8c65027a305a70cc06100c601745a1827f04fa2e2c29b8b749c17134411d823509562d6c5998d4b83ae2e6a65fc5c705b532ee24684a088bb11742984cb783fe12a2659cc3116d532b602e8b729957017457b4c7d80be01745884c7b80ba2ca262fc3c9192d316602e8b689867018c61983c707923112619c06300ba2bbc1e18aec9817017c02e8c0a823f048c08f8e1098630f1c1e48d72985f0f1c5ca42179c1a156410b856c8cb30acc32c4c278d5239ba605cc0918162ba402f805d183f04ec5824c0b80be302402e8b1c9813302409f814117f9302660a813d18c1301e09e8c8c97f3171c16e4bf185ee33ea5e7c13f0282300a5dfc34f06f52eee030805f06ae0b2c18b4bb98eea049c3964bb780c6017c02e8c8b16d604fc6794bb58d321a341da868e975b018402f82c306252e96030805f06a20c32097ce0b025d2e8613985f6973709cc31b41ab835604ca063c1d704fe086a020c041018e01ba580c5270a751186230816895130684140834a942b015c0cf85748f630e7c28a479d83060f02365c7b10a61176e0c5818f01de05a222ac51b0a3a145c4ef8455151211e429e8539067e0d5c26e8a15153210b427f84fd08ca118c0a583d30652176c26a44558a32146c54a851d13be2c041ae835f06ae2e6c23e879d0f3602bc22a846b117a02246ee86cb02d12e6e3ce879b0a2e14e427680af08d622f421187c29603146c27e851709fe147428c8a950f3a1e6c4ef853d0a7611fc23e84dd09de02bc5808a1505960cd412d8025044a) (q (ReplayFast.packedGroup 6 0x16361f6848887ff0294031805d00a6006c1f0825b17062d441ff82790c82098c1328b5d045a2cd2098c00b08de06dc24483ed0b1a019c02e813115b91636005846f036e001c03384890182065c052805d003608d411d83ed04b604a40988447159e2b3456482610dc513e613984f88abf017c02e8b0707862c3220fc05d18662bca098c0b500e2001c03380c10016065c094840300ba04c45c0823504762ccc5ad81d7006e2e6c1d78ea8826302d4038800b000e019c06081970252111c201805d00a60dfc01c841f045a08d45b282730aee3aa42fc8130883f00e405a8403032e029402e80530036107c59c825b16ae09e41328640883f02d403881970252111c20180a500ba006c11d841f165e075c26884ab04b618dc27cc2791695107e05a80710806065c0298273083504a602f805d00a62c1c5628039016a2c4411a823b15fa09fc58140c180ce001c005806300c2017c02e8b43167e2bfc5a08403033e0f0c5a28b49090e2c6402e8061014a014c00d823504760fb45958b3d04b62b2c01f80c104e23ab2033c06300c2017c033841f079204a46968c751a7a35042438cd7027e08d411d83ed006234a2262c13f0967198c0354129883e0f24033800b0966131409481df03ae13e405280630036096c6a744f9814a018c00d823504b63452262c06300be30046258c4f07c2121c27c8c49182e01dc1ff82350b8512ce20f80330792019c003800b014a018c02f805300363a9464583e1090e067c6bd8bb719e601dc1ff80bb04b6352413c8e0887cf15640354129883e00cc1e480670016018c02f80530032003c1f38ca51b42067c2438d0d017604fc334806b0ab6157c2d0859f038605ac08e82d705ca0c6c3478d250d0a04a410483a50a890f9e20f803300ce002c052806300be006c11a823b07ce12cc1f083ed04b6134421f84ab098a320c6738d451ac2067c05d827907fe18da262c06300be02f4139821b0b52384c70185650ab201ac2628c6d1c5e2ec2262ca15027e0ffc68344b388de12221f3c41f0792019c03184871a46358c20f83c900be019c0318487194200cc005846f017a09cc26884ab043616a47018565087e28541ff84c507ce38bc5f5443f8cea19c429886550c5e3974339441f80ce001c005806300c2017c6b98c45192e34d40cf841f1b1e02fc1fc8d93087e33f42f9823b1ab209cc2c684b3043517ce03180611a6a075c11a8d1e8b1b018c0308d3504e6014c2d5857100e203245f244b38956134221fc46f036e122220fc00700ce018c02f8c97090e33f409f841707960ee62fd86a3042b196c2984067800e018c02f83c5078e10fc0338ea5083e3222033c43f00d20f1c1e2800b0806001c030805f00ce326469b8d97033e111c337823504760ee2033c487087e01a403383c5000e002c25983c5000e121c21f813f1a0a018466a800b088e067c20183e119fe01dc1c3823b042a3392259c06100be014c6398c9d18c6065c1f68baf046a08ec635827f190110fe0058007078a0f1c21f8475888e1a3a222c23b1ab510fe201806100be326463986690d461a8429884870cb6194c63185510176065c5da84ab0d1e111421f80e7173613ea1dccd211ab6075c1dc441f827e0ff62438cf0877308541d78b9a800f10ec003412f80be01740cb819f15f5001e003812f07d23152097c00b09660ff400383b9088e0e8c09783d10bf6196c10bc5310f3d04be1fe800b0966001c1dc8447033e100c030823b025e085c1f583e5185a30e46288077070e085210bc06100a62eac5cf8ba307be121c5d48b9d00ee04fc000412f88060ee40cf823b088e018402980710166107c1ef8487046a16346148c13184211d409f8e0d042e04ba2c6c0b3005a01c403080530b1a04fc000806b183a156c1338d9c8b1b01840298c0f04fe303223ac053182630dc610813f0c5a17cc706441f883e30e21dcc05f18060fac2438c0517322fcc0cb83b904762fea1dcc05f00ba2b7c059802d180a01845fb805304fe08d45fa421584e602f402980010ae2019c2fa8ea902630ee400482150261107e059802d00c230b4029827f1849106e2bb83898bc611d2003c4b3078e0ff402e8af70712002c02f8adf088e067c0308ae50806107c20d84d1095608d42fb8ae30772075c0038636883f017457b838900be2b7c0cf80530b1a2b84061841f0c0a3a542b68af100e20f94561458d836e1a3c3cf81490b1a197c29844b387fa002c03183e90876312c031805d15de313c27c805f1802067c1fc80bf00c230ac02984b30ae216ac26884ab046a086c0eb8c228b8718cc61144f980c2018c6158273047630d2259c06300e201dc5d383e5189112b61278db087fb0ff4005806300be10ec61e8bfd088e12b42438c14895b017c5fe805d15d204fc34743fd80c6017421d8ae9187a0f1c61f4001817a09cc2b685c30ab200040354031817a018c0308d13179a00c41338e748767190433d81250dc509fe13981d704ce190404383b30ace16ac10d427180c2017413982711675087628e8e2d1bd1047e13182671659002e005805d04fe047c241848716e22c9c5ca805d043a08ec5b1421d80be017458781930182017421d8b7f00ba01845a3827300c62e1c052805300360f841f68b8d04b62b6c1fe8b550072098c320411f84fe002c02e811f043a2e441e1843b16fd) (ReplayFast.packedGroup 6 0x18463a823518da075c13980a3012a0dc41e581d505e205ac10c85a90aca00c41f78bb08063099c0414009816a001c001825100c6042424382f9046a00bc07f805f071a02fc03585590b0200c40048c8301ba07c46ab83cb090a0bc46b2819f025500c6031848705f208d4128802f01fe018402f8c751a52037402f806300c231d405f866900a601ac2ac8581041234cc13a819d0ada0fd401883e51a75082602f806300c231d41e582f1090a04ac0cf8d3e801302fc3518669036e00bc07f806300be09cc72a85590ab615842c08e130b42152c11a800905e21474295865b0cbe18842f683cb07aa075c10d82091926037474b8497096a0da415442099c2609cc0eb821b0cd2018c02f805305ee106c25a8497091a3a5c103820901be099c0818c5b1762060433b441b85520fec1a4856c87ab018c02f8c6d1a3a03740f843cb814a028c1b883611cca0c82004c06300be1a142d38219063a0c6c63680090d161a040f88db4871b001c05a800300c6042424382f90d460e8c12880611a7a358c1e58273017a17ec32d82350a56348c28e85a685f3094417c813d0cd2121409e806300c2014c6a08da11ace368c13980bf1caa067c70a42f980c6017c6524109800602d40318109090e04c2084c0b5000e000c24382f9027a03fc08481d10cee10f4216846b0d21042600180b5000e121c17c813d0d46037401780ff014602540ea816b0a62194c6f28109087a15ec21285130d1e160428d844d033e04ac1788321046a0bb21c4c29f06dd0be6031805f18be3282128c375021504c66c983c91b41042e0528095055d000e031800319e6042c673806304763432085c00700c6017c0018c6501ba018466b80ff016a39b405180191caa09cc2ac8e350b0207c467c810b02d604c45e18bbd0662058c670832304a104c600380b50006042c0b584408217018c02f8c6501ba03fc73680610afa335a001c007016a00bc031806100be0504001810b0262023c0c9819518ea320c72a85590ab6384c70381090012038410c82ff0d4504c605a8007028202ec01784b28217000c05a80bb000e00bc031805f02160e24645410b816a000c00380bb005e0e24031805f04763292001c131000e0254031800f02d605d4001808d17d5000e003817502d6018c04a805f001e000c0468bb0800705ac003817500c60254030800f000602345e640038326001c06e816b003202d41e4841b02da05d40a080bb005e018c029844117ba2fb411d8bd9087e39542c380030ab2156c17c82f517c61604198862b17a601d408581df0ada10a41ea84990719110604a800f011910fe031801904e609f413c8d570662351220dc16d028202ec031806100be014c5de8cb91986316c6638ccb03260f94664823b00ee0fd46608e5504e618fa1c4c19309890e1628d855708990c960c980bb098904c6098819300be018c0cb8483194504c605a8007028202ec01781310b6a1672098c0b5000e050405d81c300c6001c05a83ed02ea017c5d880dd00c22f345ee8141017600bc1f48be517da0f8411a8be900d62f2421f83811d2e156205ac06300ba001c02f8b6b161203740988325164204ec0c9812d0b0616741c28b85083602d41c4441b80ba018c02f8b09032604ec0e1817507130fb456a438580ba018c02f8b090326037409d812d0b06167404a800f0186070c0b58175011a2b520efc07503be1512192c05d00c6121c2428b85170e19bc1928b5d04762e22192c05d00c6017c584819f07f201845a1805304e6031420d413180ba018c1928b85000e017c5848b6b0262049c09d8125164212145c383f900c2018c02e8b43014a02541c2838904e609f45ae8e87055d0e26220806100c601745a180a500a6006c2b885ab1bd60e22220c0a500c6017400d807507110e16052809500c601740628b5d06ea0aba098c05d00c60c945c2805f161215ac2428b87033e112422083f90d4619a4098805d00c62e14003805f161203740308b4316d6014c1d1803d00ce14ac11d865316ba039c13980c50ae216142a382f5070a15322b5c05d00c62c84351851b000e04c40bb8007007a01740318325170a030c02f8b0907ff064c06e857e879f05d42bc432580ba018c2438b21000e0174031805f161204ec20b83b9079d04c629585fd07990306031805d163e2c941e18b2080cf018c02e8b8917020f0c5c9403987862d12005cb5b07862d82003c067000e002c052806300be0174029801b018204c41ff832516f22c845848aef090e067c5c280c907f22b545c48039017208ec5ae82730c82098c1c4c25b16a10c9602f805d07122bb45838b1f033e121c5be80c917022b4c05c8324871301741c48487165215ac11d8b1a8ad701741c484871652107e139805d00be2bec097840300a60fb426883e11d2212ac59185f70c590e261e1840300ba014c20f855f164a2e4c0cf844701922b6411d8b61071201c413980b70aed0ffe0988067000e018c02e8b6b16d22c740b7c3c3090e2dba098c0c100ce001c005806300ba065c0988b6b16d2100c1e18b6f07fe05bc1f68ad082df15ac02e8053003201c405a80390aee09f413c8b67169a02140b5816f0b870cc458943ff80ba018c5b5805f160a111c2018388826303040338007001604c4031805d16f2170c56a8039016a065c0db846f07fe12222e1c1b708de)))) (q (q (ReplayFast.packedGroup 6 0x6c01e813b0d463aac01e80bb000e00bc09d86a30cd20e8c06e800300a61a3c1d6844b0a56195430e806b0ab21a542a18493094100f600480b5000e000c00d80e701be0e8c01e83b907a100f600380030012006c05a80e701be018404183eb04761a3c241844719b633b45e380bd0079039e00480b50036000c0038487046a039c09e8669005e037403084850d1e0eb42238d431a4e3a5c2ac8e55047635a2073c48700360e8c001805d07a217ec32d84851722111c10b40df80c20174029813d16322c941f5823b158e2c6c01a8e9101bd02d600d800701ce02d409e80e980ba2e4c2438b2881cf001c09d80b58d46006c001806300c21a3c5da844b09921374295865b0aa213d4350401b800e006c09d86690186064c00183c70012018402e80e7016a2b745a483e5171e021c5b280e9007608b459c4087827609cc04340e980060e1c02e83c700c22d24003813b0326030c33480dd00122d941168b391d2e166409640e7806a0f3a05ac007003604ec00486a30cd2030c0c9800307ee0f1c06e80530d1e0ed41d6844b088614ac329865f0bda08d405a803b01ce03a474b810b0b3209f41b381c481d3018402e815081cf064c030805d1a960fbc56540b580c20174595823b01ce2cbc13980e88037006c00183c70012017405a8485023e0fbc56e411f87ee018402e823507de0f8c11d84d115962b6c5648acf15ae12ac0cf81d7018a09cc03b8636816b01741e383ef158d006e00183f7078e001c06e8009014a017400d803501720f8c05a8c7b04b608ec58d8235023d02d624280b900e20fdc1e380a500c20174029801b04b602d45a48b8f16ae30bc1c3827903be067c72140b580e2018402e8053046a08ec08f8b3d16c62d7c5a584f9033e0e1c05a411f80ba014c138811f0765037e06f81d704e638bc13f856702460c520a8c23b1679021e061819301ba014c043812d82ee070a095c54f0a61042e061819307ee021c2c281c505ee0d9a084ce030435037e11a8b16816b077c72140878b3a16642c1856d076204b201cc06100ba00e45a0408580ba08ec594403d9caa156c2b2802f010e037472a85590b0207c42ad8565005e014c00c801b007a0214131816b02e602d411a8cb119f6375467140b5999e33341988ca880d3064c06e80690b0616740e1817517ce08ec5eb409181760fac1ca806980d212bc6cc408f832602ec06e8e5504e615642ae85811c2618ac1da83b11cad00f6038803c81070f141e3802f01ba018c03080530f7233646888083178a01c4059823519a200f60eb803d1c1a0eb473b4083810608d4668408380c23364017805303ae0f9411d8d0f19d601dc1c38e771ca900f60eb8071016638342ac85811c263a5c09683af011e086a004c00701fe0024605805d0006017c01e8b05078e121c603403d800e03fc0048c0b0006017409e8083007a111c048408380ba001c07f80091816000c0b78c58807b01740048007027a03fc6058061090e2dbc01e808302160902041c05d0012001c09e80ff1816121c5b7803d03a203fc17786bb020a1c3201ec05d0012001c09e83ef15a201c401e8061167e03fc60581b70006028c04a805307ee02e404181d5090a05ac5b887610f3e02140cf85310ac6197c2b685ed04e609f41b640838012001c09e8cad00ba0fbc56880b9000600f40308b3f01ba029400d836307c6096c5b68231169a13e41c380b516b2098c2e082a4807b01740048007027a00d401e8ad107de2da2004c05d0012017c582800308ea020c004805d012312145b84083801201740418b6f195a000c1fb800700be2c1406e80a5014602540298b1d0cd2064c06180df0b0615cc09683ad088e2dc408480910b3e070c0b5816d1c8e2c4a084c66900ba017c58280dd00c22cfc029827304262d642a3803b04622cc206fc05d00be2c140c98061167e014c00c859d0ae2070c13e827902d605b45b385c3169902d6030805d167e0294029801b03be096c5a6408380ba017c0048b0500061a3c223848316e1002600480bb0166000c1e28083016a0fac1fe40b5890e2f02041c06300060f1c752800901660fbc5ef40318b4a081a004c007005e01ac2ac858100060f1c003805f001200c40418c8d01ba12140348d8281070024243803187d2001c02f86690ab216042ad8003078e00bc030805319ea323469785730326037409683ad076200c42a24069833e111c0964031842615b2004c5590b02000c1e383c5000e017c6ba8c8901ba121c0f18cf1088e18aa001c00700be018c0048c8b016a04f4001802f090e35f405f83e7001202d4003805f00c6322c09e80dd0006121c6be80bf090a35fc0cf83f9006201a46a98373021501a603180611a5a014c00d82730ada01d40398d491baa330a018c05f00c6322c0308d2d00a60c346b7827d05ee19ac2c240098212001c05a800304a200bc03180ff00be121c17c8235001204f40348ca1190631b40418c9300622ec4220812b0302037c62d403180be018c030813d18ea00bc029807104ce00c40828485040a328c2d183f91d2500c613381d704e6191401883630ace168c2d5820504320b5c17883208257017c031806118ea09cc2438ca100a611040c0812b18b6164c039819b01220fd41f28c9e8257017c03180a5003605ac0c08c5b0336166c0a88c7906460962041c05f00c6) (ReplayFast.packedGroup 6 0x122423e80ae8c8b108c21080ae8ad315a421e464193ca0e3449a463f855a02ba23ac4750945019e24d80668c7310bc315463588de14fa10ac2150945100e349865287cb0f9421e40e386ae149c071415f82be0cdc21684028c6718a4316cdb70c570ea421e46298416083401545f58bea36b210ac617042915ae08a820d05d90a9e2b5853084ef03142798277054d0ec628e83b08c2b093426e84d68c1714ac2b5cdbf1821100e2f985351cc505be16e816f089d038e165840301c50096012856a8c130f0c228460583fe0acc21385230c9a0e1a2ffc54d0c3630422fec07f1c95162e15985230b1517e62058135004a0b4c14645f7891e135a2fac5bd182117ce74c828c8b7b16f4311456984fe0ea42b445e383fe1ab22e1c29f1b6617062d283668b13171c2c445b587ba0fc22d3c5e30019161e28d85868b4b15442f545a381ee04d22cfc5250a75167600087888b3700d418383348b330a7c27b455b869e156a2aec1e70ab9164e14f83ca8b1f396c2964587892a137c1cf458580021a322bec569066915b62be856c8b0701ec010828c8b03125426f84d68aff147428d894e8afb029412d4579866e0ce403e85688ae701ec03e83388adb15a4015856b82b60a322abc4b302b612cc2ab81570265020614f80808ad30b44169802a8acb14bc2b1c51d0a3626ea2adc339066e01f4286855a8ac30d3c1bc455f853e0d9a2aec28304b5156e1a78de306721566147853a8aaf0b2c1ab852708060c5a2a7c3351bb614522a5c34f0a7907360e6837a84d71094282826a89f310f412b8db684d737c421e40818b7217a41b3836f067e06dc19a818f049a020413544c9853e16e42f48dad04de09340408335031e0cfc0db836a898b0cfc29f44b385960d5c19b44af85960d5c19a44a78012250a034c52500d105be2e3860a81d305bc07444979b8219542818cbe892707fc7428cb708eb13fc354446182fe0592225c8fd08931af43f7444593da1af441f4441892a2aca21fc1830671107e24e85148837032c0464403806a0cd21fec06f04950a3619d8337051a096a1fcc12703fe31a21fac0ff17f10f462e485ff05be0f4425343e7874610f21f2c3a307710f5632a853087a30e8c07f843c879f10b4028804d08790f2e2a7852c87733a0c39543b383fe23f21d8c2b31d650ebe012825a81d30d3c074439f876a14bc32d862109690e7624685191b810e5615985210a990e360ff82d785ae36e21c3c2b305b50e061ce87b086e3103c0574331873e127a18ac43502c2119217cc3570a4e14f2074c0e90a790b5e1598e3a8553374416e82b313650a9629886550b8e374416e82b31369070e0e1852e85431824298428b824e0bfa13fc3ab0f7d09ee18e830c84f303bc08e4273868239ea138c0010f1909b6000875c84ab00043c34251804a05a210bc1b706d1084e720852e8413185431c4205873e0f720f8c41709e907b624a85191d65079629284ce83c7137406041df8a321e5c357416f869e05ba0e2c6310cae14c20e1c4cd0ca906ae1da84b4833f123c323419b80021c1a0c9c0010d6905be29f853d0a4a02420b6c19b04f505460d78e46811f105c0474131806e38ba097c2871d1d00f61fa803c81e703cc0d540b3816618a2096c2c50669021e0d78086825306bc12a412380e201d436486a701ce1b0208fc0fb0e9d042e0af846681f701cc03a8e6081d3143419a40e79cba07fc136863481c70b2c18740df869e14ea06ec3511601030619f8b008177144426540b589f639f429840a7858a0cda048c40f051e13c2047c3c70261021e07d8460810b075c13e8218810710b4232406b835e0f02034c5150726019e24e802a807b0e041eb403583da0a2a017c58f06c100760f28226803716842d4400b808e01ba004c519091a1d2c2964007891a3aca001c0a7014a13c2000c0010006001c0058009078a00bc241848700be0fb41f48c6319362ebc05d8141032e0f3a004c00b0002002400184870906017c02e8b0f025e2bec0308aff07d20fb4094400b80be017400080090006001c03080530016006c5868aff07ee31f411d8b03018a0f8c585807707de08d45628afd006a099c0eb86f50cf6007437140398ace168c103401d84e60ed41d6851b1736086c29585a90ca619742a28de50aa6038c0a38197089d006e00180010016017c0048007005e0f1c653805f00c231dc11a8c6f03ae08ec64280bd04e613441f784ab1766086c2b48e2e8017017c2af83c5078e3262000c00300c6006c00583c5078e000401c87b9090a007457340398012000c00583c5078e006c0008d9700c234dc003813d00a6023c2224001890e001c005813d0cd2000c1e2802f00360374004806100a6120c00080bb003a34e4047809100d10076003800b027a11d4001400180c2014c6818cd51a0a067c201844704760004672400b800e000c004801b007a03fc09d80a700ba007421e842d00d60304242803907860fdc5bf819f088e002c1c383dd16f500e6242805d17222df40cf8403088e0dfc005c03900ce017411d879b0016134437184ab05422e82035c06100ba105c2438483164e021458c8b1b083e03a201ec6a30cd2006c001800701fe018c030805d0d1e2ed4223844b087a14ac285850f0cb6133c2a884dd0d4213d427b8417078600e45bf8087090a2c7a00dc0070746)) (q (ReplayFast.packedGroup 6 0x2ca22d7c2b50a9915a6030805f06360b0c293831280db171c15a826b0a9900ce0198e7700d90bf615d834105f90fce28a843905d904c62948bac810b075c2d78084816f02dc09840918122190402789e50ad20fcc2dac01513d90fce0488641009e27944fd873f0e7a12244ee846f08fe11f428d842713a211ac44585b50a56194c6f28df513e614941f986099bb202bc0b480890d7d16d6320809113a2122423f804f13ca277421389fb0a3611bc4da8dbd0caa194c30e85c71bca113430485b511fa27b40c483c31d0a32dc0b481f70dae255a304c0ff02321822320c9dd13f2108c210841701221cfc39e89fb1b7a196c2a884fb052e16d41fa837a8b6b27ec4ee8dbd0cb615442da89c28c7f010c037463389ea39f46de46099ba2255a2fec52509de14ea2fcce4d0a7d17ce26e84f48b6b27e46d988fc899311fc244409193f60244242853d09920cfc4e181b706d217a432b8dbd13b913260488485099214f22cec1f7095115e60e983f48ad311ac445409193f227ec04889c30a2e06dc296865f0bda0e2447e4493853e0daa048c4c903a2222c0488479092502460e8888b0a4a142c29f85690122118c249456d856a15ae0828df68ad31434285833508d6279423184650aaf0f8c712843c8993074444581d30e7e1cf41fa847d0992142c23589e507b2118a264c1d111160d3c39e873f03a60fd423e81cb0a72103c6d38467092711ac4f2443f85123a2a1fac35506a602ba1f9c3530a760a2471c404f88f21222025c04b009e061a1eac07b00fe11a2188c31104520c5a1d9c4c70a290d660e8818e869b10b42188168864f0b3c0b442d1834e061a150c02b02b615e2134c24f04d10a0e68d8be104ca353212ccc09163a307c574425184a2096213bc1b5066d085e1278326840b0b1417441a5835a05a20c2c313061e06c4099415582aa06240d280fc82b305642324181862603de07b8514821f043c015415f858e0b240154157859a0b3c01540ad8dae0bb4163802a81030b3c1874015802a07441a68015015a13240ab81810101055e0cd808182ae0202056c01504e202b40abc50d196a07442ad834f0a9614ec0ab837b08fa0a2431f40ad84e2020665a81d1069e19bc102837b066a11f41568e4e80d328b44dc81271031005600a82cb05620b442648069030215a41fa83d480d3144c33a82cb0bf214340cd857f030a15a4295853d0a7610ec32a848309ba18bc21f80ad0c8100964e18821024e290200bc3c5028900562ab8081002e0b4426482770cde06040af80250b0614c4346865f0bda085c19b8335002a0a0c21e83a300d2124c25342838a1610bc21b853d0ada095c3344217867e085c2b5427781020b440c084c90642005c29886550c3a18bc39583a3087a142c13b40818aae0b4426480170afe14ac32b8283135a25e404088e88507005c16884c90afe14ac32a861d0e560e8c21e850b0c5e066c19082778b3a0cd429d824d09ba17da05ac0010dbd005e2ab815f087603fc16884c90bf2005c32080ad05420b7417082b3076502b619089ad12ae26444c2880112f223a42bf852b084e049c14f8653191202d46f28608802f17e416884c9064210ec21c8583015a060400b85171b8a323c29586550c3a18bc6088e5d03fe09dc0bf820508fa14d4241828284ef015c33783370676377466283590a6639e415781990c8a36241f98d5504ee36120c0c0010e5a0e3436f40ad887210ec26482d10336005c2bf848f0642160c29586550c5e02b40bf8183040a14d4241833507e209342f940ad8b3a0cda00bc64d06b2060200ac015002e0eac045825b031e02b424385b48be70f4c26d44f9928a07fc4d543f983ee09021eec38f07790b462648557064209c42fc83dd0a260ac428682d104fe083c2b480ff0876061429e853b090613741fc84f9087f16342fb83d3049a10fc1f843f9928e26bc4fd8a9b07f221322c6c48f09a913e6318862f0b9218ec16e897d1362166447641858ad2144c33a850d06b20d6c1978ddd030a3a740c580af08fa16320c2c487090a061427c85388ad3144c3448568830b10ec0c283f089f3103c2fe43dd8992155c19082710b0619bc2ce8335006a17cc102847d09060a0c0c7808b01120fbc27c80ae85070cd401a833702be045c21c843b030619341f88dc507ba00a412d820f0506090a2f9c1cf090e12143358633055e1a3a2cec66f0b06155c1ac86450be615ac0e78485055e18cc34786630496167400e4663890a36bc6e5843d002a142c33182268d1f092402282428c67371433184d08be7160c33783590c8a10e421d81811b8a14d424481cf02fe38ac1578dd30495167629286628ad70d64337818f040a022423e8e80840b19bc3358645091106062c1866f0c8a057c2f9851502fe0604244840d04091326162811905d20c7c34782c502320bb40fb80250b06155c2b5863300021cb436f859d0eba36e432b84c88d1f0b1408c82ed004a160c2b582710c67082c319434d869a1eaa346c97912320e344e146418c82266a345c35716011a1631482e68d03109c6eb467588f2398a0d5c4df035519ce4a481ff136116f62de826e8bff123c0ff82b30bfd19c67028e6e8cdf0d6c0ab83368cd70d6419a828f0a7d19a66e681808cc714e424484ed0f4919362a7853a8ab30d642ac8334830319141f881810112) (q (ReplayFast.packedGroup 6 0x163e28c858e95e32a741da8abe945b28b451c868d12dd2bbe1f7818e82c30584197c43501f903e60d6832f01f115e61a7833484c735445f782631ad510fe29d843f0a790dde1bb857906f92b3e389835106322b3a576c31b1be52bae289842f086218a43764ae988f22b22573c417009d2b962938ae388f214f2570c35d0bf92b3656684ce958718bc3b84a8588d626724d7c14f0ba926b623589968bab0d042ea898493530dbc10985e709fe2fe240cc89b020a20624d1c88f08d627a24cdc1a70c95264650e846b11312206453846b149d1d4e23588808bd30da42f385e90b8e195c3a9498586820ca24bccc1b027a319a4b4c1ad0c9523a62b98de288ef0f6c23b48798a322b0a373c05d0dcd036606c8e0e8e3f05fc54243998a360e7a003c519000d07a61c78398803b0074124404d809a07a238eccb31af91c6e08b811100cd139e14d84e709ed1c662a885f28c130d042584607867e19222bbc31d15a511a609384fc844b052c23441f5844a07d2258c2bb0c91107620e89ae8807100c295441d896211e44cd847d08fe1c6c38f88e9083a25e4235887903a2268c00a857706a60aac1bd457783a2182220ec9910a3626b414f83cb135a0a7c19f8969135a0a7c258847913362644213851b08de1c6438e89a90a5a255c32d86530cbe0a0427285511bca17b46d983890aee030c3038df5083925a64c8851b135a149429d84dd12af39fc296480187862b7213dc22304f518ce09281211c2112c64d784b11321141619f86ca896312c420b84891002146c0db89ad130a14ac32a86530cba197c30e8de50aa617b4282871312ae049c0a383c70792114428084a1134514164bc838911d112c625889570a4e14e426e89910c6626b2258c4b109ba26b46dc865b0aa213d2258c53f0e6626a46fd86530b9e37944008991067e147417881270c9e0bec3248505057611444b484b1069e0c846484adf8526092256ec48d09692b6e28c8009074637ec32a806d0ca51bfe0ff8c2685bf128c37f82de95b3049c2c442df856a0b7a56bccd318e204fc59f4ad58522089a569cacf0a791d8619f8540898f0aec32343b383fe18742e387610945015602b8055028d0b561e9861083df088c26383b303de0b52568c2ad06f913b6292847d09da14e2567c37906ee10fc29d4acd87360eea333c2910ccd2b2e04c8dfe8dcf033c3734ac98a4a14f2325c64b0a792b1e1278580950f03bc0b24a8581de068c0b24589820a050c2c48de888f70e6c1de415988f60562014c02904bd16f62de84a295070d040df8e7a94270eac21e49d78d4e01343544927837e1b2a206c51b081a249c4c5851d13ae145c28c8a850a7211fc111831b05860c4c09980ed1be5249e28d8a830e4a249a27ec5310286154c32e440d8a362a1c26e851b0a3a13f42068ac713ae284c16585310caa18bc26b824d06692b1e28d851d13ae0d5c5094493853e124c2d284f6881b137428d84fd0a62195431784d7049e249a1b8c07f00c20a4c1b841a980fe10340d4426584ca2f6c5e5826117a90c9e16583268c5b137c27a459d8a1a142c08c843d05da0e8c2ce43cf82360f3c7324461837e0a7c6748cef09a6337a150c62d0055022e045862d05410336066808c84a3068c128820501de1182133c2951d1909961338d4704ca3462133c26704c6345a168c1ad05a10a8603c808b0541130e06c8ac68767130c1d94ac7851238da07bc0f501ed2b1602e80d1015d0e4e1c98e72897712ec750401d803a092a561c48d096d2a6e7538b6887330e6421e49f998ce2fc466e40f981f2058a31fc0d30c7d27961e383c3170126ee1118248936b093c14f84fa8f9336e46f38db08f47046434446c38f4611ac36147bf8f2e116a3dcc24f09f51ec63d8879a8f2b1e543dc8ac904c22b3a3dcc26304ca2cba3d8c34f08b51eb604f809d08b60d8205dc50d01751eae03f807907e101ee294807a8f3715cc22d407b8446132c288830e803f01f403d831d0672007a3cbc07d00f639aa3cacacd165a099c5a547878052009c16a441f8a4a107a33bc51b077111de013843308d219dc23143d987b211dc23141038572040c16e477187a61632108c211048107860eb81e105b51d8628182da8ebb20140ff88428eb302240c7474b8a520c5a3a4c24f06591d1e6988c8f05ee35c22c7c49509be163a199c3330252153a040c0811c8917d612785f48363195432983b90a9a171c1d1826a83030c3c18981b1030204ca39fc34f06ed1cf6234806b08c51cc61b3867d89ba19f2392c1ff08e910fe20a843e84ef06bc13b4711856e0b72078c0ef01e21192386c31b1c3515de0ca80c30aed190627884150a79179620383be89f736c41a085e482eb0fd429e41738a0a114205bc17502e632c201cc64109f500de01b8267007202da37ac2e506f90c9662a83c7189d00b601683248dc7147428d89c886530aec19446cd91d637444874677835e058a0d9c1b3026d16ce605867683b3076413085b28d83015c02c8300807b13d401e858c8d7f11e4232449781da04d223ac49709fa11d224bc4970a590146028820e8d7704646f946af8b9a385a354c3191be51a9e18c8e1a8d4312c46c046938346058a1fcc29707f11a4618e8ba48d1b146c6fc466b83fe39ba334c2b30ad5198e15a83288c9b0f146cb46419cfa14b209ec13d0276) (ReplayFast.packedGroup 6 0xe2c29e853f0a2e13742ce86170c3a196c31d852d14722a042cc8924831b06343d18119071715a4168c43d090a2bba0c6c11915da06320eec6cb092624920c6c7a3006215a408c843d07461e8c31583ef0756063c0c682d1015a06dc0a5864b03ee145c7428a11147217544ea4031941629dc53a8a3110520fd44c082b514c6146c3c0877d1b7a1954329865f1bee171c6f285ed0202041c70b854f067e0d044e685270a7a11bc23c8a69084e191c226844f03ba0e2c71e8549071200c22a7c10f06cd0fd65318a0b1052046453b8dbd0ca6173c2a7834107e9153e25883f595da2732128c2ad07e904a6094816505a6153a052c0a5006711e401940a5869e029c052831f0e7e15841558250886b06fc56c422587a60892000c001086910ce0008432809b0004026456980022baa21fc001087d13ce000871a899f000456941a9800206a2261c0010f85019e000806681170004045439380020e4a1fcc0010985099e00082668543000415043f58002394a0bac00102e90e0e000857c86ff00041fa415f8002057a1bbc0010c8902b600080ac82af00040ab42f5800218a2097c001025d0afe00087a4815f0004057402b800200aa15ec0011b6d09c604480da84db18bc3134255836e2b9a129c6af0c4507c620b8db2837b123428f867083570c24327419b922625bc15a81ff0766309c31d80a3146503a629380e882df13743b0416389ba1dc2098c0010a4a13b40ba410f853e248207bc3410cb103a600083510aed02ee392891e816f00042938ace816b38ac1be40a38002149439984ed0a7a137414a81f10f85018e00089e5055a0dda030c0ff1cc9017e23c853880bb000434240538b320a7c2e04039871216942cc40338a96142c0748462803306544ab803905020fec0618dee801f000408a810e800f03dc0994003892a06aa000c00700060744007800102322bbc2214001801e001c00181d104e200041fc8706801f001c18f819b00020c743968271016a0e343bf4003800e0174029800f003200cc08e858518160dcc2428ac9000614fa029c58504e2001c18e872f000200cc39680010d6a19a40cd403380ba001c02f831f00661aa4177823100a61a8c3cf87411816049c1b98af51929014e02e8007063e00cc177823100c2018c17480bb0146094c0fb86a90e5e014c1b98d7115ea1cdc306873a80a7017414b8c0b0b6619ec34a8699091a16f405b8179183500ce2b482710e5e000429786530cba173c2a9872d0b0a000407f8007063e014c01986b480a700040db8143024e1dd2019c007000203fc0298bb706f210ec19f866d0eea133c324812706fe0afc15e8143028a06f4019405d80ba058c138405d80ba001c18f848706f9017602e82710262058e00380010b0a066c3ba81630d221cb20b1cdbd0ca6173c00080070566049c324816f067e0dea098c0070146006418f8e27040a0ba40b185130d7e000417a405d84e203fc003806100ba006400782551c02122408e8383036e092409880010b0a2ee427e41318262134212ac25503ee001c00c800f04da047424286f48707001c00c800f0d5509b600080ff000e0464713819b063a1a7c396425581fe001c030805d0032003c120831d063e0004396819b023a14746fc81d1177e1d0a0c9c3b705d905be00381b703a2162435a4151824e0acc0b740a5858a15e204ac4df0b31001e003800104da02940518095003216141c1831b0e5a1e3412a81d5032606fc73d833f06821d0c053816515e60544252804e84ab000412a87850706001c000831b0e5a1e346dc86550c3a1dfc08c8e6f001207dc1d186ed076f144c21e438384aa001c000878503360c84000878d0a3214bc32986550b8e18741c18743056a1464000877f091a153471f826a84ab09c412a80010ee90956000878904da36f432d85510dbe09541b6c4dd0e650956000877f0f121f0454d84f309ba11bc2c280010cda09b46de865f0bda194c6f2851b0956149423c82550a761de41dc84e3067e109c1b6844d038206ec1db4a9b80021e241368dbd0cb6154436fc5990dbd1f06000878904da36f432d85511b6602d216dc427089d001e136806100be01740008271000e0e8c16d8a9b0886064c2c281bf15ae31843e0872d05ee39ea54dc19b05b609c41fcc3f901fe00043ba851b0d1a37dc3a182b307061cb216dc007074609c4000826d014602540db81d50f821cb422182db0335110e08c843d0a260ba2003c26d000e110c0db82710f83017c030830d067e00043e08774899f017c02e8a9a800f0004003877e8887017c02e83f908762da4753858487f3017c02e8442800f0004396827104da017c02e800708760fe40db844384b216121fcc00105b6066c10282730e850b6e28e852f0caa171c030805d05660b6c1fc821285eb064c2358778800f00043ba827100021cb428e80611a56017c64482f71ada14bc32982f500c635cc22384431aee153400385370a6a122c267878495eb0cfc030805f0e8d2bce2168dba8e5f146c28e872e87cf0f9c25449e587ea2b4a326c08f172619346d0408f811e27945c444e189c2106427a44359b6e10f21dbc37f00b610141db44338a2a10d4219802a94bf27f452f8341145518561ab84af0c2a14ea2c7c52d0caa18bc4ab826109ad076628c84df1bf6163c1ce89570cb607642a880c509e9))))) (q (q (q (ReplayFast.packedGroup 6 0xe448f41dd837e1b2c2498a6f00be13740ee42438a4e22d445986b70d661f5445485310a36196c329865f0aa237942f682a304860cfc1a283430a7a14ec237847909ba22ac27a8427089a0fdc6e342438a62194c6f286550bae171c454851b0d960c6c43782b50cc638f40a5823f1156090621686be847f109c22c844e8413224c5088813124e082419f8ae2831b282c456882906360634082898083df004404d81ef030208fc44d89ff147215942358655145e18bc23c8611146a0f4c1278e58847f06041208479041208ec15d8341047e0a7c12140fd81fa284c015424389f6093c458846b14d50906244841703da082411d82bb0682170c11fca8114ca0a2c416423b910611ac4e54209912611ac50441ef941629dc51888ad10522a0c4e641819206244c42c892511e62a0c3f34111913611ac517409b80221214565808b005e07bc0088acb1b92121401784dd011606040db833f034e14cc0ea8361019e13c404d8111092607744ff8819145906060088acb01161214017818103df2b24278418189ba06dc19f81a706c2124c0ee8a311472244c392831b12dd04464b786cb1311026e16189bb097a12e40c0402f8a7e069c017408b813602ac0ea4011802204441a78573002a074453b8a6314e6022c28d8189130236f41ac865501fe37dc317850305662734293861483cb0ad42f1416986e610fa088c011010f021c0888168834b0d443d6837e82d307440c4818b03da06940b481e508fe2b220f6c479009e0f8430841e5834a05a405480ab038311fc0cdc4f10a7d062665a808907da380423e847f015e0dfc1558e38810f07441ac818907de0fb421e80871c01063653b845d1301061e0b4818a82db1344276831f00c50046008816d002a29d20b6c01102da0054518416d80220c8c08b80150f061df43c08a77105224845318a6914e60a7c28d8dbd0426197c0db85ed06ce0cfc045898100320a7c6de865f0bda0d9c3298de50b9e146c10981c10376109c15982d7024e0d1c0f681f9089e0c04238863681170b1408c812d0dda063c0f3808a82a304641024139874609ac1d84117885a19d2072c24f09be1604104859881a3148c0a840cb8aaa12c205ec27f0541014e371852a809b0a9c20e404b82722622023c4d10063091c01882428083091c121804700630344037402d82322bb2008c18d002203fc026804100a611fc0888133022e00c40168527160202f402580990bfa0a24149806f062e091415881f7030e1ab423a8a7e80970634029801108fe03fc026847d015e11e4088804a817b2c0423f8111026611f426884bd0bfa0c3415f80af047608fc2418270805b063400880ff009a0104029847908fe04440b48133022e11f40b58321033635c46478cc500ae01a4072802d013217f4037866516e636040658d89080a07942df82851a9a355405e816c83cb1d1c69886a1139d032e1448ade805b05ac15f80af19ee0d946aa8ac501962dcc0168be08337063400880ff009a0104029847908fe04440b4847d09a217f46ee80ae809b1d143c787770d1a1c22020c05300820044088804c830f26241ce8982809b11fc23e835d015e11e4025c1691bb9010602985370a6a004408b847f08fa0634190866706c20264143806f0d1e044426884f30616090428a87870099004602580110082014c0c68031030e2c04293847f01320884144819b0a1e144c0e4c007062d066e293843d0336002c16680510489061e23f847d0391012e00880411602149c029847f08f2134425e84b9000e1d2c28982cd059e0c9c21e8485030e012c03c82a080830044029818d006205ac19081b3008212142418cf703ca030c6c241e59882323c6b88cf700d204ec1ff836510261fe4403803b01ed01062688dc50bfa14ec25e8305036611fc23e82bf015e063c02080cb04b20904417882b03ee0a9a008c05308fe11f40c68031060e0d340f281ef004201f400880790dc2083c14141ef86ba07ba0f2c4d1044607921a6c30700a611fc23e818d0062199c1b08099050e1a3c0f2c5370a6a1344185843d0336198428881e48617143c2898acc860f014c23f847d031a00c4190835d03de0c163c787090e4a1b820f7c2bf0eb202ba0cdc43d0a2a0e8c24584a10c46185c2e6865b0a6228440cd898883931a2416882bf069a06220cdce17027307fc4924053831a014c564853d0a7e1344744850b0a4e0c846b88d871b02066c6478139026e125c20580a90156072421e818707d6130a0cdc069088e281c1a089c881a736bc020818e813b12e42684053813a0cfc0c6838b0a4e14e426e80d30ebe1e2c02986e081a7066c04e81110266045c0c6838b0a4e14e41ae843b08720c140f78511059a0c2c0ab820f01a6103c6cd40d3898602bc06980d9048107be18981ef043e1344278820f0136383c1fe4305831a02741c585270a7210e408b80ff09ba0d7419f818d00620c141838515091613cc26884f1013610240378489036e124c1fa81f7048a0a5c27b863d0c86195c2f6853106d628e21fac21514220b7c4c4419b831a02741c585270a7213741ae833f00621a241fa8409091206dc0cd8493946e1b2c540419b83ba066c4ff43f589860afc72880ae87170c841c5409d813a02a405581ad034e130c1f6818a8717192c1b08dc501320a44143868e831b00c408c87a3031a) (ReplayFast.packedGroup 6 0x14aa1acc88708d6278a029c52506ca001c255851d0a56196c2a882d100a6147429586550c5e194c1ac814b091e182c1dc8e5d074e0dac235889d1122109c263436b8a3a28ec500881b0ec60aec263842b03ad0d9621684790d7e25a429e42d18f4604642b482d10145014e02988a308d6292a029c51d0a56197c2f686530b9e19542eb8053068a24321acc51d0a56194c2e786550bae062c1a2834d90aa11ac48343458cbe17b432d8551053e1cc42cc434383020bd4177433d8c56003a0afc2c70302284c0af40fd82ce03f2164c2c705920b8c509862b00550cce319814482e7049c0b98648825b149409680a715920ccc29d42fd86b609dc56440538a3a062c3e4834105fa014c1b3432f933614f2139c31f0a2610c4217805c8317090c4c2834104e605c442d84b10fa103be0e8835901de062a196c10103af173c09386490602075c13e821b0b52151424c84290a990ca615d8748864f0abc00e431788f20c4e276873309de130a188c12708a10c3644688d310ca22942568896861711e43084309869e2b22183c5f906f50c1628d851d13b10c0e28d851d13bd0b7e0ad802a85a7147428c89ea856310744b8896111c212b44a741618a320ac208ac2d302c1003e08a820d0416003a08ac2e705de04540af400f801e057c17442b18a3614744ed40f988f203e2153cdb90cbe17b42358aa3108206fc1b4833f15d10a2e10e86cd083a25ec121896a850f2ad44f7893f1442090c52a40f981f214f2094c525069e156c019854b0a7606bc0944283863e149427680628487093c3e440f381e60c42120c47d015d08ee293835f08fe14f2104c1bf042503b6076831283e30af428a41ef885a1452099c0f3014d03b61618309026603b41744181823606020efc00f031d077604584888303044c015416388d62a8a0aec2cb06ae0be418b847f01e604cc1d7833c8297227c2358a46819711ac41a40c5859612cc1ab80bb81e60c5a05bc15d065d02960e98ad0813b1e8c2b44053853e187a025c48d15b5004612785f6800f001c008809d00962a04459846b14da11e4389892313a6032c1c6898680970044003809d016e02940c0846b00a6262453780331422012c53f882f091e041416f40538a3a11ac17880bb085a014c32a85d7018a0e3433487e6818b1afc0a5803312be0aec19688df049e107205dc51d12fe19a441340a5800e02dc178809d06c6004405280bb02c600cc21686bf08f2052c30883d300a6195432d85d70c5e15440ee8ac90a7e13742c684f709ea283453c80c505760cb42d8839c83bb0d541e083e30879058e23582f10dc6001c04e882714c21dec093816314d6182c0fb831f0dae04d464740bb800e029405b82f10dc6004435c87d51152058c6de81270ca6379405d88ab006610b435f8e33063e323a05dc6b9084e113c237845711621e440ef8131115d02de04e80070022077438980b708f207bc2358a6f017625fa0f7c0b7030322d4437872510b102de0c0846b03ba1c4c05b84790ef5077611d818d806610b435f84790c22155c0f641818d7202dc44140cb905a299400888b30f16001c05b89d302c6049c065831f06f2072c09b8c8e82db03fc0a240cb94ca0cfc1a78a0f096217442eb83290296053c1208a6c814b299c4178011116a1e3c00380b713aa049c0b180cb014a28440b6831f099e0de428681cb05d204dc1e08c5c81971e3c00380b713aa299c4178011116a0cfc1a78a1102da032c194416d8296053c1208a6e82c737140b640a5814a001a088c6410a75027600380110f0629d44568a7708d629a423c86110f2229cc1e9813103be29c2003c011000e28c451b8a390a621954317889b08d628bc23c861107a628d40ef858d06da28ca04dc30307ad001e04e809b000e2a04532882d1b7a06fc32a865f0c5e17b41b4833f08d629b423c86110a7e058c53e4007813a001c23581110a6220bc5378925037e11e401c8a7f09ba137c3998a7a8223196c32f85510bda04440db81bf104e1f9c0f8804e822300441c48369123e0cfc23c842d07b21afc17c853d159214fc278840b11e63714565829313f1043e0df8388813b004445a85310cbe17b432d855111660a0c04e81b7116a22a428d87d50a62197c2f686531bca196c2a88883024e216414f85991b660d9c26e8417067e14fc027846f05b622aa04ec8b50a62197c2f6838910b1026e53b8011115a043c53a4007831a026c003828680d3137402f400780d2149c0038243146d001e034852702222a0441681bf124e33dc19f84d1160214f4111809d08fe001c186411188d6077441788270a62013c02f865b082e1c62034c01103de06044ff8a39137201a42b282bb0caa0bfc3178111067e11e429f861102c628d20c0c20903022a044168a8313a50606008820908d6077440388270682013c0c084170b8507760df828b03b908260088813041206fc145cdc519ed0a1e0088893116a22cc44d87d5115236f432d86530cbe15442e785ed0c12220c141c85904e30a7c0f1c59903c60d9a0f7ca7714ea28c4456810f94c620a428d81bf021e084a0c6c1ef0a4e004404d818d146e226c121ca390a6211ac32d8a2f0aa2013c02f84170be506362938011031a0824293824308d6077441788270a6211e402f86550c2220ac26e8ac283bb06fc0ee833f0a7a14ec23c84dd14da)) (q (ReplayFast.packedGroup 6 0x194c6f2865b0aa2195430e88a311a61f6c36386c9119a22ec46388630712139c151848d073a0ed40938399054a07ec10081bb08a21394033416b90ee04e4462415f93de27ac4f6800313b1051652a80031479018603084688277137c400862c822f2aec42588d3153200240df83a308d203fc0c9410d8a26057a083ce21062d04061a781a481f3143407c405780ae18ca042c0590109038628e8668818f15cc1c140038a3e000a051c61d0e4a123c39588f511de0e8c28d806c80d314c432985cf0e4a09f448c40198fc212b43fa4005820e14c432d855101460064034800513de26fc4ec851b11f2166414f84dd07960cfc2cf401b82b60a82002c107000e028c00c80690a62194c255851d05ae00143b2881d007628f2002c4ab000a07e4159865f0bda194c2e7865b0aa219542db801b018e00ec4208525068900ee01d85cf05661b0419640c79cce1ed200dc8310f262a3c27082a30b320e2427181bb027618dc18040058fd624a401d86530b9e0acc36086550c5e040409381d70602001426c80c70036081a034c5310caa171c30e8653091e1cac608872502720e8c16c826b0a9a146c47a4019814614c432f85ed0caa171c034821d08ba0b7427f80e113de26fc39a873911f20e2414f80190795038622e821d0e4a005447740a380a6041c003853100d215fc051805b134a14944ba834511c9016e07f86531bca1954317861d02d6123c3958c111cba0a941d1803f087a10942a681db01c204342bd854300ae016c228870a8147014c2bf8007020e14c432e85530ca637942e7865b0aa2195430e80a312f625d44a689710fee1cac09381450a4a0f141e4845302e613d4237816e8147001c08385310caa1874051821b1821028e029857f0a62194c6f285cf0cb6154403489a50e2e254c3fe898d0c12049c4b280a3022e11bc16d89968437041c02985310cbe17b432e85530cb6154432a862f0bae1874034872b1cba0a9401f80150562048c4ac86fb11b21fcc27085991b6607ec15184e307920cca091c5310caa171c14581230fea090c3f041238cba154c32985cf0cb61544304812711b60514084c3c91b65041e0038053083a14c432f85ed0ca6173c32d85510caa171c03484ab024604245298a8d0f6627b441f8ab50a360acc16b81270546041c3248301068e0d240f0821b0c6e16a420c85a11b66081a084c05300d2001c091841d0a62194c2e786550c3a12ac3928475040607f416c82a5021209f63f7801511fa24b4304890c821314c432985cf0ac6009441089c30eda1dac17f83010202152413e8108854b0e9424884a082471074152821d0b6901a617e800700a612ac298865f0bda01a409182c913de23e440489bf021e221a164c5310cbe17b432d85510caa18bc30e872518221cac72e81fd11fe23c43f188530daa23d410183a509c20a8c49381bf020a0b22091c5310cbe17b432a85c70ca6147410e83870272048c0828177108220741c487ea824700ec2e782b30d821f5c45b8123065904e629886550b8e187424781390e5501a6298865f0bda15fc18a806911ca1ff443a89a5021e25d2034c5310cbe17b432a861d0e560e8c03480ff087a39a4285830d08d605dc1b5c8e3133a0e244b94315929a256446c87f3021e21a2034c5310caa1874608848f0a4a0c34235831512f623744b980690b1d0c5629883150fc20d144014315924e06fc19f84690a7a11e44c5430d90a20c0e436834510f50bf602982d1883a14c432a85c705a21c9422288c685a3112c43142c9935213f413a8632854f26b443a42a5854a1072141cd791b020f0c6c24209883a08744e1880d0412222a0f8c1190f460c7c19e41df8742142c265416d8a260b2207cc51301f21afa0a3c52503e102f62898431085e0bd4175405380a60b0c294816c80cf10ac7084053828e149402980bd001e077c3cb82c5040a07ac17e811b0226374c03381ef02c9077e2928365060614ac168865508d6175c18640bd89da149405e8797058a156417e80af050604643768569057e0224315820b03bd0a0e05e8797058a1494181852d0caa187415382831cca1b5c08d82fb80ce0fca153c9ef14aa0a9c46440bd860614b432a85d70c3a14941b2828705060b44235830d0f46046437685690dae0b1c05e42d1955229344f38a1b048624da0f8c06703e10a0e0fb820b041a065c60887c70579065e0fb82e507cd014e2928053058605b618d80ed84460c3c1af80ec80a7014c0a3c7bf0505014e02984ed058a14942ac879705fa02bc18a814706d6046415f8758828f001c29280530a3a14ac32d8551058a0bf42ac8797062a0ddc168851d0a5619742a986531bca173c32d85510a4a13b416285590f2e0bf405780b1095604b419f836d029605b423587d3114622743588857091e0ee4270860b024e05cc21381fb0b1e0bec1e2844f09c618dc0cb814682db1474295865d0aa6194c6f285cf103628ec5258677024e05cc30583a3078a07dc0b6819286db147429586531bca1b2c1a281b7091211bc1b687d110ba1a0442d436d837e11ac3f443158a4a11e41628797079e07bc18a8066867b15a419e43138a2618ac0af400f8f46003c1d4844280a714941b2805306d61e8c08c8569087a0fbc1f4818f090a0c4a1b5c36b0ea626f21b5c36b08d6214c44283451b790dae20688f7068a) (q (ReplayFast.packedGroup 6 0xe8c1ee8dab079a02fc2b88191024a04dc645406787320ed429586531bca19542e3826b00da37d42288a1515120a741e5405b802a028a024c9d90e4a23d201dc4950cb6188432a861d129e1bf437d895311b20ed41cc8c11002a0a940fd8201096e13ac4a582190b52151421582c10c8d009600480908037002400c80050212255200cc017000a0584295865b0c42195430e809d023210f41d180910e56057a004c007002e00140b0852b0ca60024012801900ce006c012849502c20e7c1da852b0642194c01d849502c214ac3298395084e109409c8117103a291c1ee81271916056409b403b89ba37942e787f7024e03ac0b9401b8caa175c02d8a3c803314ac3298de50b9e195430e809d023210f41d1872b103a294451e8127092a0ed40a640098076002400c8017000a0c8424a81610a56196c2a886210caa175c268801b00060ed41cc84b7021e012409388408037006c02dc01502720ac201dc0090032005c00281610a56195430e865b013a046421e83a307ba1cac2a8862109a2006c00183b5050e21041628127194a19bc09b401b9252025454740198012005c00281610a56006c29586530b9e19542eb81210076005409c80190c12259a01dc32b107a00ec4d040498a56195430e80150e5604e402d81228037194c2e786550c3a1e8c04e8119087a0e8c39580f5058a39946e9820b041a006a004c017000a0584295865f0bda194c2e7865b0bf60024190841d00d22abc15986530b9e196c2a8883f151a24f42688ab5024e166408783008013027408c843d07460f7402484d1001220fc5468ab5127a0ed41c483cd0282313a024c049002a2aba033c32b12ee207c01d8a3e804b058429586531bca173c41080251482019c52c4121931e04e4545410f991e1a8424b81e9077903d641e8a8b0c12287a030c135026e03d40aa4049952621143048a24802f005c0248061129a01964788725137d0186002804902c214ac32d862100c2197c2f6806511e6201c0df838913a5042647d872513d5019600281610a56196c310801700920184032865f0bda0c540b0852b0cb61884164815e80cb0c840b0852b0cba154c32d86210caa171c20e89f3101a270c4ee89d1020a15ac0df83b505c208240a48503096e07dc14b8065042101864458061110502160bb83888093021400b800502c20b44024810f0fee25d44bb810912dd043e0708139103901260038085002e001419081610a56197c2f684d1021e05dc0bc817118822f84662804904f1043e1b78cf7052e2b2c0458487003a0efc6d78282810b005c00281610a56194c042810f10da215c15985e3113d045e32a85c70ca609ac1ca403b85ae00ec10e410f800a05842958653002e02140b580070a56195432d8193119221941d9887a810b22c46f285cf0fb6233445d812700cf0ed4229845102e611bc280833f0d0e0e6200bc005002e02440b0852b0cb6154431086550c3a1344003815f0e56018403389c102762712033c1610a56196c31085510caa187439583a707460a943178e5d1822197c2f6846b00ce04ec4ef880f13ce0ed4493842d07b239a443c83bf092e02140908ca480cf23ec405810f13e9018644688850006222200bc00500ce0584295865b0aa2188432a861d000e045c0308017028a1cac084813b1045042624a852b0ca637942e7865b0aa2188432a862f0c3a30443958e5d054a0e9c09d876f1486246c23583b5024e0e7c0fd817308a6114427481a108e610ac2d34017800e13440b0852b0cba154c32a861d103e294451f872b024e11ac1d18a49085a1afc1ec8e6908160efc07f80171949018600384d102c214ac32985cf0cb6154432a85d708d6062c0848061034a1fac04a8840834b14ac32d85510c42195430e872b074604ec41d842d08f20f647348463077e07b41f0816f9c561932030c1610a561954235800709a2197c2f6865d0aa6196c2a886210c5e18740df892706de01541a4834700c205bc5518a8f085a1afc1ec83b5024e102c1df8ca482df197c2f6865b0c42000c1c4892880c330443958e5d054a07dc09d8061053a098472c85f7080215ba030c90f00c224ba084c1610a56194c2e786550bae062c235865f0bda19742a9865b0aa2187408488470fda20dc6d98255071104260df810912760e24558410998221cac0fb83a3021203fc7328e691431042623481491256042454a411782c214ac32a862f022e215c44f88a1114a2b1c0ec411782c214ac32d8117032605bc3ee41938aa2188426f80030b32216a0b7c4950a56194c6f285cf117a0ed4093814d873205cc0d28452822f14ac32f85ed0ca6379432d855110c2233c45c87d9118a36cc2cc829f024e19dc1e184dd06ce03ae229833f0c69019e0028161000e019c295865f0bda196c2a886210caa187432981bb022e05bc42588450fde1a7434d8833107e0a5c2738e6f001236cc0fd82010b320e241da82a506ce07dc1d1841701860fec0db81b910f2013c0c98e1105ee0bcc41c80ff0856053407541bb8ca637942e7865b0c4229044108a5914a600941da845315ba05cc0d2c46f09ba13120b7c4d1022e212c42287ef106636cc1c4829f076a105c0db8d670cca122208bc1bf06de045c49e83891569045e0b78009073a0e8c0fb8193022e03fc14f8469125905be55d829f1285019e295865f0bda) (ReplayFast.packedGroup 6 0x1d6c3e681d717fd00a601d831b003200a40d7831b05ca08d411980170032149407a81d7022d00a600b831b0a4a00641b280170a4a00ec176811302363a8c17d4017802e00a418d80e28053005c16280290cde04dc01d8019002a295c55c89411086042414f8017058a05443768235045a321a014c017058a1e5c014820b005a06040c883db061500b6014820d002e1e5c10584d1000e0b146e9840b057a00ec00c820503b618e421e8233093e0ef41f48515011a00b419a833f0a6a12240db803b041a005c3cb820b057a006444083690bce18740cb8122805b397c565828f022e018c42484df109900a600b8e65000e1344014842d032607b421d812502dd00a673282c50f2e00640d08177032216fc12b812f00520d6c1bb84890a6a0fca014c2c5014e2a1c05582770335005e01d8017005a1e8c08c809d142618e4056801906260bd40aa833d046613440038009077a04dc06c83ef07d202dc6ef818f024214540db848500520cfc1b485e70c3a175c2ce8040805314fc0ac84dd007203ca00bc0290416005c29382c303b200ec01481f700fe005c16180490a4e006411d8065000e134423d8045005e017401883a31be6044c0c2813904561874047864d0c76014c1bb405d91ae28ac5568af1037500be4538a5b148a28140178a4e806312a430e863b0c4617b444081730062078a022ca2311962acc5528a91005f053c1da8cca80531c3400bc07f0032005c10584d10052011423b8479085a060430883d9087a0f7c017804e8053005c105807f0076006400384d1024203f402280bd02260604099817300ba00a405a829f019a1934711822f1ace357c1e18262819b120c1f081630c9502f605e831301990116049809f008a0c9a07ec097008a0512066c639026e03f2018c29f02e5005e03f80310236005c173407f80fe08b411a823305ca07dc18d803b003203340a68121000d05360d781b3016a001c06c81390c36188c2e785ed037205c414f8b65187605060a0838881b32afc54e8a5f011a0ed40d58d8a811b053455f8a9d076a329203fc31b00760064066808d0a1a05b40eb807d00fe06b2066c479085a0f640f6802f959613c4017408d803202d42688007063600ec09081df026605cc14f81a50876046c066823901b20232066c29f019a359c6af863f078635aa0d2cc3b0472069406cc423090603640f0ce1f0a7d077e07f82ec8243295c41289c714b629145028a4f0a42123409383b5057617c2066c2450b7e0a7c09082651ace0f1c0668d6a821f043c00341dd876a05aa020c04113e10166207853880832adc51184ad128100c617580310a1a0b1c02c84d10081005e16182c709a2005a0d6c093013e0abc0d64059844e2b5402c412f82ee022c38f8337025e1b9c12241db81921e5c734811507220c2a0ebc485065d04260848a908373223c45f860911310456732811505e906ce46581bf154a232c51189af13e106be40b884f0fe2204441289b5109906b604f80a10d9e1a943b986f90f9a1f3c278846081e724441a0890080cb059c0d681af0a79014e6d984f50de2137c37740498a4e0d74110830e8077014c0d982c3037200ec07981ea807706cc29381b90d760b0c00c81d703ee082c10681d900ca0af428a848b042a052c01d80490a61076621681ef03b20cc439e41d99c4207bc7348ddf0725075e38681b28377053c665406580ca0e74362846b0f4d03ce29384b306ae03ca0dcc019063600120d9c019000906961928af6834305dc0f9819083270e5c332861083230a340c58a8682ef0cec0bb8a86831702a412d8177866a06b419d40838782020a0a6c14d109d049624184a4822f049408b8af682e7219c0b8c46b127104fe45b83b5118902d633285e503ba0efa018c3b705d5005e00b8031027e02d20b5c48d096a184c25141638a1614241d0415f8936077a0accb771b1a0f1c6c540178496005c123414d93fa049c54e4145815204f400ec4d1003901761d4805c827f0264113413d8152025c1574139982239bc55e41358b1a110426a413391ae11ac55640639b4a018c5cb410f89a2043a092c979028204fc6024123919611ac552412196722d941308b56803307c418f8018822f04f4588410d86fe0c1a00cc019000d028e05188d481d71934003408d811a373c32640c9835604ca052c797058a10ca046c41b07e1018e1e38da88033018c00c80a5090e0de421081008033029405a810f1b9e02341c783bb0142006205ac04500de046c177406380c608dc11e80b505dd018e06480eb0bca370c20384bf0046018a075c10d090e0df411886d705ce386c2898511058e1efc1a183e10741032608680eb1b9e02361f8807904e610f408d80c915a20232086c43b040a37cc22d801881d71c740758caf16dd006621d83a900310176086805c821f2dcc6c283c71b01042609389f081eb193c0d9853c81d730c41e18b68817f0a2427840a388d62aaa034c35715c9019e293805e80cb3884361405b88da17bc1eb4059852614ea024c34510be11ac499403b82c62322012ca8510f5006e23c8732803304341744017850a089a004c09d1c3900160038009002e001400c801b004a0c840b0852b0076019424a81610a56196c3108049076a12dc02c85fb0caa171c329839909d213ac0f082190b5a16ac70185df00b61ce440488f900ce)))) (q (q (ReplayFast.packedGroup 6 0x1c405d40bd883a03ec3aa4071812201cc0388075011e1b6407d86d113ae0c6435386a9017a2f4465e879d0306174a05dc6550bae000438a80fb01b61d3a04cc0990dba02443928764816314c4048409d88de177204cc0010e0502463e580010e4e1bdc3dd807100ea039a045c00112e1009e0638027067101ee1a8831d00f5021615681cc8107071c1bd400b9c56033c00540678002014a02fc0010641016640a88170002028c39287e480a700644d840438a4e0572017c58305be0a3200ec01d03fe0a7c137802f02f60b82017c5c70bce05e41c4401d83fe16e42dd85c90bd602141704011802219f410b401b88f2006c30883e31cd1006e23c80f10002007400d843b00a603e408e8043085a04940174053803a041c2168124809f251c26f8948803b007402780530a160492029c01d01da11e4029401d9c4211e400e805f039e05fc35f84670a1603b402c80ee80bf11e402f850b08c60e5c00e8067000203c4075818d090e026202fc18d01da017c04584f080cf11e400e823b05f2020a00ece2108f2007429382f900ce03bc07c842d03de377c05d4067803a02c4033401d803a027423c818d0a7e14f428586bf03460014231837108160f4c26e8001000e134404883210e8d0246019809113fa2784001826d0269027600e84790a7a142c23183970002063406b80cf01330c84087401d819a027404c80cf031a0004190801c813b069c0c68e2108f202741338295081e0d8408581d4813b069c066818d013a0a440ea818d00020c8406984d10491034e02f850b01a610f2066c18d08f20354066409d80be142c04e40cd9c1e0782058c481081e1842051c8050ffa026c05187ff0a5202c405cc35100d61c4a058c0cd1009028e40280a30a3202e2051c805083a123c04d8dfb0caa18bc06e84dd09ae093473887f500221f82047c0db010d01860e981cb002e13b4057403f88fe0192012c4970b46018200cc9a501360094391803f133a023c00c403f934a026c293841d004a23ac00a896b0e4603a405184dd0a760d741af833f0a7211bc4bd872108aa11f44c389930c160ee440180af074a04ac2138385007e07ec0588299005a101402b40a3802218c432b80d8804b009407e897b134a028c00440fd90f603f40df880281fb03f401284790a0a14f207ec52701362692066c7fb0a3602e63fb852d0cb6154432a862f083a123c00285270fc203f426e80b909b6093c06687f481731fdc20e852d0caa196c2a8865f0bda1f8407e85b70d0619fc20084d31006164c3b483891b66138c05c819502f2194207ec599100503d615a86fe81e718242aa84ac81df0afc076c47900be0a5429e40eb8086000408e400b801610f2034c2531cdd016e13486790b7100ce07588d100b6289c0198a5b08d62a9c54b800100d226ac424843513ed03ae02d80eb144d016e00089ab0066296c4a28ab309f2385c2e585c70aa2179c55f829f01ee0d9c4fb833f160213742cc4033957a0004559894501da27dc4d58a9701de2a9c02d8033144d03be29184270bfd016e4a2824f13560acc216848f09f20f442ec863100b60ca2076c7c501d103ae00a8ab281b70b2c2c180e881b3115429640cd86ae14ea064c4ed04762b84057404d88ea013205ec1e70002083a05dc4850d26119205bc2cf1bc102d63ae87f0815b09342c040ab83fe0772053c1ff0be902960ff8e2881470d44572401995ca11e41ae84c30476149c00c409d87aa0f64057409b810e0012047c42d07b1021e0048015010d01660d48058811b1044209853e810332d40e88e010f2204c4210810c80ff012c4a14009800a0004004405b844a3962004c07f001204a4019855b02c2003c5438af307c9002602d807f091e002428e82b3036214b2004c05b00fe116c392808111ea11ac33b88f70746002202dc57f00fe0ee41d1805b025200cc2ad800f15e62a1c21e405b80fe15fc29686550c5e397432d8551000e0ee41d2848f1b8200fc1d1845b011a016c2358009004a258c471898b0e1e138412784c703f63964215809a801310b423c8e690d7e1e44098800880b718bc247886b10a221c412784c7084e135c72c840100b50236434894b11b211ac12789511cb211e416a408190a6079443f407f883a024428e852b0caa171c1d9844910c5009e013816480d70c74111808104f5019615682ab0f6202ba01dc49d0075018e29380c480bb0a541bd40538a7239242444049859602ec19b4045884e16ba020c527022100ee16681f480730744077818680630ca4093823e805f12ec26080ea805b146c201401989060ddc1ae853c802f0d4c2fe4009878201ac004400f815202ac1aa81c0801302a405583550335000600b80090f2e0b14000811b0226051c21c841e8003005c2928009058a1e5c1028e650192082c11a82291ba6003c000815b05ea0e4c1cd838102bd003e0048e65041a082c3cb8017014a126c08a40018012005c29282c51cca0814105818b003200ec1168233041a07dc3cb84ed0ab204b4000837707de02bc19f83a301b606dc44083690bce187425481228013003c00b852905860024076400f8012003c00b852500320d9401d8881026605cc14f80a31322093c27d89a28053141c304400980520c6c00b85250032046400483ef03ae063a014c02906360b8c00b8525007600640b686cf0df2) (ReplayFast.packedGroup 6 0xb449480230012009c00285310cb618840038049127a000c49d402d802e002401380050a62001c016852700920d14528805d0b0e294a016c0230009009e298865b0aa2005c00487ab0ece1bac20b8db30f6d009617885310cb6197c2a885ed0b3236cc1c4855f050201da004c01700020024013809b0a621c9432d865f003215442f68270801300b404d85310caa18bc0138009004a000400c870512ba012420e8ac712ed00b6392802781360004298865b0aa2188432a861d0ca6006c01b8009004a001c023804d0092009c02b802d0a32012c09d801880af14c4329894311ce02442478044809b000437886d3091e1b94022c51b008901262768ae10476006c06482bf0071011e003823b00361b6c4878905121a000c030890a805b01fc20e40278e56129a004c5310caa0094016800903fe006c01b846b069a216c43182b50a36109c0cf400980020024298801b006e11ac4288527004d00b6000804c804b005400485310002006c2938357006e0be429d846f09ba11ac01380250fa1009e000865507660c0a012c531006e11ac32f85ed0ca6379432d855110b6215c43288510a36109c01682a309ea13dc23a844d0536080c0fe800707ee0eb402b4023895e00d40314013804e00044d380671446004c02480e313e20acc52b894115720a7c00d8037003a1ef45488025084e049c63f805f067e008c285850d0a4a09fc19a80350aba011a02fcded0c91008e09e853b004610fc05f84ef158a096407f808e8093017c29382cb06ae0122033cab915222504191801b003a004c52b87bd156e03cc4f8823b00ce018606481cf007302242ed40278036048a009c05b1196006c009801f83a202040c4847f0bb5004e00089a715721ef406d89f1069e006c55b855b006e2a44213801f0066003c01c858b004e18c40568012803f0d3c18484ed00c211fc00f40658e5624fc49d80031251017651e808b148a14c432a83b31229016e2358059803600da02ac055083a03940294055856a015437f8ab680ab0ad407285e31571001600b8004806f016c03a8059126a015429886550c3a24cc39583a3091e171c329803704d60054483840d0b5d016602a80650a62197c2f6865b0aa21c945238aa10abe025402c833f00ba2a7a03ac05b00aa0194298865f0bda196c2a8800112e61074471855f012a166419f899900bb13742cf405b80b600044ce405b80b6015602a8a1d000224e44cf82b500ba2a92033c0e50065015601b8015154900de01b801d00aa14c432a803700ce0ecc3f44067800200dc0514055906a00de0038037154a019c0328a4f037e01ec082893903fe0b842e385e707122ab201bc06700f60414206805500ea06fc0e185e9042614bc070856d0ad609d432a865d056e0ae42cb8553028600dc0ce817d0b2a054a03ac065148d0156206806700f6041403285311bf2195432e861d0b2e171c1d984cd0aa6040c388820300aa06fc48b405580aa05240a18083054a01d2041c5670b2202cc0be819902a501ee000899f081a01944b9852f0cbe17b403381bf00ca00041b5406791861034000852f0caa21cc46083b310b9019600b80650f5e03a2032c017154a27a4000899f12720acc02ec5e3155500e62468495156d00c651181ff12d9008e29e84150a75005e00b81d1196a008c04b8355010611fc26481310bf1009e0e88cb51c72007c23e80268047005c0e8801b004600c429f847d003d00c665a8353069e0ddc01c8e0101120902011c1d1004632d41bb8e0108fa14dc04280ae80470a2402e40178036008c043801705a614b41ac86531bca1954000800700621f5c46088b7027e109c18840318b8e0a9c23586bd1069008e1a88527002e03a404f8110802f005c074801709da019401183bb00f5005e00b801b00620d3c18488e908fe019a018c01b010e00041ac851d0a561954018865280cb134429280b909a213b4032809302021e6a032c4d109da021c000801b00c20274264853100ca19543298bbf0063171c6f282a7055202642eb83050156221c42f87d71182231c01888b681570414065409d89da005c292842306ee11fc0ba4099902a26cc35e8894803f0dec1bc801f04a10246545892b00660004392898e811f0acc6f480d10b8a11bc2e786070a7901262cd804880ef06541fd80c30696178403b406782ca0ebc009405780ce015a006c067001901de033857480eb019c2a340738a3e02aa038c1ff0e020e1a02dc9370e4a2a8a02cc29f081a255a013c53f07f21222009c16702ca004c013401d80021fc4421801d104a213405186a501d2204415985e2803b213c42680010146210c3f880b5053e007402d87df002a0162033c0710122019c0e28e5c80cf02440338363000a01cc03b8001003602c43d486550bae183c05e8799013a0be2038c0b10caa18bc30785d70122019c1b180050a4e0004039807700ea1ecc04782cb06ae136426e84db0132150428080710f41026605886550c5e02440338363000a149c03b807503de122c26d87b280e311bc22f4067812214c404c86550bae01c4033408f823e1c52033c0910f6a023c3ab80fb00cd01c604c80710122021c32a862f0bae01cc03a80bb0b02136419584dd0e721ba4194852501be1d3a05dc091010e1eca038c0910caa18bc04c80bb1cba01c43928001083901c604c86550bae)) (q (ReplayFast.packedGroup 5 0xc005800700ba015402b805f0046029c004400780060014004848f001e001c2928059084e0074008804900da178c005803b006a00a4013400f8002011c000800e800b0014003400f80a6008419180630012002c025829f01ca00cc00380490f720112005c0070102002c00380051c7206d40e8801508fa0402005c00b055a13b40808ac9002600fa005c2ab002e003c128837708fa12241b9816906ea0234285800b021d005e15582ad01421ec40808040802714a403540078006001c02d80250012000400f82b50bc60132003c00100b60024003801f0006123c00d803700262b841118042800f00cc0038001003600dc235804d004a006400f851f084e0ad40528002800f000c00380330002006c01b846b009a006400f842703fe01cc0de84dd05661a2c00b40118002002400180390056018c0ff8e170b9617143128e31056a0042036c2b5056600b2033c3b5000d00a629180288027006400b86050099000e00180128063000c018404f8006013a00ec003003900ce001803280cb000c339406380061ca2030c0030de5017e0018a9c80af000c50b405580062652028c0031409013600188668097000c4be4047800625b2022c00312b500ee001891c8073000c37c403580062442017c003145500b600189b68057000c3ad402780062402012c0031131008e00189308043000c476401f800621f200cc003117d005e001888e8013000c004805b11a900260018005000210744a3801303fe006c5608009003e2972004c003000210740028a29053e03dc00489fa802b006c01c4009800628a400087cd0092251c02a8032800b000c00a801280070014298865f0bda196c2a88003002e002400d8037029611ac42f82711191000e011800307520eac0028025064600840ab801904be00d412e8dfd03e602a40e44019803600dc011800500060eac1d4802102ae009419184370a2a122c00c8027004a000c1d180050a62196c31086550b8e18740038001001224f44728e1703ee00ec032402780420094191802300060ea41d58005057a00ac02480b68043009400183ab0a62197c2f686550b8e005c0008009004201f403c8093013e1d9c38b86eb00a20abc0378dd10d2e1edc0a08794804b0014004802500fa12bc3a8402580060ea41d5800502ae0094017821f004603140024025800a005c004890914061d340128a208047149c0024019802e002429886530002006401189751406011402e40198a62194c0008009003228840228a8e80470014298865f0bda196c2a882708007009c00480050a62194c32a80010006006422a8023156a0124510806d092a2ac2001c009000a) (q (ReplayFast.packedGroup 2 0x24028802f006a00c414f80710cd605ac016862309ba17b4060836680130014007800700660004001800900ca01a2004c005001e0ad400380330006004428f8067091a03d40308c2703fa080c004804f0c0212d4213842b0852189c30c800d0c3a18bc31e8603007a32ea008c05701ea008a003c0050002) (ReplayFast.packedGroup 0 0x1800700661234000800b000a003c00880670a3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20856 : (runProg 6 (evenMask 217) (s20856,get4 s20856 0) p20856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h76 h84 h102 h106 h108 h112 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u127 Z3211 127)
  have u117 := (R u126 (R u118 (R u102 Z2806 102) 118) 126)
  have u120 := (R u126 (R u118 (R u102 Z2812 102) 118) 126)
  have u114 := (R u126 (R u118 (R u102 Z2815 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2818 102) 118) 126)
  have good : Claims4 f s20856 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4795 u76 76) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z883,Z5513,Z883,Z883⟩,⟨(R u7 Z1993 7),Z7046,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3663⟩,⟨⟨Z247,Z4953,Z247,Z247⟩,⟨(R u7 Z1149 7),(R (R (R Z5705 u100 100) u120 120) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u127 Z2441 127),Z7240,(R u127 Z2441 127),(R u127 Z2441 127)⟩,(R Z3986 u76 76)⟩,⟨⟨Z443,(R (R Z5220 u86 86) u124 124),Z443,Z443⟩,⟨(R Z1365 u28 28),Z6752,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2945 57),Z7463,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4260⟩,⟨⟨Z680,(R (R Z5357 u100 100) u114 114),Z680,Z680⟩,⟨(R u1 Z1666 1),(R Z6861 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z3422,(R (R Z7752 u28 28) u52 52),Z3422,Z3422⟩,(R (R Z4491 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4834 u76 76) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z948 84),(R (R Z5574 u114 114) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u112 (R u102 Z2058 102) 112),Z7084,(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,Z3780⟩,⟨⟨(R u71 Z326 71),Z4986,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1198,(R (R Z5824 u114 114) u117 117),Z1198,Z1198⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7273,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R (R Z4038 u76 76) u120 120)⟩,⟨⟨Z497,(R (R (R Z5252 u86 86) u100 100) u114 114),Z497,Z497⟩,⟨(R (R Z1443 u76 76) u124 124),Z6786,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u57 Z3033 57),Z7541,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4303 u120 120)⟩,⟨⟨(R u7 Z725 7),(R Z5403 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,Z6889,Z1706,Z1706⟩,⟨Z3489,(R Z7825 u52 52),Z3489,Z3489⟩,(R Z4627 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4891 u76 76) u114 114) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),(R (R Z5621 u107 107) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2202,(R (R Z7135 u28 28) u52 52),Z2202,Z2202⟩,Z3830⟩,⟨⟨(R u7 Z342 7),(R Z5030 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1254 57),(R (R (R Z5869 u117 117) u120 120) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2651,Z7346,Z2651,Z2651⟩,(R Z4099 u114 114)⟩,⟨⟨Z557,(R (R (R Z5301 u86 86) u114 114) u124 124),Z557,Z557⟩,⟨Z1554,Z6810,Z1554,Z1554⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7616 u52 52),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩,(R Z4362 u124 124)⟩,⟨⟨Z775,Z5438,Z775,Z775⟩,⟨(R Z1817 u107 107),(R Z6936 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3546,(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4932 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R (R Z5672 u100 100) u107 107),Z1077,Z1077⟩,⟨Z2334,(R Z7192 u28 28),Z2334,Z2334⟩,Z3866⟩,⟨⟨(R u1 Z395 1),(R (R Z5199 u86 86) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6733,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2828,Z7427,Z2828,Z2828⟩,(R (R Z4208 u86 86) u100 100)⟩,⟨⟨Z644,(R Z5331 u107 107),Z644,Z644⟩,⟨Z1600,Z6834,Z1600,Z1600⟩,⟨Z3357,Z7712,Z3357,Z3357⟩,(R Z4434 u107 107)⟩,⟨⟨(R u1 Z825 1),(R (R Z5479 u107 107) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u118 (R u102 Z1953 102) 118),(R (R Z6999 u28 28) u52 52),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,Z3611,(R (R Z4768 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4807 u76 76) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z888 u20 20),(R Z5524 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u71 Z2013 71),Z7056,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3716⟩,⟨⟨(R u102 Z288 102),Z4961,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1165 71),(R (R Z5793 u107 107) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),(R Z7249 u28 28),(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩,(R Z3996 u76 76)⟩,⟨⟨(R Z462 u42 42),(R (R Z5229 u86 86) u114 114),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1373,Z6757,Z1373,Z1373⟩,⟨(R u121 Z2955 121),Z7469,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4268 u100 100)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5361 u100 100) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z1674 1),(R Z6867 u52 52),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z3433,(R (R Z7768 u28 28) u52 52),Z3433,Z3433⟩,(R (R Z4502 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z998 84),(R (R Z5582 u117 117) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 Z2097 57),Z7096,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3787⟩,⟨⟨(R u71 Z330 71),(R (R Z4993 u100 100) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u20 20),(R (R Z5832 u117 117) u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7293,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z4056 u86 86)⟩,⟨⟨Z509,(R (R (R Z5279 u86 86) u107 107) u114 114),Z509,Z509⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6791 u52 52),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z3059 121),Z7581,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4308 u124 124)⟩,⟨⟨(R u71 Z740 71),(R Z5408 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6895,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z3500,(R Z7848 u52 52),Z3500,Z3500⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4896 u76 76) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1021 84),Z5627,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2208,Z7152,Z2208,Z2208⟩,Z3837⟩,⟨⟨(R u71 Z362 71),(R (R Z5044 u114 114) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),Z6717,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2662,Z7377,Z2662,Z2662⟩,(R Z4107 u117 117)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z5310 u86 86) u120 120) u124 124),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1559,(R Z6816 u52 52),Z1559,Z1559⟩,⟨Z3325,(R Z7645 u28 28),Z3325,Z3325⟩,Z4390⟩,⟨⟨(R u112 Z788 112),(R (R Z5445 u100 100) u107 107),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1831,Z6952,Z1831,Z1831⟩,Z3566,(R (R Z4714 u117 117) u124 124)⟩⟩,⟨⟨⟨Z159,Z4937,Z159,Z159⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5681 u100 100) u114 114),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7205 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u1 Z402 1),(R (R Z5204 u86 86) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z6738 u28 28),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2837,Z7438,Z2837,Z2837⟩,(R (R Z4231 u86 86) u114 114)⟩,⟨⟨Z651,(R Z5336 u117 117),Z651,Z651⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6840 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z3378,Z7724,Z3378,Z3378⟩,Z4451⟩,⟨⟨(R u65 Z845 65),(R Z5486 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u118 (R u102 Z1962 102) 118),Z7016,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,Z3616,(R (R Z4776 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4811 u76 76) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R (R Z5530 u100 100) u124 124),Z917,Z917⟩,⟨(R u71 Z2021 71),Z7070,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3738⟩,⟨⟨(R u7 Z317 7),Z4966,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5805 u107 107) u114 114) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2515 57),(R Z7256 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4018 u76 76)⟩,⟨⟨(R u106 Z473 106),(R (R Z5233 u86 86) u124 124),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1390,(R Z6762 u52 52),Z1390,Z1390⟩,⟨(R u121 Z2962 121),(R Z7481 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4282⟩,⟨⟨Z705,(R (R Z5386 u107 107) u117 117),Z705,Z705⟩,⟨(R u65 Z1692 65),Z6875,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z3445,Z7800,Z3445,Z3445⟩,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4870 u76 76) u107 107) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1009 84),(R (R Z5592 u100 100) u114 114),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7109,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3805⟩,⟨⟨Z334,(R (R Z4998 u100 100) u117 117),Z334,Z334⟩,⟨Z1235,(R (R Z5854 u114 114) u120 120),Z1235,Z1235⟩,⟨Z2632,(R Z7305 u52 52),Z2632,Z2632⟩,Z4071⟩,⟨⟨Z519,(R (R (R Z5283 u86 86) u107 107) u124 124),Z519,Z519⟩,⟨Z1487,(R Z6796 u28 28),Z1487,Z1487⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7595 u28 28) u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,Z4338⟩,⟨⟨(R u71 Z748 71),(R (R Z5415 u120 120) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1770,Z6910,Z1770,Z1770⟩,Z3517,(R Z4675 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4921 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,(R Z5638 u114 114),Z1044,Z1044⟩,⟨(R Z2213 u44 44),Z7158,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3854⟩,⟨⟨(R u71 Z366 71),(R Z5049 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z6721 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R (R Z2713 u100 100) u114 114) u120 120) u124 124),Z7406,(R (R (R (R Z2713 u100 100) u114 114) u120 120) u124 124),(R (R (R (R Z2713 u100 100) u114 114) u120 120) u124 124)⟩,(R Z4191 u86 86)⟩,⟨⟨Z620,Z5319,Z620,Z620⟩,⟨(R u127 Z1586 127),Z6822,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z3335,(R Z7680 u52 52),Z3335,Z3335⟩,(R Z4400 u114 114)⟩,⟨⟨(R u112 Z800 112),(R (R Z5450 u100 100) u117 117),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6972 u28 28),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3574,(R (R Z4734 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4943 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5693 u100 100) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2412,(R Z7217 u28 28),Z2412,Z2412⟩,(R Z3951 u114 114)⟩,⟨⟨(R u65 Z422 65),(R Z5209 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z6742,Z1341,Z1341⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7445 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R Z4240 u86 86) u117 117)⟩,⟨⟨(R u46 Z656 46),(R Z5343 u107 107),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1638,(R Z6845 u28 28),Z1638,Z1638⟩,⟨Z3385,(R (R Z7739 u28 28) u52 52),Z3385,Z3385⟩,(R Z4462 u124 124)⟩,⟨⟨(R u65 Z853 65),(R (R Z5497 u114 114) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u102 Z1972 102) u110 110),Z7037,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z3627,(R (R (R Z4782 u76 76) u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4826 u76 76) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),Z5561,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2036,Z7077,Z2036,Z2036⟩,Z3763⟩,⟨⟨(R u71 Z321 71),(R Z4977 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1184,(R (R (R Z5811 u107 107) u117 117) u120 120),Z1184,Z1184⟩,⟨(R u57 Z2524 57),Z7267,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u106 Z485 106),(R (R Z5243 u86 86) u117 117),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1421,Z6780,Z1421,Z1421⟩,⟨(R u57 Z3020 57),(R Z7520 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4297 u117 117)⟩,⟨⟨(R u7 Z716 7),Z5392,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z6884,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z3469,(R Z7815 u52 52),Z3469,Z3469⟩,(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4879 u76 76) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1013 84),(R (R Z5596 u100 100) u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z7123,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3826⟩,⟨⟨(R u7 Z338 7),(R Z5024 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2640,Z7325,Z2640,Z2640⟩,(R Z4076 u100 100)⟩,⟨⟨(R Z545 u107 107),(R (R Z5290 u86 86) u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6804 u52 52),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7609,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,(R Z4347 u114 114)⟩,⟨⟨Z761,(R Z5431 u100 100),Z761,Z761⟩,⟨Z1791,Z6920,Z1791,Z1791⟩,Z3530,(R (R Z4686 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4925 u86 86) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1070 u86 86),(R Z5643 u117 117),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u46 Z2299 46),Z7176,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3861⟩,⟨⟨(R u71 Z370 71),(R Z5193 u86 86),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1296,Z6726,Z1296,Z1296⟩,⟨(R (R Z2743 u54 54) u61 61),Z7418,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4199 u86 86)⟩,⟨⟨Z629,(R Z5324 u120 120),Z629,Z629⟩,⟨(R u127 Z1594 127),(R Z6829 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z3351,Z7705,Z3351,Z3351⟩,(R Z4414 u124 124)⟩,⟨⟨(R u1 Z817 1),(R (R Z5475 u107 107) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1899 102),Z6985,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3593,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4948 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5698 u100 100) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7231,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u65 Z430 65),(R (R Z5216 u86 86) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1361,Z6747,Z1361,Z1361⟩,⟨(R (R Z2901 u52 52) u54 54),Z7454,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩,(R (R Z4248 u86 86) u124 124)⟩,⟨⟨(R u46 Z667 46),(R Z5348 u117 117),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6856,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z3401,(R (R Z7746 u28 28) u52 52),Z3401,Z3401⟩,(R Z4482 u100 100)⟩,⟨⟨Z869,(R (R Z5503 u117 117) u120 120),Z869,Z869⟩,⟨(R u7 Z1986 7),Z7041,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3651,(R (R Z4787 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4796 u76 76) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,(R Z5515 u114 114),Z884,Z884⟩,⟨(R u7 Z1995 7),Z7048,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3670⟩,⟨⟨Z268,(R Z4954 u100 100),Z268,Z268⟩,⟨(R u71 Z1158 71),(R (R Z5790 u107 107) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u112 (R u108 Z2485 108) 112),Z7241,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,(R Z3987 u76 76)⟩,⟨⟨Z446,(R (R Z5223 u86 86) u100 100),Z446,Z446⟩,⟨(R Z1366 u28 28),Z6753,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 Z2946 57),Z7465,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4263⟩,⟨⟨Z683,(R Z5358 u100 100),Z683,Z683⟩,⟨(R u1 Z1668 1),Z6863,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z3425,(R Z7760 u28 28),Z3425,Z3425⟩,(R (R Z4492 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4835 u76 76) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z952 84),(R (R Z5575 u114 114) u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u112 (R u102 Z2071 102) 112),Z7088,(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,Z3783⟩,⟨⟨(R u71 Z327 71),(R Z4987 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1202,(R (R Z5825 u114 114) u120 120),Z1202,Z1202⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7275,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z499,(R (R (R Z5255 u86 86) u100 100) u120 120),Z499,Z499⟩,⟨Z1447,Z6787,Z1447,Z1447⟩,⟨(R u57 Z3034 57),Z7547,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4304 u120 120)⟩,⟨⟨(R u71 Z733 71),(R (R Z5404 u114 114) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,Z6890,Z1712,Z1712⟩,⟨Z3491,(R Z7830 u52 52),Z3491,Z3491⟩,(R Z4628 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4892 u76 76) u114 114) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1018 84),(R (R Z5622 u107 107) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2204,Z7140,Z2204,Z2204⟩,Z3832⟩,⟨⟨(R u7 Z343 7),(R Z5034 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1265 121),Z6713,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2652,(R Z7355 u28 28),Z2652,Z2652⟩,(R Z4100 u114 114)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5303 u86 86) u117 117),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1555,Z6811,Z1555,Z1555⟩,⟨Z3317,Z7624,Z3317,Z3317⟩,(R Z4374 u100 100)⟩,⟨⟨(R Z780 u48 48),(R Z5439 u117 117),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1819,Z6939,Z1819,Z1819⟩,Z3550,(R Z4703 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4933 u86 86) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R (R (R Z5674 u100 100) u107 107) u114 114),Z1079,Z1079⟩,⟨(R (R Z2342 u110 110) u125 125),Z7194,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3868⟩,⟨⟨(R u1 Z396 1),(R Z5200 u86 86),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1317,Z6734,Z1317,Z1317⟩,⟨Z2829,(R Z7432 u52 52),Z2829,Z2829⟩,(R (R Z4218 u86 86) u107 107)⟩,⟨⟨Z646,Z5332,Z646,Z646⟩,⟨Z1606,Z6836,Z1606,Z1606⟩,⟨Z3372,Z7713,Z3372,Z3372⟩,Z4437⟩,⟨⟨(R u1 Z827 1),(R Z5482 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z7002,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,Z3613,(R (R Z4769 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4808 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),(R (R Z5526 u100 100) u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2016 71),Z7057,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3718⟩,⟨⟨(R u102 Z291 102),(R Z4962 u117 117),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1167 71),(R (R Z5802 u107 107) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2507,(R Z7250 u28 28),Z2507,Z2507⟩,(R Z3998 u76 76)⟩,⟨⟨(R Z464 u42 42),(R Z5230 u86 86),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1378,Z6758,Z1378,Z1378⟩,⟨(R u121 Z2956 121),Z7471,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4277 u107 107)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5382 u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1675 1),Z6868,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z3437,(R Z7780 u52 52),Z3437,Z3437⟩,(R (R Z4504 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z999 84),(R (R Z5584 u120 120) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2099 57),Z7100,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3789⟩,⟨⟨(R u71 Z331 71),(R Z4994 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1213 84),(R (R Z5833 u117 117) u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2613,Z7295,Z2613,Z2613⟩,Z4060⟩,⟨⟨Z514,(R (R Z5280 u86 86) u107 107),Z514,Z514⟩,⟨(R (R Z1471 u30 30) u61 61),Z6793,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7589 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4316⟩,⟨⟨(R u71 Z742 71),(R Z5410 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6896,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,Z3501,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1022 84),(R Z5628 u117 117),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2209,Z7153,Z2209,Z2209⟩,Z3839⟩,⟨⟨(R u71 Z363 71),(R (R Z5045 u114 114) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),Z6718,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2663,(R Z7381 u52 52),Z2663,Z2663⟩,(R Z4108 u117 117)⟩,⟨⟨Z599,Z5313,Z599,Z599⟩,⟨(R Z1579 u63 63),Z6818,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z3326,(R Z7646 u28 28),Z3326,Z3326⟩,Z4392⟩,⟨⟨(R u112 Z794 112),(R Z5446 u100 100),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6957 u52 52),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3568,(R (R Z4715 u117 117) u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4938,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5683 u100 100) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7207,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3915⟩,⟨⟨Z410,(R (R Z5205 u86 86) u120 120),Z410,Z410⟩,⟨(R Z1338 u122 122),Z6739,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2838,Z7439,Z2838,Z2838⟩,(R (R Z4232 u86 86) u114 114)⟩,⟨⟨Z652,(R Z5337 u120 120),Z652,Z652⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6841 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z3380,(R Z7725 u52 52),Z3380,Z3380⟩,(R Z4453 u117 117)⟩,⟨⟨(R u65 Z847 65),(R Z5494 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1963 102),Z7017,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3617,(R (R (R Z4778 u76 76) u86 86) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4814 u76 76) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,(R Z5551 u107 107),Z928,Z928⟩,⟨(R u71 Z2022 71),Z7071,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3742⟩,⟨⟨(R u71 Z318 71),(R Z4967 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z5807 u107 107) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2516 57),Z7258,(R u57 Z2516 57),(R u57 Z2516 57)⟩,(R Z4020 u76 76)⟩,⟨⟨(R u106 Z476 106),(R (R Z5235 u86 86) u100 100),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1391,(R Z6769 u28 28),Z1391,Z1391⟩,⟨(R u121 Z2963 121),Z7494,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4284⟩,⟨⟨(R u7 Z710 7),(R (R Z5387 u107 107) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R Z6876 u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z3446,(R Z7801 u52 52),Z3446,Z3446⟩,(R (R Z4599 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),(R Z5593 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2126 121),Z7119,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3806⟩,⟨⟨(R u7 Z335 7),(R (R Z4999 u100 100) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R (R Z5855 u114 114) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2633,Z7308,Z2633,Z2633⟩,(R Z4073 u100 100)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5286 u86 86) u114 114),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1490,Z6798,Z1490,Z1490⟩,⟨(R u127 Z3255 127),Z7598,(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4340⟩,⟨⟨(R u71 Z749 71),(R Z5425 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,Z6912,Z1771,Z1771⟩,Z3519,(R (R Z4679 u114 114) u117 117)⟩⟩,⟨⟨⟨Z88,(R Z4922 u86 86),Z88,Z88⟩,⟨Z1046,(R (R Z5639 u114 114) u117 117),Z1046,Z1046⟩,⟨(R Z2214 u44 44),Z7164,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3858⟩,⟨⟨(R u71 Z367 71),(R (R Z5051 u117 117) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),Z6723,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2735,(R Z7413 u28 28),Z2735,Z2735⟩,(R Z4192 u86 86)⟩,⟨⟨Z625,(R Z5321 u114 114),Z625,Z625⟩,⟨(R u127 Z1588 127),Z6824,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z3337,(R Z7690 u28 28),Z3337,Z3337⟩,Z4403⟩,⟨⟨(R u112 Z804 112),(R (R Z5451 u100 100) u120 120),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1871,Z6975,Z1871,Z1871⟩,Z3579,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4944,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2425 u48 48) u63 63),Z7219,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,(R Z3959 u117 117)⟩,⟨⟨(R u65 Z424 65),(R (R Z5210 u86 86) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1352,Z6743,Z1352,Z1352⟩,⟨Z2888,(R Z7446 u28 28),Z2888,Z2888⟩,(R (R Z4245 u86 86) u124 124)⟩,⟨⟨Z657,Z5344,Z657,Z657⟩,⟨Z1640,(R (R Z6846 u28 28) u52 52),Z1640,Z1640⟩,⟨Z3386,(R Z7741 u28 28),Z3386,Z3386⟩,(R Z4464 u124 124)⟩,⟨⟨(R u65 Z856 65),(R Z5499 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,Z7038,Z1977,Z1977⟩,Z3642,(R Z4784 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4830 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R Z5563 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2049,(R Z7080 u52 52),Z2049,Z2049⟩,Z3775⟩,⟨⟨(R u71 Z322 71),(R Z4979 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1191,(R (R (R Z5812 u107 107) u117 117) u124 124),Z1191,Z1191⟩,⟨(R u121 Z2547 121),Z7269,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4033 u76 76) u117 117)⟩,⟨⟨(R u106 Z486 106),(R (R Z5244 u86 86) u120 120),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u84 Z1422 84),Z6782,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z3021 57),(R (R Z7529 u28 28) u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4298 u117 117)⟩,⟨⟨(R u7 Z719 7),(R Z5393 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z6885,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z3470,Z7818,Z3470,Z3470⟩,(R (R Z4610 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4880 u76 76) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1014 84),(R Z5617 u107 107),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7126 u52 52),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3827⟩,⟨⟨(R u7 Z339 7),(R (R Z5025 u107 107) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R (R Z5863 u117 117) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2644,Z7332,Z2644,Z2644⟩,(R Z4086 u107 107)⟩,⟨⟨Z547,(R (R Z5298 u86 86) u114 114),Z547,Z547⟩,⟨(R (R Z1498 u94 94) u125 125),Z6806,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7612,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,Z4350⟩,⟨⟨Z764,(R Z5434 u107 107),Z764,Z764⟩,⟨(R (R Z1813 u100 100) u107 107),Z6921,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z3531,(R (R Z4687 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4928 u86 86) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z5645 u124 124),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u46 Z2304 46),Z7181,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3862⟩,⟨⟨Z386,(R Z5194 u86 86),Z386,Z386⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6728,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7420,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4200 u86 86)⟩,⟨⟨Z631,(R Z5325 u124 124),Z631,Z631⟩,⟨(R u127 Z1595 127),Z6831,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z3352,Z7707,Z3352,Z3352⟩,(R Z4416 u124 124)⟩,⟨⟨(R u1 Z819 1),(R Z5476 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u102 Z1902 102),(R Z6990 u52 52),(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3594,(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4949 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5700 u100 100) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u112 Z2431 112),Z7232,(R u112 Z2431 112),(R u112 Z2431 112)⟩,(R (R Z3982 u76 76) u86 86)⟩,⟨⟨(R u65 Z431 65),(R Z5217 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1362 u28 28),Z6749,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7459 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4253⟩,⟨⟨(R u46 Z670 46),(R Z5349 u120 120),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6857,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z3412,(R Z7748 u28 28),Z3412,Z3412⟩,(R Z4484 u100 100)⟩,⟨⟨Z871,(R (R Z5504 u117 117) u124 124),Z871,Z871⟩,⟨(R u7 Z1987 7),Z7042,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3656,(R (R Z4790 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4797 u76 76) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R Z5519 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1996 7),(R Z7051 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3689⟩,⟨⟨(R Z269 u38 38),(R Z4957 u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1161 71),(R Z5791 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u112 (R u108 Z2487 108) 112),Z7243,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,(R Z3990 u76 76)⟩,⟨⟨Z452,(R (R Z5226 u86 86) u107 107),Z452,Z452⟩,⟨Z1368,(R Z6754 u28 28),Z1368,Z1368⟩,⟨(R u57 Z2947 57),(R Z7466 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4264⟩,⟨⟨Z689,(R (R Z5359 u100 100) u117 117),Z689,Z689⟩,⟨(R u1 Z1669 1),Z6864,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z3427,(R (R Z7761 u28 28) u52 52),Z3427,Z3427⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4836 u76 76) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R Z5577 u117 117),Z958,Z958⟩,⟨Z2083,Z7090,Z2083,Z2083⟩,Z3784⟩,⟨⟨(R u71 Z328 71),(R Z4988 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1203 u20 20),(R (R Z5826 u114 114) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7276 u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R (R Z4044 u76 76) u124 124)⟩,⟨⟨Z500,(R (R (R Z5256 u86 86) u100 100) u124 124),Z500,Z500⟩,⟨Z1461,Z6788,Z1461,Z1461⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7550 u52 52),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4306 u124 124)⟩,⟨⟨(R u71 Z736 71),(R (R Z5405 u114 114) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1715,Z6892,Z1715,Z1715⟩,⟨Z3495,(R Z7832 u52 52),Z3495,Z3495⟩,Z4631⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4894 u76 76) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1019 84),(R (R Z5623 u107 107) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2206,Z7145,Z2206,Z2206⟩,Z3833⟩,⟨⟨(R u7 Z344 7),(R Z5042 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1268 121),Z6714,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2656,(R (R Z7360 u28 28) u52 52),Z2656,Z2656⟩,Z4104⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5305 u86 86) u124 124),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1556,Z6813,Z1556,Z1556⟩,⟨Z3319,Z7636,Z3319,Z3319⟩,(R Z4376 u100 100)⟩,⟨⟨(R Z783 u48 48),(R Z5440 u120 120),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1822,Z6941,Z1822,Z1822⟩,Z3563,(R Z4704 u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z4934 u86 86) u120 120),Z141,Z141⟩,⟨Z1082,(R (R (R Z5677 u100 100) u107 107) u120 120),Z1082,Z1082⟩,⟨(R (R Z2344 u110 110) u125 125),Z7195,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3875⟩,⟨⟨(R u1 Z398 1),(R (R Z5202 u86 86) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,Z6735,Z1328,Z1328⟩,⟨Z2831,Z7436,Z2831,Z2831⟩,(R (R Z4220 u86 86) u107 107)⟩,⟨⟨Z647,(R Z5334 u114 114),Z647,Z647⟩,⟨Z1614,(R Z6837 u52 52),Z1614,Z1614⟩,⟨Z3373,Z7715,Z3373,Z3373⟩,(R Z4447 u114 114)⟩,⟨⟨(R u65 Z840 65),(R Z5484 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1957 102),Z7009,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3614,(R (R Z4770 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4809 u76 76) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),(R (R Z5528 u100 100) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2018 71),Z7068,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3722⟩,⟨⟨(R Z294 u86 86),(R Z4963 u120 120),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u71 Z1169 71),(R (R (R Z5803 u107 107) u114 114) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2509 57),(R Z7252 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R Z465 u42 42),(R (R Z5231 u86 86) u117 117),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1388,Z6759,Z1388,Z1388⟩,⟨(R u121 Z2957 121),(R Z7472 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4278 u107 107)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5384 u107 107) u114 114),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1680,Z6871,Z1680,Z1680⟩,⟨Z3439,(R Z7789 u52 52),Z3439,Z3439⟩,(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4846 u76 76) u100 100) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),(R (R Z5589 u100 100) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7102,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3801⟩,⟨⟨(R u71 Z332 71),(R (R Z4996 u100 100) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1225 84),(R (R Z5835 u120 120) u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2626,Z7296,Z2626,Z2626⟩,Z4064⟩,⟨⟨Z515,(R (R (R Z5281 u86 86) u107 107) u117 117),Z515,Z515⟩,⟨(R (R Z1472 u30 30) u61 61),Z6794,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7590 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4322 u100 100)⟩,⟨⟨(R u71 Z745 71),(R (R Z5412 u117 117) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1767,Z6901,Z1767,Z1767⟩,Z3503,(R Z4642 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4899 u76 76) u117 117) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R Z5629 u120 120),Z1023,Z1023⟩,⟨(R Z2210 u44 44),Z7155,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3840⟩,⟨⟨(R u71 Z364 71),(R Z5047 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),Z6719,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2664,Z7399,Z2664,Z2664⟩,(R Z4114 u124 124)⟩,⟨⟨Z606,Z5314,Z606,Z606⟩,⟨Z1580,(R Z6819 u28 28),Z1580,Z1580⟩,⟨Z3327,(R (R Z7650 u28 28) u52 52),Z3327,Z3327⟩,(R Z4397 u114 114)⟩,⟨⟨Z798,(R (R Z5448 u100 100) u114 114),Z798,Z798⟩,⟨(R (R Z1842 u44 44) u52 52),Z6964,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3570,(R (R Z4716 u117 117) u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4939,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5684 u100 100) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),Z7208,(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48)⟩,(R Z3927 u100 100)⟩,⟨⟨(R u65 Z415 65),(R (R Z5206 u86 86) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6740,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u127 Z2868 127),Z7441,(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4235 u86 86)⟩,⟨⟨Z653,(R Z5338 u124 124),Z653,Z653⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6842 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z3382,(R Z7733 u28 28),Z3382,Z3382⟩,(R Z4455 u117 117)⟩,⟨⟨(R u65 Z849 65),(R (R Z5495 u114 114) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u118 (R u102 Z1966 102) 118),(R Z7020 u52 52),(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,Z3619,(R (R Z4779 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4820 u76 76) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R (R Z5556 u107 107) u120 120),Z932,Z932⟩,⟨(R u71 Z2023 71),(R Z7072 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3756⟩,⟨⟨(R u71 Z319 71),(R Z4973 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R Z5808 u107 107) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2518 57),(R Z7263 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4026 u76 76) u114 114)⟩,⟨⟨Z483,(R (R Z5238 u86 86) u107 107),Z483,Z483⟩,⟨Z1392,Z6772,Z1392,Z1392⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7505,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4291 u114 114)⟩,⟨⟨(R u7 Z713 7),(R (R Z5388 u107 107) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R Z6881 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z3447,Z7809,Z3447,Z3447⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4877 u76 76) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1011 84),(R (R Z5594 u100 100) u117 117),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u121 Z2128 121),Z7121,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3809⟩,⟨⟨(R u7 Z336 7),(R (R Z5000 u100 100) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5857 u114 114) u117 117) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2634 u52 52),Z7309,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4074 u100 100)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5288 u86 86) u117 117),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6799,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u127 Z3256 127),Z7605,(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4345 u114 114)⟩,⟨⟨(R u71 Z751 71),(R Z5427 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,Z6917,Z1773,Z1773⟩,Z3521,(R (R Z4683 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4923 u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R (R Z5640 u114 114) u120 120),Z1049,Z1049⟩,⟨Z2295,(R Z7165 u52 52),Z2295,Z2295⟩,Z3859⟩,⟨⟨(R u71 Z368 71),(R (R Z5052 u117 117) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1282,Z6724,Z1282,Z1282⟩,⟨(R (R Z2740 u54 54) u61 61),Z7415,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4193 u86 86)⟩,⟨⟨Z626,Z5322,Z626,Z626⟩,⟨(R u127 Z1589 127),Z6826,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z3339,(R (R Z7695 u28 28) u52 52),Z3339,Z3339⟩,(R Z4407 u117 117)⟩,⟨⟨(R Z805 u76 76),(R (R Z5452 u100 100) u124 124),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1883,(R Z6980 u52 52),Z1883,Z1883⟩,Z3589,(R (R Z4739 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4946 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5695 u100 100) u114 114) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2426 u48 48) u63 63),Z7220,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,(R Z3967 u124 124)⟩,⟨⟨(R u65 Z427 65),(R (R Z5213 u86 86) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,Z6745,Z1355,Z1355⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7448 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4246 u86 86) u124 124)⟩,⟨⟨Z663,(R Z5346 u114 114),Z663,Z663⟩,⟨Z1649,Z6849,Z1649,Z1649⟩,⟨Z3388,(R Z7743 u28 28),Z3388,Z3388⟩,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨Z859,(R Z5500 u120 120),Z859,Z859⟩,⟨(R u7 Z1981 7),Z7039,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3645,(R Z4785 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4832 u76 76) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R Z5564 u124 124),Z943,Z943⟩,⟨(R (R Z2052 u38 38) u48 48),Z7082,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3776⟩,⟨⟨(R u71 Z324 71),(R Z4982 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1196,(R (R (R Z5814 u107 107) u120 120) u124 124),Z1196,Z1196⟩,⟨(R u121 Z2548 121),(R Z7270 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨(R Z487 u76 76),(R (R Z5245 u86 86) u124 124),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1425 84),(R Z6783 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z3022 57),Z7532,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4299 u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z5394 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z6886,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z3471,Z7820,Z3471,Z3471⟩,(R (R Z4612 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4889 u76 76) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1015 84),(R (R Z5619 u107 107) u114 114),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7130 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3828⟩,⟨⟨(R u7 Z340 7),(R (R Z5026 u107 107) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1250 57),(R (R Z5864 u117 117) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2646,(R Z7333 u28 28),Z2646,Z2646⟩,(R Z4088 u107 107)⟩,⟨⟨Z548,(R (R (R Z5299 u86 86) u114 114) u117 117),Z548,Z548⟩,⟨(R Z1499 u125 125),Z6807,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7613,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,(R Z4354 u117 117)⟩,⟨⟨Z769,Z5435,Z769,Z769⟩,⟨(R (R Z1815 u100 100) u107 107),Z6925,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z3534,(R (R Z4688 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4929 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1073 u86 86) u117 117),(R (R Z5648 u117 117) u124 124),(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨Z2310,(R Z7186 u52 52),Z2310,Z2310⟩,Z3863⟩,⟨⟨(R u1 Z389 1),(R Z5195 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6729 u52 52),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2825,(R Z7421 u52 52),Z2825,Z2825⟩,(R Z4203 u86 86)⟩,⟨⟨Z632,Z5327,Z632,Z632⟩,⟨(R u127 Z1597 127),Z6832,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z3353,Z7709,Z3353,Z3353⟩,(R Z4422 u100 100)⟩,⟨⟨(R u1 Z821 1),(R (R Z5477 u107 107) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1923 u117 117),(R Z6994 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3596,(R (R Z4748 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4950 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5702 u100 100) u117 117) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7235,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,(R (R Z3984 u76 76) u86 86)⟩,⟨⟨Z436,(R (R Z5218 u86 86) u117 117),Z436,Z436⟩,⟨(R Z1363 u28 28),Z6750,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2939 57),Z7461,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4255⟩,⟨⟨(R Z673 u30 30),(R Z5350 u124 124),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6858,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z3413,(R Z7749 u28 28),Z3413,Z3413⟩,(R (R Z4489 u100 100) u114 114)⟩,⟨⟨Z873,(R (R Z5506 u120 120) u124 124),Z873,Z873⟩,⟨(R u7 Z1990 7),(R Z7043 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3658,(R (R Z4793 u76 76) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4801 u76 76) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R (R Z5523 u100 100) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2010 71),Z7054,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3696⟩,⟨⟨(R Z270 u38 38),(R Z4960 u114 114),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1163 71),(R (R Z5792 u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u112 (R u108 Z2498 108) 112),(R Z7246 u52 52),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,(R Z3992 u76 76)⟩,⟨⟨Z454,(R Z5227 u86 86),Z454,Z454⟩,⟨Z1372,Z6756,Z1372,Z1372⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7468,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4266 u100 100)⟩,⟨⟨(R Z700 u110 110),(R (R Z5360 u100 100) u120 120),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1672 1),Z6866,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z3428,(R (R Z7766 u28 28) u52 52),Z3428,Z3428⟩,(R (R Z4498 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4841 u76 76) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R Z5579 u124 124),Z969,Z969⟩,⟨(R u57 Z2095 57),Z7095,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3786⟩,⟨⟨(R u71 Z329 71),(R Z4989 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u20 20),(R Z5830 u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7285 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4055 u86 86)⟩,⟨⟨Z503,(R (R Z5277 u86 86) u107 107),Z503,Z503⟩,⟨(R (R Z1469 u30 30) u61 61),Z6790,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7558,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,(R Z4307 u124 124)⟩,⟨⟨(R u71 Z739 71),(R (R Z5406 u114 114) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1728,Z6894,Z1728,Z1728⟩,⟨Z3498,Z7834,Z3498,Z3498⟩,Z4632⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4895 u76 76) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1020 84),(R Z5626 u114 114),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2207,Z7149,Z2207,Z2207⟩,Z3835⟩,⟨⟨(R u71 Z361 71),(R (R Z5043 u114 114) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),Z6716,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2657,Z7370,Z2657,Z2657⟩,(R Z4105 u117 117)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R Z5308 u86 86) u117 117) u124 124),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1558,Z6815,Z1558,Z1558⟩,⟨Z3321,(R Z7641 u52 52),Z3321,Z3321⟩,(R Z4386 u107 107)⟩,⟨⟨Z787,(R Z5441 u124 124),Z787,Z787⟩,⟨Z1825,Z6943,Z1825,Z1825⟩,Z3564,(R (R Z4712 u117 117) u120 120)⟩⟩,⟨⟨⟨Z156,(R (R Z4935 u86 86) u124 124),Z156,Z156⟩,⟨Z1088,(R (R (R Z5678 u100 100) u107 107) u124 124),Z1088,Z1088⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7200 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3881⟩,⟨⟨(R u1 Z401 1),(R Z5203 u86 86),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6737,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2832,Z7437,Z2832,Z2832⟩,(R Z4224 u86 86)⟩,⟨⟨Z649,Z5335,Z649,Z649⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6839 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z3375,(R Z7716 u52 52),Z3375,Z3375⟩,(R Z4448 u114 114)⟩,⟨⟨(R u65 Z843 65),(R Z5485 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z7014 u52 52),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,Z3615,(R (R (R Z4772 u76 76) u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4810 u76 76) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z915 u86 86) u114 114),(R (R Z5529 u100 100) u120 120),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R u71 Z2019 71),Z7069,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3735⟩,⟨⟨(R u7 Z314 7),(R Z4964 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5804 u107 107) u114 114) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2512 57),(R (R Z7255 u28 28) u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z472,(R (R Z5232 u86 86) u120 120),Z472,Z472⟩,⟨Z1389,Z6761,Z1389,Z1389⟩,⟨(R u121 Z2961 121),Z7474,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4281⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5385 u107 107),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1689 65),(R Z6872 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z3443,Z7798,Z3443,Z3443⟩,(R (R Z4508 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),(R Z5590 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7107,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3803⟩,⟨⟨(R u71 Z333 71),(R Z4997 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1232 u86 86) u120 120),(R (R Z5853 u114 114) u117 117),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2629,Z7300,Z2629,Z2629⟩,Z4068⟩,⟨⟨Z518,(R (R (R Z5282 u86 86) u107 107) u120 120),Z518,Z518⟩,⟨Z1485,Z6795,Z1485,Z1485⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7592 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4334 u107 107)⟩,⟨⟨(R u71 Z746 71),(R (R Z5413 u117 117) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1768,Z6909,Z1768,Z1768⟩,Z3505,(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4901 u76 76) u120 120) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,(R Z5630 u124 124),Z1032,Z1032⟩,⟨(R Z2212 u44 44),(R Z7156 u52 52),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3841⟩,⟨⟨(R u71 Z365 71),(R Z5048 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),Z6720,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2665,Z7402,Z2665,Z2665⟩,(R Z4116 u124 124)⟩,⟨⟨Z609,(R Z5318 u107 107),Z609,Z609⟩,⟨(R u127 Z1583 127),Z6821,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z3333,(R Z7671 u52 52),Z3333,Z3333⟩,(R Z4399 u114 114)⟩,⟨⟨(R u112 Z799 112),(R Z5449 u100 100),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6971,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z3572,(R (R Z4724 u120 120) u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4940 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5685 u100 100) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2401,Z7210,Z2401,Z2401⟩,(R Z3939 u107 107)⟩,⟨⟨(R u65 Z418 65),(R Z5208 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6741,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u127 Z2869 127),Z7443,(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4236 u86 86)⟩,⟨⟨Z654,(R Z5340 u100 100),Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6843 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z3384,(R Z7734 u28 28),Z3384,Z3384⟩,(R Z4457 u120 120)⟩,⟨⟨(R u65 Z851 65),(R (R Z5496 u114 114) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u118 (R u102 Z1969 102) 118),(R Z7029 u52 52),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,Z3620,(R (R (R Z4780 u76 76) u86 86) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4824 u76 76) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R (R Z5557 u107 107) u124 124),Z935,Z935⟩,⟨Z2030,Z7075,Z2030,Z2030⟩,Z3757⟩,⟨⟨(R u71 Z320 71),(R Z4976 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R (R Z5809 u107 107) u124 124),Z1182,Z1182⟩,⟨(R u57 Z2521 57),Z7265,(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R (R Z4028 u76 76) u114 114)⟩,⟨⟨(R u106 Z484 106),(R Z5239 u86 86),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1393,Z6779,Z1393,Z1393⟩,⟨Z3018,(R Z7510 u52 52),Z3018,Z3018⟩,(R Z4292 u114 114)⟩,⟨⟨(R u7 Z714 7),(R Z5391 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z6883 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z3452,(R Z7810 u52 52),Z3452,Z3452⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4878 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1012 84),(R (R Z5595 u100 100) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7122,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3823⟩,⟨⟨(R u7 Z337 7),(R (R Z5023 u107 107) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1244 57),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2637 u52 52),Z7320,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4075 u100 100)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5289 u86 86) u120 120),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6801,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u127 Z3257 127),Z7607,(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4346 u114 114)⟩,⟨⟨Z758,(R Z5429 u124 124),Z758,Z758⟩,⟨Z1788,Z6918,Z1788,Z1788⟩,Z3528,(R (R Z4684 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4924 u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,(R (R Z5641 u114 114) u124 124),Z1060,Z1060⟩,⟨(R u46 Z2297 46),Z7166,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3860⟩,⟨⟨(R u71 Z369 71),(R (R Z5054 u120 120) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1288,Z6725,Z1288,Z1288⟩,⟨(R (R Z2741 u54 54) u61 61),Z7416,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4196 u86 86)⟩,⟨⟨Z628,(R Z5323 u117 117),Z628,Z628⟩,⟨(R u127 Z1592 127),(R Z6827 u52 52),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z3341,Z7698,Z3341,Z3341⟩,(R Z4411 u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z5473 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1893 u38 38),Z6984,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3591,(R (R Z4745 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4947,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u112 Z2429 112),Z7222,(R u112 Z2429 112),(R u112 Z2429 112)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u65 Z428 65),(R Z5214 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z6746 u52 52),Z1358,Z1358⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7451 u28 28) u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4247 u86 86) u124 124)⟩,⟨⟨(R u46 Z665 46),Z5347,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6854 u52 52),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z3390,(R Z7745 u28 28),Z3390,Z3390⟩,(R (R Z4480 u100 100) u107 107)⟩,⟨⟨Z864,(R Z5501 u124 124),Z864,Z864⟩,⟨(R u7 Z1984 7),Z7040,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3649,(R Z4786 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4833 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z945 84),(R Z5572 u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z2054 u38 38) u48 48),Z7083,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,Z3778⟩,⟨⟨(R u71 Z325 71),(R Z4985 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,(R Z5823 u114 114),Z1197,Z1197⟩,⟨(R (R Z2556 u114 114) u117 117),Z7272,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨Z496,(R (R Z5250 u86 86) u100 100),Z496,Z496⟩,⟨(R u84 Z1431 84),Z6785,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z3032 57),Z7539,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4300 u117 117)⟩,⟨⟨(R u7 Z723 7),(R Z5395 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z6888,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z3472,Z7824,Z3472,Z3472⟩,(R (R Z4614 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4890 u76 76) u114 114) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1016 84),(R Z5620 u107 107),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2200,(R Z7132 u28 28),Z2200,Z2200⟩,Z3829⟩,⟨⟨(R u7 Z341 7),(R (R Z5027 u107 107) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1251 57),(R (R Z5866 u120 120) u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2647,Z7334,Z2647,Z2647⟩,Z4092⟩,⟨⟨Z551,(R (R (R Z5300 u86 86) u114 114) u120 120),Z551,Z551⟩,⟨Z1553,(R Z6808 u28 28),Z1553,Z1553⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7615,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,(R Z4356 u117 117)⟩,⟨⟨Z770,(R Z5437 u114 114),Z770,Z770⟩,⟨(R (R Z1816 u100 100) u107 107),Z6934,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z3545,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4931 u86 86) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1074 u86 86) u117 117),(R (R Z5650 u120 120) u124 124),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R Z2321 u61 61),Z7190,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3864⟩,⟨⟨(R u1 Z392 1),(R (R Z5196 u86 86) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6731,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2826,Z7423,Z2826,Z2826⟩,(R (R Z4206 u86 86) u100 100)⟩,⟨⟨Z635,(R Z5328 u100 100),Z635,Z635⟩,⟨(R u127 Z1598 127),Z6833,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z3355,(R Z7710 u52 52),Z3355,Z3355⟩,(R Z4424 u100 100)⟩,⟨⟨(R u1 Z823 1),(R (R Z5478 u107 107) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1951 102),(R Z6996 u28 28),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3610,(R (R Z4749 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4952,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z7238 u28 28),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,(R Z3985 u76 76)⟩,⟨⟨Z440,(R (R Z5219 u86 86) u120 120),Z440,Z440⟩,⟨(R Z1364 u28 28),Z6751,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2941 57),Z7462,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4256⟩,⟨⟨Z679,(R Z5355 u100 100),Z679,Z679⟩,⟨(R u1 Z1663 1),Z6860,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z3415,(R Z7751 u28 28),Z3415,Z3415⟩,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨Z882,(R Z5509 u100 100),Z882,Z882⟩,⟨(R u7 Z1992 7),Z7044,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3661,(R Z4794 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20856 ok20856)
