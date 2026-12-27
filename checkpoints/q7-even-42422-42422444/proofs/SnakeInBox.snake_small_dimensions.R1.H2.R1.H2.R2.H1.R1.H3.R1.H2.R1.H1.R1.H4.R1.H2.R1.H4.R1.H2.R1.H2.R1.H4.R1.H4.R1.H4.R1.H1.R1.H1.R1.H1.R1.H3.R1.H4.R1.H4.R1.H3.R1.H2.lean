import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s23991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657073287254) (lf 57349) (lf 57349)) (node (lf 55528894275589) (lf 1144034160576233562) (lf 55528894275589) (lf 55528894275589)) (lf 53331750395921) (lf 17114710238)) (node (node (lf 614411) (lf 981901273039798300) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 1103489671583268896) (lf 3154468903) (lf 3154468903)) (lf 123709622509781) (lf 3244337)) (node (node (lf 10403094675) (lf 123152013983784) (lf 10403094675) (lf 10403094675)) (node (lf 1597507) (lf 1103500669518282826) (lf 1597507) (lf 1597507)) (lf 9371954918371161194654) (lf 3391845)) (node (node (lf 14698143899) (lf 117655797940276) (lf 14698143899) (lf 14698143899)) (node (lf 58829174317131) (lf 7674593220167616217120) (lf 58829174317131) (lf 58829174317131)) (lf 69826572574799) (lf 128652189450268))) (node (node (node (lf 1597573) (lf 117653515862044) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 1103475376321282056) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5704933395) (lf 3227913)) (node (node (lf 253969) (lf 1053962166686400540) (lf 253969) (lf 253969)) (node (lf 62125695639569) (lf 1103512761596231716) (lf 62125695639569) (lf 62125695639569)) (lf 121510733373595) (lf 3227973)) (node (node (lf 14295408787) (lf 7822239236948668891180) (lf 14295408787) (lf 14295408787)) (node (lf 55531042086981) (lf 6051207670890045292552) (lf 55531042086981) (lf 55531042086981)) (lf 123710025179297) (lf 3482023)) (node (node (lf 4228128799) (lf 139646433263668) (lf 4228128799) (lf 4228128799)) (node (lf 1679437) (lf 8191237165519779430438) (lf 1679437) (lf 1679437)) (lf 974947) (lf 112155286732807))) (node (node (node (lf 4630618117) (lf 1053936877918584860) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 1103490769752735756) (lf 129204227498147) (lf 129204227498147)) (lf 9003002018649834406084) (lf 3195157)) (node (node (lf 1695879) (lf 139646433361948) (lf 1695879) (lf 1695879)) (node (lf 3557072917) (lf 1103489672657010736) (lf 3557072917) (lf 3557072917)) (lf 1008927827197329612) (lf 3244369)) (node (node (lf 118209782210711) (lf 1144008871808630828) (lf 118209782210711) (lf 118209782210711)) (node (lf 1468220762288046086) (lf 7674593206973476683784) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 1603336999258325028) (lf 3359103)) (node (node (lf 1297054836638056464) (lf 9371909859828724056118) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 121510062301325) (lf 1108019663920054450) (lf 8053489675))) (node (node (node (lf 319495) (lf 954863182198259740) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 1103478675795738646) (lf 95119232770189) (lf 95119232770189)) (lf 119311441649815) (lf 3277089)) (node (node (lf 9731940489) (lf 6711312424) (lf 9731940489) (lf 9731940489)) (node (lf 1392794) (lf 134703730999358) (lf 1392794) (lf 1392794)) (lf 123710025195727) (lf 3342681)) (node (node (lf 14563844233) (lf 1053954470104891444) (lf 14563844233) (lf 14563844233)) (node (lf 1777863) (lf 972878683977744396) (lf 1777863) (lf 1777863)) (lf 1630363545428901930) (lf 3489890315)) (node (node (lf 11476967587) (lf 1008922872817385556) (lf 11476967587) (lf 11476967587)) (lf 7449731147) (lf 25233924214) (lf 963886877550231636)))) (node (node (node (node (lf 548869) (lf 9060679780) (lf 548869) (lf 548869)) (node (lf 94569074278532) (lf 1144037459111116896) (lf 94569074278532) (lf 94569074278532)) (lf 12396716473473078771728) (lf 3227907)) (node (node (lf 1663115) (lf 116555749425180) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 1103503965234642976) (lf 7449468967) (lf 7449468967)) (lf 1777879) (lf 3473717)) (node (node (lf 12013723795) (lf 139646433427496) (lf 12013723795) (lf 12013723795)) (node (lf 6644359235) (lf 1103512764549021776) (lf 6644359235) (lf 6644359235)) (lf 1843297) (lf 3359083)) (node (node (lf 18143888236557) (lf 1053962166686400564) (lf 18143888236557) (lf 18143888236557)) (node (lf 120410416455883) (lf 828759099465662500) (lf 120410416455883) (lf 120410416455883)) (lf 17114718443) (lf 9329115164))) (node (node (node (lf 1335435) (lf 128649974317084) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 1103489669972656136) (lf 26940786663433) (lf 26940786663433)) (lf 14430150867) (lf 3178765)) (node (node (lf 647199) (lf 123152013983772) (lf 647199) (lf 647199)) (node (lf 11879686289) (lf 1103489671985922086) (lf 11879686289) (lf 11879686289)) (lf 120410684874907) (lf 3211591)) (node (node (lf 30238650327059) (lf 7896161321232462676012) (lf 30238650327059) (lf 30238650327059)) (node (lf 11953868503918561476612) (lf 7674521149379438624776) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1013430876934635680) (lf 3506547)) (node (node (lf 6375596059) (lf 8053981236) (lf 6375596059) (lf 6375596059)) (node (lf 44535388872717) (lf 8781541988576371720240) (lf 44535388872717) (lf 44535388872717)) (lf 811059) (lf 123154362794036))) (node (node (node (lf 9463472261) (lf 100059182432284) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 1103464382010146836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 9003002018649834291348) (lf 3211543)) (node (node (lf 7600842271574581133446) (lf 918828887084204072) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 1103500667773452336) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 53332690034719) (lf 3375445)) (node (node (lf 12416376981) (lf 963870381587218484) (lf 12416376981) (lf 12416376981)) (node (lf 1630403) (lf 7969786148149640167432) (lf 1630403) (lf 1630403)) (lf 1958087) (lf 3473791)) (node (node (lf 15100813471) (lf 7896161338824648720460) (lf 15100813471) (lf 15100813471)) (lf 8117504253868195217548) (lf 8121147479) (lf 139646432870411))) (node (node (node (lf 1368199) (lf 1053942375476805660) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 1103496267982045206) (lf 130304007577741) (lf 130304007577741)) (lf 9076798002144061571222) (lf 3309861)) (node (node (lf 10805715081) (lf 139646432870440) (lf 10805715081) (lf 10805715081)) (node (lf 368669) (lf 1103490773510832196) (lf 368669) (lf 368669)) (lf 123710025162911) (lf 3473755)) (node (node (lf 14564139169) (lf 963886874261880884) (lf 14564139169) (lf 14564139169)) (node (lf 1712325) (lf 828747003898052630) (lf 1712325) (lf 1712325)) (lf 1071986469458690250) (lf 112155286536203)) (node (node (lf 12013854883) (lf 981902373222563926) (lf 12013854883) (lf 12013854883)) (lf 14027448523) (lf 2007261) (lf 1008922871206674443)))) (node (node (node (node (lf 548875) (lf 128651921129578) (lf 548875) (lf 548875)) (node (lf 11544076420) (lf 139646433427568) (lf 11544076420) (lf 11544076420)) (lf 15101206733) (lf 3326211)) (node (node (lf 81000834017446539126980612) (lf 1008923970718318620) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 134702523777060) (lf 16040468655) (lf 16040468655)) (lf 1843417) (lf 3522871)) (node (node (lf 1220629) (lf 963864884029063212) (lf 1220629) (lf 1220629)) (node (lf 15235326147) (lf 6124949611188743929864) (lf 15235326147) (lf 15235326147)) (lf 53332287299617) (lf 3506539)) (node (node (lf 1946378253) (lf 123152013983796) (lf 1946378253) (lf 1946378253)) (node (lf 120410416439491) (lf 101166210334758) (lf 120410416439491) (lf 120410416439491)) (lf 140203773485231) (lf 139647305891868))) (node (node (node (lf 7158066364012550996100) (lf 94561490010140) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333091880732508168) (lf 1103500665089097736) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 14698602707) (lf 3326221)) (node (node (lf 1187975) (lf 128649974808604) (lf 1187975) (lf 1187975)) (node (lf 3691405347) (lf 1103500667102363686) (lf 3691405347) (lf 3691405347)) (lf 990912328639266970) (lf 3342663)) (node (node (lf 10256777031044682629126) (lf 9371900847131911159852) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 117111747289283) (lf 6493974564656153624584) (lf 117111747289283) (lf 117111747289283)) (lf 6778806307) (lf 3424633)) (node (node (lf 10805829787) (lf 7896161326730020814902) (lf 10805829787) (lf 10805829787)) (node (lf 114912724082885) (lf 936859785516154954) (lf 114912724082885) (lf 114912724082885)) (lf 2007251) (lf 128651921014836))) (node (node (node (lf 11074117765) (lf 119852807651356) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 134702523645972) (lf 24741897609229) (lf 24741897609229)) (lf 65426915254343) (lf 3326231)) (node (node (lf 3288473613) (lf 94565516541992) (lf 3288473613) (lf 3288473613)) (node (lf 1107986675685277846) (lf 134703463465030) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 69825498701855) (lf 3490133)) (node (node (lf 14563942551) (lf 1053942375476805684) (lf 14563942551) (lf 14563942551)) (node (lf 14430101703) (lf 882780298319216648) (lf 14430101703) (lf 14430101703)) (lf 16040878279) (lf 9060679691)) (node (node (lf 15100813457) (lf 112158240014412) (lf 15100813457) (lf 15100813457)) (lf 8707854109071898083468) (lf 7986667575) (lf 963870381587218443))) (node (node (node (lf 1188959098322862084) (lf 954875276826345500) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1062946280693907596) (lf 1103472078994309146) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1777753) (lf 3309863)) (node (node (lf 14027071633) (lf 963886874261880872) (lf 14027071633) (lf 14027071633)) (node (lf 1432179319744348190) (lf 1103503967650562116) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 140202699612375) (lf 3277151)) (node (node (lf 972878685320429716) (lf 116555749425204) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1613961) (lf 8191246163922941165590) (lf 1613961) (lf 1613961)) (lf 15906726093) (lf 123154362794012)) (node (node (lf 8338730055520019054755) (lf 1008923972329013334) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13893198023) (lf 69826438225983) (lf 116557293224020)))) (node (node (node (node (lf 1106053) (lf 3489988636) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 1103466580228128776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1008921229322190992) (lf 3547567)) (node (node (lf 774698310208405636) (lf 117655797940252) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 1103492970386636836) (lf 1450033) (lf 1450033)) (lf 1558297154224209946) (lf 3309887)) (node (node (lf 46732801122309) (lf 1053936877918650412) (lf 46732801122309) (lf 46732801122309)) (node (lf 8338874188302428700867) (lf 6124985639985762959368) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1585320401054597152) (lf 3375473)) (node (node (lf 1946329101) (lf 1144037459110920244) (lf 1946329101) (lf 1946329101)) (node (lf 8043708269824413548682) (lf 936849888703545382) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129856716849) (lf 139646432772107))) (node (node (node (lf 2483101701) (lf 963864884028997660) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 1103469879031496716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 48933972254741) (lf 3260687)) (node (node (lf 1433739) (lf 128650377510940) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 134702523826218) (lf 12282388627) (lf 12282388627)) (lf 14832853197) (lf 3391821)) (node (node (lf 14429642899) (lf 1008900882584829996) (lf 14429642899) (lf 14429642899)) (node (lf 954875284410613892) (lf 828752500516749320) (lf 954875284410613892) (lf 954875284410613892)) (lf 15772442819) (lf 3539321)) (node (node (lf 14966579355) (lf 954863184614424630) (lf 14966579355) (lf 14966579355)) (lf 121509793849485) (lf 2023603) (lf 9060614196))) (node (node (node (lf 13221798021) (lf 7516618780) (lf 13221798021) (lf 13221798021)) (node (lf 3020201997) (lf 1103503964429336596) (lf 3020201997) (lf 3020201997)) (lf 103367511432038939215151174) (lf 3277083)) (node (node (lf 5435957257) (lf 112155286732840) (lf 5435957257) (lf 5435957257)) (node (lf 1515703) (lf 134705074077790) (lf 1515703) (lf 1515703)) (lf 105785658228184424664121374) (lf 3178841)) (node (node (lf 10805747849) (lf 954875276826345524) (lf 10805747849) (lf 10805747849)) (node (lf 13356277897) (lf 7674638245168773726220) (lf 13356277897) (lf 13356277897)) (lf 61030076604459) (lf 94560953008139)) (node (node (lf 2886000675) (lf 963886876543598676) (lf 2886000675) (lf 2886000675)) (lf 6376005711) (lf 2023639) (lf 100064618807350))) (node (node (node (lf 1187977) (lf 112157702848540) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 1103475377931894816) (lf 3288719403) (lf 3288719403)) (lf 66526963769429) (lf 3195179)) (node (node (lf 1812111379) (lf 1144030862041055272) (lf 1812111379) (lf 1812111379)) (node (lf 1507504) (lf 1103500669249847366) (lf 1507504) (lf 1507504)) (lf 140202699579599) (lf 3440993)) (node (node (lf 1269787) (lf 1008923970718318644) (lf 1269787) (lf 1269787)) (node (lf 1777801) (lf 6125057710773940551712) (lf 1777801) (lf 1777801)) (lf 1957999) (lf 6711115787)) (node (node (lf 29140078370853) (lf 1144031961552978006) (lf 29140078370853) (lf 29140078370853)) (lf 16040845519) (lf 1720444884026638398) (lf 1008923973604081750))))) (node (node (node (node (node (lf 90117) (lf 119855828107354) (lf 90117) (lf 90117)) (node (lf 88253503491431971867082756) (lf 123153356193888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 62128917192721) (lf 140204243271902)) (node (node (lf 1155211) (lf 1008922871206674460) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 1103490771094913056) (lf 4228243499) (lf 4228243499)) (lf 14564384981) (lf 3309873)) (node (node (lf 12013707411) (lf 123153356161064) (lf 12013707411) (lf 12013707411)) (node (lf 4765294659) (lf 1103512764146368586) (lf 4765294659) (lf 4765294659)) (lf 9371954918371161129118) (lf 3424613)) (node (node (lf 14698111123) (lf 1144031961552699444) (lf 14698111123) (lf 14698111123)) (node (lf 58829979623499) (lf 8191102054232423186464) (lf 58829979623499) (lf 58829979623499)) (lf 69826572574767) (lf 9060614172))) (node (node (node (lf 1204359) (lf 119852807553052) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 1103478674856214536) (lf 819750800901554310) (lf 819750800901554310)) (lf 6107619411) (lf 3260681)) (node (node (lf 385041) (lf 119854284357660) (lf 385041) (lf 385041)) (node (lf 11215841098488869093392) (lf 1103475378334548006) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 122610245066955) (lf 3260741)) (node (node (lf 14295408773) (lf 7896026213243641315372) (lf 14295408773) (lf 14295408773)) (node (lf 55530505150469) (lf 828744803935240200) (lf 55530505150469) (lf 55530505150469)) (lf 123710025113761) (lf 3359091)) (node (node (lf 6375612447) (lf 128650377510964) (lf 6375612447) (lf 6375612447)) (node (lf 44535388921925) (lf 8191246172719034187814) (lf 44535388921925) (lf 44535388921925)) (lf 974931) (lf 116557292929076))) (node (node (node (lf 2483200005) (lf 94565516541980) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 1103496267310956556) (lf 15772000427) (lf 15772000427)) (lf 9003002018649834406036) (lf 3227925)) (node (node (lf 1433759) (lf 139646433427484) (lf 1433759) (lf 1433759)) (node (lf 1387137825643986964) (lf 1103490772168654896) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1826911) (lf 3260753)) (node (node (lf 7896026205551422750854) (lf 1144008871808794668) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1468220762757849094) (lf 7969741112153366380552) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 195719848296484) (lf 3383707)) (node (node (lf 10625756950164884652048) (lf 100063612010550) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 121509793800333) (lf 2007253) (lf 9329115188))) (node (node (node (lf 581639) (lf 963870381587218460) (lf 581639) (lf 581639)) (node (lf 130303739125925) (lf 134702523662358) (lf 130303739125925) (lf 130303739125925)) (lf 122609976533143) (lf 3326241)) (node (node (lf 10805715085) (lf 128649974415400) (lf 10805715085) (lf 10805715085)) (node (lf 11946770586) (lf 134704133701694) (lf 11946770586) (lf 11946770586)) (lf 140202833862875) (lf 3359067)) (node (node (lf 14564139157) (lf 112157702848564) (lf 14564139157) (lf 14564139157)) (node (lf 14564253833) (lf 8191075026037589147668) (lf 14564253833) (lf 14564253833)) (lf 1630361895557480490) (lf 9328558108)) (node (node (lf 12013838499) (lf 116556286427220) (lf 12013838499) (lf 12013838499)) (lf 6375989319) (lf 206716307161176) (lf 963886874261880843)))) (node (node (node (node (lf 155655) (lf 139646433263623) (lf 155655) (lf 155655)) (node (lf 11544076450) (lf 8053981284) (lf 11544076450) (lf 11544076450)) (lf 14027448525) (lf 3260675)) (node (node (lf 1155085) (lf 116556286296092) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 1103473179177041956) (lf 7449600047) (lf 7449600047)) (lf 15101272277) (lf 3506485)) (node (node (lf 14161207443) (lf 819749693805723692) (lf 14161207443) (lf 14161207443)) (node (lf 13356277955) (lf 1103503968992739416) (lf 13356277955) (lf 13356277955)) (lf 53332690018385) (lf 3391851)) (node (node (lf 2214830107) (lf 119854284357684) (lf 2214830107) (lf 2214830107)) (node (lf 120410282221763) (lf 972878685588357156) (lf 120410282221763) (lf 120410282221763)) (lf 16040943823) (lf 139646432673799))) (node (node (node (lf 1335443) (lf 7516520476) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 1103490769484300296) (lf 26940786647049) (lf 26940786647049)) (lf 14698586323) (lf 3195149)) (node (node (lf 647215) (lf 1053965465221333020) (lf 647215) (lf 647215)) (node (lf 97318457409680) (lf 1103490771497566246) (lf 97318457409680) (lf 97318457409680)) (lf 999920078253867210) (lf 3227975)) (node (node (lf 47832446984211) (lf 8265096202707324796972) (lf 47832446984211) (lf 47832446984211)) (node (lf 11953940561512599404548) (lf 8191029983444245594120) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1859683) (lf 3252619)) (node (node (lf 4228112407) (lf 139646433361972) (lf 4228112407) (lf 4228112407)) (node (lf 1495239061920104516) (lf 909834889216999492) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1666396739890462770) (lf 123154631229492))) (node (node (node (lf 10000343173) (lf 112155286732828) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 1103472078591655956) (lf 1417261) (lf 1417261)) (lf 1761367) (lf 3227927)) (node (node (lf 1187857) (lf 954857684640038952) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 1103503966308384816) (lf 101717107859607) (lf 101717107859607)) (lf 69825498701911) (lf 3391829)) (node (node (lf 14563860629) (lf 981884780365135924) (lf 14563860629) (lf 14563860629)) (node (lf 14430101703) (lf 101164197068808) (lf 14430101703) (lf 14430101703)) (lf 1958055) (lf 3506559)) (node (node (lf 1319057) (lf 963882477154910284) (lf 1319057) (lf 1319057)) (lf 8707800064226900869260) (lf 8121147447) (lf 139647305891892))) (node (node (node (lf 1630343) (lf 100063074762780) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 1103500666028621846) (lf 130303739076749) (lf 130303739076749)) (lf 9076770979996205891734) (lf 3162407)) (node (node (lf 11879456905) (lf 954863182198259752) (lf 11879456905) (lf 11879456905)) (node (lf 173726327210012) (lf 1103492972534120516) (lf 173726327210012) (lf 173726327210012)) (lf 140202833862863) (lf 3490139)) (node (node (lf 14564139145) (lf 1008922871206674484) (lf 14564139145) (lf 14564139145)) (node (lf 14027366537) (lf 8191075027137100775446) (lf 14027366537) (lf 14027366537)) (lf 1071986469458690218) (lf 116557292929052)) (node (node (lf 15235080355) (lf 981902374564741206) (lf 15235080355) (lf 15235080355)) (lf 14027448519) (lf 1941725) (lf 1008922874092453972)))) (node (node (node (node (lf 548883) (lf 1144042956669141003) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 1103458883646619656) (lf 1368103) (lf 1368103)) (lf 14027432081) (lf 3350935)) (node (node (lf 95117487743109) (lf 117654455762972) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745452199) (lf 134701180764196) (lf 11745452199) (lf 11745452199)) (lf 1794139) (lf 3178813)) (node (node (lf 46731190509587) (lf 981879282806980652) (lf 46731190509587) (lf 46731190509587)) (node (lf 13624729795) (lf 630578718783406088) (lf 13624729795) (lf 13624729795)) (lf 1585320401457315920) (lf 3162479)) (node (node (lf 18143888187405) (lf 1053965465221333044) (lf 18143888187405) (lf 18143888187405)) (node (lf 129206509461699) (lf 882806693175001126) (lf 129206509461699) (lf 129206509461699)) (lf 17114718415) (lf 9060122664))) (node (node (node (lf 1089541) (lf 819749693805658140) (lf 1089541) (lf 1089541)) (node (lf 1333091880732491784) (lf 1103503963624030216) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 14698569923) (lf 3162383)) (node (node (lf 1302673) (lf 7517011996) (lf 1302673) (lf 1302673)) (node (lf 3691405331) (lf 1103503965637296166) (lf 3691405331) (lf 3691405331)) (lf 999919527894007962) (lf 3162443)) (node (node (lf 10256777044239291965446) (lf 8265105209906579554348) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14295867589) (lf 720650711330979848) (lf 14295867589) (lf 14295867589)) (lf 1925347) (lf 3449251)) (node (node (lf 10805829783) (lf 8265096208204882935862) (lf 10805829783) (lf 10805829783)) (node (lf 114912724082829) (lf 8191327255104513048646) (lf 114912724082829) (lf 114912724082829)) (lf 2007219) (lf 128649974415371))) (node (node (node (lf 13221601413) (lf 123151745187868) (lf 13221601413) (lf 13221601413)) (node (lf 3020251149) (lf 1103490770289606676) (lf 3020251149) (lf 3020251149)) (lf 48934106488855) (lf 3162395)) (node (node (lf 5435957261) (lf 94566053412904) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 134703731900490) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 69825364451415) (lf 3359063)) (node (node (lf 12416376969) (lf 100063074762804) (lf 12416376969) (lf 12416376969)) (node (lf 14027382981) (lf 936823494652968968) (lf 14027382981) (lf 14027382981)) (lf 16577847495) (lf 9060024348)) (node (node (lf 1335331) (lf 8265105231896812109908) (lf 1335331) (lf 1335331)) (lf 1695823) (lf 2089207) (lf 981884780365135883))) (node (node (node (lf 9740061023700435124228) (lf 1008918473160097820) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062944631225090188) (lf 1103496268250480666) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 53332287348821) (lf 3326247)) (node (node (lf 14027202705) (lf 1008922871206674472) (lf 14027202705) (lf 14027202705)) (node (lf 11732696719070564040734) (lf 1103512763743715396) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 122610245099679) (lf 3318163)) (node (node (lf 972878684649324680) (lf 116556286296116) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1777873) (lf 8191327228716233981974) (lf 1777873) (lf 1777873)) (lf 15906726061) (lf 123154631229468)) (node (node (lf 1351717) (lf 117655798054998) (lf 1351717) (lf 1351717)) (lf 14966972619) (lf 1720444884563640414) (lf 116557561659476)))) (node (node (node (node (lf 1138821) (lf 100059182333980) (lf 1138821) (lf 1138821)) (node (lf 10846892702916925472774) (lf 1103469878763061256) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1728595) (lf 3383707)) (node (node (lf 918813498284261508) (lf 1144031961552699420) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189365801) (lf 1103496268921569316) (lf 26941189365801) (lf 26941189365801)) (lf 1558295504352788506) (lf 3350935)) (node (node (lf 10182836931262867980292) (lf 94565516607532) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1613893) (lf 666607515802435592) (lf 1613893) (lf 1613893)) (lf 123710025212113) (lf 3408241)) (node (node (lf 1302559) (lf 128649974808628) (lf 1302559) (lf 1302559)) (node (lf 8634004080183119200394) (lf 972878685722574886) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 202317723713616) (lf 94561490010119))) (node (node (node (lf 4630585349) (lf 981879282806915100) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 1103473177566429196) (lf 11745468587) (lf 11745468587)) (lf 1531272257522516036) (lf 3293455)) (node (node (lf 1695883) (lf 128650914381852) (lf 1695883) (lf 1695883)) (node (lf 1466531) (lf 1103490771766001706) (lf 1466531) (lf 1466531)) (lf 15101305045) (lf 3490125)) (node (node (lf 12282224791) (lf 9371954890327439704108) (lf 12282224791) (lf 12282224791)) (node (lf 1630279) (lf 738665109840494600) (lf 1630279) (lf 1630279)) (lf 15772442787) (lf 3187075)) (node (node (lf 14966579351) (lf 9371900852629469298742) (lf 14966579351) (lf 14966579351)) (lf 130305886871693) (lf 1859795) (lf 7516618763))) (node (node (node (lf 1105927) (lf 8053489692) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 1103469879702585366) (lf 97318390292645) (lf 97318390292645)) (lf 103367511432038939215151126) (lf 3178785)) (node (node (lf 3288604689) (lf 116553870114856) (lf 3288604689) (lf 3288604689)) (node (lf 12013887643) (lf 134706147819630) (lf 12013887643) (lf 12013887643)) (lf 105785658228184424395685918) (lf 3211609)) (node (node (lf 12416458901) (lf 981896874993221684) (lf 12416458901) (lf 12416458901)) (node (lf 14564335815) (lf 882806691430170636) (lf 14564335815) (lf 14564335815)) (lf 58830516477995) (lf 94567328481308)) (node (node (lf 3422871587) (lf 9371909876321398472788) (lf 3422871587) (lf 3422871587)) (lf 7449747535) (lf 2023607) (lf 1144014369366392843))) (node (node (node (lf 106507) (lf 112158239719452) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 1103478676466827296) (lf 3288719399) (lf 3288719399)) (lf 1549291054346977364) (lf 3244331)) (node (node (lf 1812127763) (lf 1008923970718318632) (lf 1812127763) (lf 1812127763)) (node (lf 1507488) (lf 1103503967784779846) (lf 1507488) (lf 1507488)) (lf 140202699579551) (lf 3490145)) (node (node (lf 10404098780955983101962) (lf 117654455762996) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 972891882010476680) (lf 6493992592248802672672) (lf 972891882010476680) (lf 972891882010476680)) (lf 69826572574827) (lf 128649974218759)) (node (node (lf 55528357437477) (lf 1008926170010091610) (lf 55528357437477) (lf 55528357437477)) (lf 1712209) (lf 140204243271902) (lf 117654455762955))))) (node (node (node (node (node (lf 155653) (lf 123154362990688) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1144037459110953056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12396644407632502292496) (lf 3187075)) (node (node (lf 1269899) (lf 116554944118812) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 1103496268653133856) (lf 7449468971) (lf 7449468971)) (lf 14564384981) (lf 3375413)) (node (node (lf 14161191059) (lf 8053882920) (lf 14161191059) (lf 14161191059)) (node (lf 5033730115) (lf 1103500669920936016) (lf 5033730115) (lf 5033730115)) (lf 9371954918370892693662) (lf 3457381)) (node (node (lf 981871590588432522) (lf 1008926169741606964) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 99739700883462732043010058) (lf 8191246169420499304480) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 110621361578709332567638062) (lf 9060679708))) (node (node (node (lf 1335431) (lf 123151745089564) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 134702523547656) (lf 26940786663461) (lf 26940786663461)) (lf 5839151123) (lf 3293449)) (node (node (lf 647185) (lf 119854821228572) (lf 647185) (lf 647185)) (node (lf 11216124826914795126800) (lf 1103478676869480486) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 122610245066907) (lf 3342661)) (node (node (lf 116558232961156) (lf 819749696892747820) (lf 116558232961156) (lf 116558232961156)) (node (lf 55531042021381) (lf 675614715057192968) (lf 55531042021381) (lf 55531042021381)) (lf 1013431976714764448) (lf 3391859)) (node (node (lf 2080595991) (lf 128650914381876) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921869) (lf 8191291208715307974694) (lf 44535388921869) (lf 44535388921869)) (lf 974899) (lf 117656804573236))) (node (node (node (lf 4630683653) (lf 94566053412892) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 1103500665357533196) (lf 15772016811) (lf 15772016811)) (lf 9002984002601856041108) (lf 3277077)) (node (node (lf 1695903) (lf 94561490010152) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 1103492971191943216) (lf 1499191) (lf 1499191)) (lf 53332690034775) (lf 3293521)) (node (node (lf 10805764245) (lf 918834384642424884) (lf 10805764245) (lf 10805764245)) (node (lf 13893165251) (lf 8191102041038283653128) (lf 13893165251) (lf 13893165251)) (lf 1859783) (lf 3408255)) (node (node (lf 1297089471455674384) (lf 1144014369366769718) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 130305886822541) (lf 2023543) (lf 139646432870407))) (node (node (node (lf 1122439) (lf 1008906378532012060) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 1103489670912180246) (lf 97318390243469) (lf 97318390243469)) (lf 9076798002144061571270) (lf 3195173)) (node (node (lf 11879456909) (lf 7516618792) (lf 11879456909) (lf 11879456909)) (node (lf 434221) (lf 134704670638142) (lf 434221) (lf 434221)) (lf 123710025195679) (lf 3391835)) (node (node (lf 12416458889) (lf 112158239719476) (lf 12416458889) (lf 12416458889)) (node (lf 1630345) (lf 828753600833699860) (lf 1630345) (lf 1630345)) (lf 131407411962027) (lf 100064618266652)) (node (node (lf 15235063971) (lf 1144030862041186388) (lf 15235063971) (lf 15235063971)) (lf 7449731143) (lf 25233924184) (lf 963886877818667092)))) (node (node (node (node (lf 286727) (lf 139646433263627) (lf 286727) (lf 286727)) (node (lf 11074289796) (lf 139646433427556) (lf 11074289796) (lf 11074289796)) (lf 123709085573325) (lf 3285391)) (node (node (lf 80999653353768227677749252) (lf 1144030862041055260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 1103475378200330276) (lf 11879702699) (lf 11879702699)) (lf 15101272277) (lf 3359031)) (node (node (lf 12013756563) (lf 918828887084269612) (lf 12013756563) (lf 12013756563)) (node (lf 13624713411) (lf 1103512765085892696) (lf 13624713411) (lf 13624713411)) (lf 53332690018337) (lf 3441003)) (node (node (lf 15944730714125) (lf 119854821228596) (lf 15944730714125) (lf 15944730714125)) (node (lf 129206375243971) (lf 828755801064947750) (lf 129206375243971) (lf 129206375243971)) (lf 16040943791) (lf 139647037456412))) (node (node (node (lf 1597587) (lf 8053391388) (lf 1597587) (lf 1597587)) (node (lf 1333091880732508196) (lf 1103492968507588616) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 14295916739) (lf 3244301)) (node (node (lf 81605370723245044590002182) (lf 123153356161052) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 1103492970520854566) (lf 1466419) (lf 1466419)) (lf 999920078253867162) (lf 3260743)) (node (node (lf 47832447049751) (lf 954857685714108460) (lf 47832447049751) (lf 47832447049751)) (node (lf 13758931139) (lf 6051252706886319079432) (lf 13758931139) (lf 13758931139)) (lf 7181475939) (lf 3375481)) (node (node (lf 6375596055) (lf 139646433427508) (lf 6375596055) (lf 6375596055)) (node (lf 1495239061920104460) (lf 936856486981271620) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2023669) (lf 6711312395))) (node (node (node (lf 11074084997) (lf 116553870114844) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 1103473178103300116) (lf 26941055131685) (lf 26941055131685)) (lf 52232775721031) (lf 3277079)) (node (node (lf 1140957193) (lf 1008900880973791272) (lf 1140957193) (lf 1140957193)) (node (lf 828762948696850582) (lf 1103512762401538096) (lf 828762948696850582) (lf 828762948696850582)) (lf 53332690001951) (lf 3424597)) (node (node (lf 10805764233) (lf 1008906378532012084) (lf 10805764233) (lf 10805764233)) (node (lf 1695943) (lf 936849886690279432) (lf 1695943) (lf 1695943)) (lf 2023623) (lf 9060122635)) (node (node (lf 15100813457) (lf 963882478497087564) (lf 15100813457) (lf 15100813457)) (lf 8707854109071898132620) (lf 8523800663) (lf 918834388602028086))) (node (node (node (lf 1122313) (lf 100063611633692) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 1103503964563554326) (lf 792728653582860428) (lf 792728653582860428)) (lf 9076798002144061472918) (lf 3227943)) (node (node (lf 14026940553) (lf 100062269456424) (lf 14026940553) (lf 14026940553)) (node (lf 69823216672815) (lf 1103496271069052996) (lf 69823216672815) (lf 69823216672815)) (lf 140202833862815) (lf 3162463)) (node (node (lf 828750302433935496) (lf 116554944118836) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1777861) (lf 828753600967917590) (lf 1777861) (lf 1777861)) (lf 1071986469458493610) (lf 117656804573212)) (node (node (lf 12013887651) (lf 1008923970986836054) (lf 12013887651) (lf 12013887651)) (lf 14966989007) (lf 16376496348) (lf 116557293060180)))) (node (node (node (node (lf 548899) (lf 139647037456504) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 1103463281693196296) (lf 30239321546787) (lf 30239321546787)) (lf 123709085556881) (lf 3482023)) (node (node (lf 112711552868493) (lf 1053959967663112220) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 1103489671851704356) (lf 16040452267) (lf 16040452267)) (lf 1558297154224275530) (lf 3244351)) (node (node (lf 46732801122323) (lf 1008900880973856812) (lf 46732801122323) (lf 46732801122323)) (node (lf 14161633475) (lf 7674476113383164837896) (lf 14161633475) (lf 14161633475)) (lf 1585320401457315872) (lf 3285391)) (node (node (lf 2214830101) (lf 123152819290164) (lf 2214830101) (lf 2214830101)) (node (lf 129207314800843) (lf 891813892429758502) (lf 129207314800843) (lf 129207314800843)) (lf 17114718383) (lf 116557292929064))) (node (node (node (lf 872488965) (lf 918828887084204060) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 1103512759717183496) (lf 1400875) (lf 1400875)) (lf 14698569875) (lf 3211535)) (node (node (lf 1433745) (lf 8053882908) (lf 1433745) (lf 1433745)) (node (lf 1499315) (lf 1103512761730449446) (lf 1499315) (lf 1499315)) (lf 15101305051) (lf 3195211)) (node (node (lf 84023517546408279781031942) (lf 963864886311043116) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13758931077) (lf 7674566185375712411656) (lf 13758931077) (lf 13758931077)) (lf 1859779) (lf 3473785)) (node (node (lf 14966595743) (lf 954863183272247350) (lf 14966595743) (lf 14966595743)) (lf 121509793849541) (lf 2023651) (lf 128652189450292))) (node (node (node (lf 11074183301) (lf 6711312412) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 1103496267847827476) (lf 26941055082509) (lf 26941055082509)) (lf 47834326425623) (lf 3195163)) (node (node (lf 2214731785) (lf 1144008871808172072) (lf 2214731785) (lf 2214731785)) (node (lf 1107986675685179542) (lf 134704134553680) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 69825364418591) (lf 3408215)) (node (node (lf 14563860617) (lf 100063611633716) (lf 14563860617) (lf 14563860617)) (node (lf 14564253893) (lf 8191246156226359771144) (lf 14564253893) (lf 14564253893)) (lf 1108016365385072806) (lf 2684583947)) (node (node (lf 2617548835) (lf 963886875201421396) (lf 2617548835) (lf 2617548835)) (lf 5436465227) (lf 17114783959) (lf 1053942375476805643))) (node (node (node (lf 1188972292462395396) (lf 112156897542172) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1062946280693858444) (lf 1103472079396962336) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 66526426882133) (lf 3457321)) (node (node (lf 1204243) (lf 116554944118824) (lf 1204243) (lf 1204243)) (node (lf 12416589985) (lf 1103492972668338246) (lf 12416589985) (lf 12416589985)) (lf 140202699612367) (lf 3375457)) (node (node (lf 972878685320429704) (lf 1144030862041055284) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 14564335753) (lf 828753601236353050) (lf 14564335753) (lf 14564335753)) (lf 15906480301) (lf 6711115783)) (node (node (lf 55528088969251) (lf 1144031961552814166) (lf 55528088969251) (lf 55528088969251)) (lf 16040714443) (lf 1720444884563640382) (lf 1144030862645379156)))) (node (node (node (node (lf 1204357) (lf 112155286634524) (lf 1204357) (lf 1204357)) (node (lf 10846928731713944436742) (lf 1103472077786349576) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 5839167571) (lf 3178761)) (node (node (lf 7527046280383705464964) (lf 1008926169741606940) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688745) (lf 1103500666968145956) (lf 62125695688745) (lf 62125695688745)) (lf 12765570287405265141786) (lf 3178821)) (node (node (lf 10182981046450943836164) (lf 94566053478444) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55530505150531) (lf 7674512142180183867400) (lf 55530505150531) (lf 55530505150531)) (lf 123710025212065) (lf 3441009)) (node (node (lf 2214846491) (lf 7517012020) (lf 2214846491) (lf 2214846491)) (node (lf 8634058124478226456714) (lf 999900283486847014) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 202317723713584) (lf 94567328546860))) (node (node (node (lf 1409392645) (lf 1008900880973791260) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 1103478675124649996) (lf 129204361732267) (lf 129204361732267)) (lf 1531272257522515988) (lf 3326223)) (node (node (lf 1302663) (lf 1144042956669141020) (lf 1302663) (lf 1302663)) (node (lf 1466515) (lf 134702523875376) (lf 1466515) (lf 1466515)) (lf 15101305037) (lf 3178833)) (node (node (lf 14429708439) (lf 94565517000748) (lf 14429708439) (lf 14429708439)) (node (lf 12027664488512300269574) (lf 7969732104954111623176) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 195719848542276) (lf 3219847)) (node (node (lf 1318945) (lf 963870382527004726) (lf 1318945) (lf 1318945)) (lf 130306155323589) (lf 1859763) (lf 9329049652))) (node (node (node (lf 73735) (lf 139646432870428) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 1103472078725873686) (lf 97318390292621) (lf 97318390292621)) (lf 122610110881991) (lf 3211553)) (node (node (lf 5436088337) (lf 117653515960360) (lf 5436088337) (lf 5436088337)) (node (lf 1458346) (lf 134703328297022) (lf 1458346) (lf 1458346)) (lf 105785658223678075989245982) (lf 3227993)) (node (node (lf 14563942549) (lf 1008918473160097844) (lf 14563942549) (lf 14563942549)) (node (lf 1712327) (lf 909828289194442764) (lf 1712327) (lf 1712327)) (lf 1630363545429098570) (lf 3489890311)) (node (node (lf 6644097059) (lf 1008922871475208276) (lf 6644097059) (lf 6644097059)) (lf 5302214727) (lf 16577650871) (lf 112159246712908))) (node (node (node (lf 221195) (lf 1144026463994478620) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 134702523744288) (lf 4228259887) (lf 4228259887)) (lf 1549304248486510676) (lf 3309867)) (node (node (lf 82814444134824463330082835) (lf 117655797940264) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1441952) (lf 1103512763877933126) (lf 1441952) (lf 1441952)) (lf 9371954918371161194702) (lf 3514795)) (node (node (lf 85232590831888008332066826) (lf 1053959967663112244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1663051) (lf 6494001599448057430048) (lf 1663051) (lf 1663051)) (lf 62129856929871) (lf 128651921014812)) (node (node (lf 55528894308389) (lf 1008926171352268890) (lf 55528894308389) (lf 55528894308389)) (lf 62128917192783) (lf 17114775790) (lf 117656804786262))))) (node (node (node (node (node (lf 286725) (lf 123154631426144) (lf 286725) (lf 286725)) (node (lf 88255274414894044026257412) (lf 123153356292192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12396716465226540220432) (lf 3195139)) (node (node (lf 1400971) (lf 1053958868151468060) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 1103500666699710496) (lf 4228243495) (lf 4228243495)) (lf 15101272279) (lf 3391797)) (node (node (lf 10403111059) (lf 139646433263656) (lf 10403111059) (lf 10403111059)) (node (lf 5033746499) (lf 1103503968455868496) (lf 5033746499) (lf 5033746499)) (lf 9371950412022486253726) (lf 3506533)) (node (node (lf 18143888236565) (lf 119853479051316) (lf 18143888236565) (lf 18143888236565)) (node (lf 99740291179273090748661770) (lf 828753601907441700) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13503584176538449985582) (lf 8053293067))) (node (node (node (lf 1597575) (lf 6711214108) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 134699301715976) (lf 22542605918217) (lf 22542605918217)) (lf 6107586579) (lf 3326217)) (node (node (lf 385055) (lf 1144034160575987740) (lf 385055) (lf 385055)) (node (lf 11879702701) (lf 134702523793446) (lf 11879702701) (lf 11879702701)) (lf 122610245001371) (lf 3162439)) (node (node (lf 1237015) (lf 9371864818334892130348) (lf 1237015) (lf 1237015)) (node (lf 11953940565911115702338) (lf 7305586267904576503816) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 1013431976446263456) (lf 3424627)) (node (node (lf 4228112411) (lf 1144042956669141044) (lf 4228112411) (lf 4228112411)) (node (lf 42336231399437) (lf 8191327237512327004198) (lf 42336231399437) (lf 42336231399437)) (lf 811091) (lf 119856096297012))) (node (node (node (lf 4630814725) (lf 1144008871808172060) (lf 4630814725) (lf 4630814725)) (node (lf 15771984035) (lf 1103512759985618956) (lf 15771984035) (lf 15771984035)) (lf 9003002017000365523092) (lf 3162391)) (node (node (lf 1695919) (lf 819749693805658152) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 1103496269726875696) (lf 34638307581975) (lf 34638307581975)) (lf 69825498701915) (lf 3342673)) (node (node (lf 10134659209) (lf 954863182198259764) (lf 10134659209) (lf 10134659209)) (node (lf 14430036163) (lf 828759097586614280) (lf 14430036163) (lf 14430036163)) (lf 2023663) (lf 3441023)) (node (node (lf 1319071) (lf 1144014369366933558) (lf 1319071) (lf 1319071)) (lf 8707854109071898132676) (lf 8523817079) (lf 139647037456436))) (node (node (node (lf 1237127) (lf 100062269456412) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 1103490770423824406) (lf 130304007577765) (lf 130304007577765)) (lf 8191327264458147414166) (lf 3227941)) (node (node (lf 14026940557) (lf 8053489704) (lf 14026940557) (lf 14026940557)) (node (lf 434205) (lf 134705073340478) (lf 434205) (lf 434205)) (lf 140202833862871) (lf 3440987)) (node (node (lf 14563942537) (lf 1144026463994478644) (lf 14563942537) (lf 14563942537)) (node (lf 14564335813) (lf 8191102047635353419796) (lf 14564335813) (lf 14564335813)) (lf 131407411765419) (lf 112159246352412)) (node (node (lf 11476983971) (lf 116556286525524) (lf 11476983971) (lf 11476983971)) (lf 7449862223) (lf 2007277) (lf 1008922873824018516)))) (node (node (node (node (lf 155659) (lf 128651921064042) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 1144042956669255786) (lf 94569074278532) (lf 94569074278532)) (lf 15101206735) (lf 3318163)) (node (node (lf 81000833945388945089052676) (lf 981902372551442460) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 1103478676735262756) (lf 11879702695) (lf 11879702695)) (lf 1777877) (lf 3408183)) (node (node (lf 14161240211) (lf 954857684640104492) (lf 14161240211) (lf 14161240211)) (node (lf 14161584323) (lf 5534653800828964536328) (lf 14161584323) (lf 14161584323)) (lf 53332689952801) (lf 3457387)) (node (node (lf 1946378261) (lf 1144034160575987764) (lf 1946378261) (lf 1946378261)) (node (lf 129207314784459) (lf 828759099599880230) (lf 129207314784459) (lf 129207314784459)) (lf 140203773485263) (lf 139646432673803))) (node (node (node (lf 1597603) (lf 139646432772124) (lf 1597603) (lf 1597603)) (node (lf 1333088032240467976) (lf 1103496267042521096) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 14295916691) (lf 3260685)) (node (node (lf 1187979) (lf 1144037459110920220) (lf 1187979) (lf 1187979)) (node (lf 3691421747) (lf 1103496269055787046) (lf 3691421747) (lf 3691421747)) (lf 999920078253801626) (lf 3293511)) (node (node (lf 10256632915856606773254) (lf 954857687056285740) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14295802051) (lf 6125039683181291503624) (lf 14295802051) (lf 14295802051)) (lf 6778806339) (lf 3408249)) (node (node (lf 6375858207) (lf 918834387595395126) (lf 6375858207) (lf 6375858207)) (node (lf 1495239061920055308) (lf 999907981276201030) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2007267) (lf 128649974415367))) (node (node (node (lf 10000375941) (lf 117653515960348) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 1103478675661520916) (lf 26941055131661) (lf 26941055131661)) (lf 52232775720983) (lf 3293463)) (node (node (lf 2214731789) (lf 94564711235624) (lf 2214731789) (lf 2214731789)) (node (lf 1107986675685277862) (lf 134703329247300) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 69825498701903) (lf 3473749)) (node (node (lf 12416458903) (lf 100062269456436) (lf 12416458903) (lf 12416458903)) (node (lf 1761479) (lf 972878683709308936) (lf 1761479) (lf 1761479)) (lf 1630375) (lf 100064618266635)) (node (node (lf 1843361) (lf 1144026463994675276) (lf 1843361) (lf 1843361)) (lf 8707854107422429315212) (lf 8523800631) (lf 963870384875814966))) (node (node (node (lf 9740061023700435124228) (lf 1144014369366392860) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280693907620) (lf 1103469879971020826) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 9076798001593970114710) (lf 3260711)) (node (node (lf 11879587985) (lf 112158239719464) (lf 11879587985) (lf 11879587985)) (node (lf 69823216672799) (lf 1103500669115629636) (lf 69823216672799) (lf 69823216672799)) (lf 122610245099727) (lf 3244383)) (node (node (lf 972865490509791368) (lf 1053958868151468084) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14564237449) (lf 999900282413105174) (lf 14564237449) (lf 14564237449)) (lf 1062978719843958954) (lf 119856096296988)) (node (node (lf 15235113123) (lf 1008923971792142422) (lf 15235113123) (lf 15235113123)) (lf 16040730831) (lf 2089087) (lf 116557293158484)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94560953106460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 1103464381204840456) (lf 30239724216359) (lf 30239724216359)) (lf 15101206673) (lf 3514795)) (node (node (lf 112711552835717) (lf 117655261069340) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 1103490771363348516) (lf 16040452263) (lf 16040452263)) (lf 1558297154224275482) (lf 3277119)) (node (node (lf 46732801187861) (lf 94564711301164) (lf 46732801187861) (lf 46732801187861)) (node (lf 15235375299) (lf 5534689829625983565832) (lf 15235375299) (lf 15235375299)) (lf 1585320401457250336) (lf 3309935)) (node (node (lf 2214830093) (lf 123153356161076) (lf 2214830093) (lf 2214830093)) (node (lf 129207314768067) (lf 909828290939273254) (lf 129207314768067) (lf 129207314768067)) (lf 1144045712696787118) (lf 9060679720))) (node (node (node (lf 1409359877) (lf 954857684640038940) (lf 1409359877) (lf 1409359877)) (node (lf 10994466657705893576714) (lf 1103466580496564236) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1744981) (lf 3244303)) (node (node (lf 1695889) (lf 139646433263644) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 1103478677137915946) (lf 12282388643) (lf 12282388643)) (lf 14832853205) (lf 3244363)) (node (node (lf 12282159251) (lf 1008900881242652716) (lf 12282159251) (lf 12282159251)) (node (lf 14295801989) (lf 8191075019440519381000) (lf 14295801989) (lf 14295801989)) (lf 1859747) (lf 3506553)) (node (node (lf 10671579287) (lf 8634031089679745056822) (lf 10671579287) (lf 10671579287)) (lf 112713566560397) (lf 2023635) (lf 7516618759))) (node (node (node (lf 13221666949) (lf 128649974415388) (lf 13221666949) (lf 13221666949)) (node (lf 3288702989) (lf 1103500665894404116) (lf 3288702989) (lf 3288702989)) (lf 52232641372183) (lf 3244315)) (node (node (lf 3288473609) (lf 100059182432296) (lf 3288473609) (lf 3288473609)) (node (lf 1107986125593821334) (lf 134704671424600) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 105784551419033653416149022) (lf 3490135)) (node (node (lf 14564139159) (lf 1144014369366392884) (lf 14564139159) (lf 14564139159)) (node (lf 1630405) (lf 828753600296828940) (lf 1630405) (lf 1630405)) (lf 1925227) (lf 94567060045852)) (node (node (lf 2885984291) (lf 963886876006727764) (lf 2885984291) (lf 2885984291)) (lf 5436465223) (lf 17114783927) (lf 100064618741814))) (node (node (node (lf 1188972292932182022) (lf 1053954470104891420) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1433647) (lf 1103473178908606496) (lf 1433647) (lf 1433647)) (lf 66526963769431) (lf 3162411)) (node (node (lf 1543675923) (lf 116556286296104) (lf 1543675923) (lf 1543675923)) (node (lf 12349472928) (lf 1103496271203270726) (lf 12349472928) (lf 12349472928)) (lf 140202699612319) (lf 3408225)) (node (node (lf 972878685320413320) (lf 981902372551442484) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1712265) (lf 999900282681540634) (lf 1712265) (lf 1712265)) (lf 130307833036972) (lf 9060515868)) (node (node (lf 55528894275619) (lf 117655798153302) (lf 55528894275619) (lf 55528894275619)) (lf 14966972615) (lf 1720444884563509310) (lf 1008923973335646294)))) (node (node (node (node (lf 1335429) (lf 116553870016540) (lf 1335429) (lf 1335429)) (node (lf 10846928735012546469894) (lf 1103473177297993736) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 6107603027) (lf 3211529)) (node (node (lf 918828891648401546) (lf 119853479051292) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 62125695672361) (lf 1103503965503078436) (lf 62125695672361) (lf 62125695672361)) (lf 122610379350219) (lf 3195205)) (node (node (lf 10182981059645083369476) (lf 1144008871808237612) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 55531042021443) (lf 5903633718300100444168) (lf 55531042021443) (lf 55531042021443)) (lf 123710025179345) (lf 3457393)) (node (node (lf 2214846487) (lf 8053882932) (lf 2214846487) (lf 2214846487)) (node (lf 8634058124478159274122) (lf 1071957877524906022) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 202317723467824) (lf 100064618266676))) (node (node (node (lf 2483134469) (lf 94564711235612) (lf 2483134469) (lf 2483134469)) (node (lf 11611234467) (lf 134699570151436) (lf 11611234467) (lf 11611234467)) (lf 1531270608053633044) (lf 3391763)) (node (node (lf 1433735) (lf 8053981212) (lf 1433735) (lf 1433735)) (node (lf 3557187621) (lf 134701986070576) (lf 3557187621) (lf 3557187621)) (lf 14832804045) (lf 3211601)) (node (node (lf 14429905047) (lf 94566053871660) (lf 14429905047) (lf 14429905047)) (node (lf 1468216364241534982) (lf 828753600028393480) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 195719848542244) (lf 3416479)) (node (node (lf 53328528777233) (lf 963870383869182006) (lf 53328528777233) (lf 53328528777233)) (lf 114912724033677) (lf 1728691) (lf 9060679732))) (node (node (node (lf 188423) (lf 918834384642424860) (lf 188423) (lf 188423)) (node (lf 130304007577771) (lf 1103473178237517846) (lf 130304007577771) (lf 130304007577771)) (lf 122610110881943) (lf 3244321)) (node (node (lf 5436219409) (lf 123151745187880) (lf 5436219409) (lf 5436219409)) (node (lf 1458330) (lf 134703462531134) (lf 1458330) (lf 1458330)) (lf 123710025195735) (lf 3277145)) (node (node (lf 12416360585) (lf 112156897542196) (lf 12416360585) (lf 12416360585)) (node (lf 14027382921) (lf 936849886958714892) (lf 14027382921) (lf 14027382921)) (lf 1630363545429098538) (lf 9060122652)) (node (node (lf 11208532131) (lf 1008922872280514644) (lf 11208532131) (lf 11208532131)) (lf 6375989323) (lf 206716307161176) (lf 963886874261880839))) (node (node (node (lf 352267) (lf 963886874261880860) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 134700912328736) (lf 7449485359) (lf 7449485359)) (lf 1549304248956297302) (lf 3211569)) (node (node (lf 10134659219) (lf 1144031961552699432) (lf 10134659219) (lf 10134659219)) (node (lf 12349472928) (lf 1103496271471706186) (lf 12349472928) (lf 12349472928)) (lf 8265145767599913156766) (lf 3375461)) (node (node (lf 10404368998033204142090) (lf 117655261069364) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 50033081294923) (lf 828753601639006240) (lf 50033081294923) (lf 50033081294923)) (lf 62129856929839) (lf 128649974218763)) (node (node (lf 55528894341157) (lf 1144034160576069722) (lf 55528894341157) (lf 55528894341157)) (lf 62128917192781) (lf 17114775774) (lf 117656804851798))))))
set_option maxRecDepth 524288 in
private def p23991 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8e603f823882fb01f40be434180c60d0219fc063067d023603d808c870f02041c3433d80c60cf21a1c063068505fe03e817e843b018410e422180c2088210dc0610435087e030821e826b017c09a413180be04c2099c05f026504be02f812e870b02041c2408f80f6023a1d5c3ff07551c2639987268e071ccc38140fd8e7e03f235cc73f0d71182639586088dbb1cac36e46678e56199a321c72b0c851c1639d8c508dfb1cec38946b38e761aca37dc6fd0df51bae37e86ea8da31bf436846bb8dfa1aea379c7210e1d1bc639087048c231d0c30846e18e861c2234dc69b0dc11b1e34d86c68d4b1a6c35246df8de61c5a334c6f30cd11a7e38a86f08d271c5436f46618e2a1982303c73d0c0d199639e869e8c7f1cf433245ab8e5216aa308c7230b550bae34982ea81fb18fc07e40178c22005a305c60b002d182630480168c0f181c00b4c1b81f6017c60d4c93833a324a0f7c08703dd2f960438be4873302241cc409d81060272111c06904450e6e044839a8493021c12444438b86110a0a1c0670285026e041809a8133020c04c409f8106027a224c5c3089111162e184448883170c22044478b86111a087c085021d06160428184992701f407c818702f519fe2ba826e8cf319fc33c4bcb8a462f2a648c64b0d29323e2b982708d331bcc34c46538e76194a646c07b01a2095401f808c991703dc0974c89810a06e46394c87832a070a642c1fd1781320e0d980c8990300bc19c4c7f83be083263ec13d08d531ee1a7846a98f30fdc2aa46398a120712056c639015931de248852898eb03cc1f580c898e703cc638c3ed0191184e30980908c8b1c543224c6f8b32101a636c6a70c39181602e80810c0a317a61dcc3b038931ae35486b58e7a1ad2611c087051a03221cec08907391aae02e8c6a8c6f02b461181308c6702b431986370e761cac30e86ab18d701c4004833c873f02241cf4c6980d20a3c0644c67839e0bf2614cc290389316602e8c5898cb0fb42834c63806a0242630c6210cf5317e1ea805d060e0cfa62ec05d067d316e35e840698b30024038463d8c7a02b262bc05d0261315607f81248a03143c2804c538c421b02628c63301590846108821a8e4b1cfc39285aa989f0174113803900dd313631086809897143c20446978e2a1a5a608c0ad1822071260bc017015a305c303467d8de619f2350c72b0d4131260f082708d631a6c35846138c2602b2623c05104c30984104c1e1041118d631a80ac8a0302b420485010c65311602e80cd011a01c4621c6210c59310621184c5092d30fe2628a048e9301a43a44c3d883e10ea11bc07f046d30ee325865e98731b1c34d86308ce3020c07282650ce130de0e785288ceb1c8433a4c3582b60bf2619c14505f5185e30b86d08e930a3c3a44bdb97b61452618c7450dcb1cfc3724c2f8a2a2f6c2f147318e661cc231dc63b01591b5e36b86fd0e951b2e39f86ca985b173426585f68e831d0c3a08bfe8c83190439e861e98570fbc064460f81c2183a33bc73b0ced19b6395866c9853197c310c72b0c4118ae39e862a981316ac60486fe8ce3014404c466b8e7a19e20ecc06103b1184e319873b0c51183e04180490131181635880ad0c2618f2039c66b0ce21814307861d0d5e01ca60fc637015901ce60f8072984f02b419f8637184b1cac35541d983b2086a33fc73d0cfd183630680ac8c971cac3254c238c961cac31b460d8c1a18e2610c2a50d07183c3414c1f80120cfa323c73b0c8d30760378c03815a300c30e46598e2a1962326c6a70cb51836306864d025d303e607866a983706940974c198e7619aa32ac73d0ca91a9e39d86a6982f1cf431a4c158cb6070a609c0db038202b4608cc030cb519be32687150cdd303e39d861c8237070408d8c0d8cba302e39e864098131d0c3914bcf81122f3a603c60f0ce130163a2870b8e7e1c2a108c671015a183c31d420b8416007c1084c038e7618ca3a4c1df04451c7e3a4859d0c2b185438f4bb78b8e2eda348c5c70bc1186e3a0861b0e5a178230cc5c3066612fc22041eb8c321a420f4c1e903d61702600c43d0da2178c30bc6170e6d2fee5fd874097ff171c2fb4bfd8e5e1a1e39f868697f7186c39685e297f3171c2f14bf783ca00c25fac515083a1be4366843c97e7173c2fb468d8e861a325f8c41f08792fbe25c85ec97db20fc17389168e4f1c9c2d546cd8e661b32371c7430dc52fae37187430e592fa60e880c88da71d0c3694be785be0b8415d824883df07bc14a824897cb0a4c1244be38ae212e41c783c697c317cc2cd87410e861c625efc5df17bb144c5edc7310e661be25ecc41d087511b6189846c97af02241f88313073d2f561fb81bb08c613fa5e9c009000a00041eb8453067a04c45e8c6ad0a9b1c5432645458a8a15342e041e583c607942e04bcf87e60e7a5e6c4bd07992f2e1f68bc9836a13fa376c73b0dd92f1e2ba85ec978b101435385018e761af2236c08907e20e62233c46d0b6e119a1d8c089061a0ec227ec501018a13f25e1c1b50a460fb428143b187620fa41cc4561870615825e0c5e10a7e2efe39787018e7e1c025dec575177712f42f64bb98706126a207c40f082e03225dbc5e10bea1cb44f7c7430e81043e087818493bf2edc4ef847513dd2ede23b847913ad10be216842f00612ed626284230929) (q (ReplayFast.packedGroup 6 0x35be25381848cfb08dc33e8d6e9bf300f464ac193019e32526fbc0bf01620aaa6fac1ad08ae04c230bc41d0b92185c2ef4df38326033c0474c8b807a033c6454df19ab6166a6f7c255012137b639a85e49bd717242f146178c2e10ea6f4cd5b0d21379e173876c83b30a040ec4219844e08626f2c7410d21084611282109b93067c0e247a98b1217f23b8c5d71b9107763b882e70f51076e0ee81db0c21378e2ef86110e5937863568c250a9a307c00781309bbf0b9c3df4ddd8f7e376e17387849917064c64543c5878a17b26ecc5c70be5375e1c785689bab0c1c1c24c8b811e322c08e4ce1802a001c6704cd9860633626e6c0c1017a01ac03385051b9a140a6e9c06b00ce10a42354dd18cca0ca26e7c4bf18893736218846a8bef17dc16ac2d50e95372e27f85fe9b9301a40338dc7856a0b5a5c4c229044e2e226e2c06900ce0b325f7c57517dd1aae31186ad0d55084613d821080e701cc10d41f18b7616fc0f84dc3856a0b7a6e0c89308ee22a26dfc1d50512086a6dec33f0156086a399c4050e661b026ddc30d073136e62eb85fc9b6f09fc0688c1e83d307a41114135834a03ec09a4d91862e1702668c4a708d90e2625c838919a135de2408d811aee05146c845618ac236d637986e89b670b6417d4db180ce01946d7c1cf02dd36b62e985fa9b5710a42ee85c09b5316a41614da78a5a14f25fec5d70bfd16962d286f10a7e16842d485e117fa0b0a2d2c6890e6a0b0c2d285e09b4b131c6d285a70b46157460285f29b4b131c69b8d9c9b4707f416186890d161bc4368853f0b4e10f26d0c38f079d367e2bd8d1d8a5a34742ae4d9d898e125264fc089010e327a6cdc2990b393666381871c9b2f14ac5e045178986145a6cac6d308b5364e0fd85429b2310a427385d508d1363604480830ae236322d5c5ab1b1f1b4421d45f58af217d26c6c4110799362e0418087005209b26c4c48b0881361e2e58bc09b0b172c2f04d838bb231ea6c0c4bb0902341a6bfc1fb1afb14b429f4d7b870612526bcc089010a12dc21584b08e73053c17e4029803600a410641eb8bc207ac39c4d7789ce14926bac4c7092d35ce01a807118861c3a6b8c053013935be03f82790c7535b607984189ad702041ef87048407089c0ea82029ad303bc6b3c1b501911d063a0872c9acb14b45e04d63883e125a6b0c5431abf2efc2f04d5780ce355a6aec59d1ab7185439a4d59860e0f7466bccd7067930c661884969aaf01ac2334cdf87ae337c1a14d55806a354e1d2808e9aa3035c03846df808a1b7a6a7c5710ad5353606c80709a9710e423d4641887201c4320811c9a9300dc038463780be18da630cc61046d351e02c820c9a8b01640184d4383ae094411b4d41855215d404a82708cf309e41518679046d34fe13c81d7049a08e269ec1b7020e050a69dc28f055534e611a82dc9a6f1bac3a586e90de615ec2ae85a10be534d6072809c9a670ad416e4d3189221492697c1cf05f52fd62398bf49a5b1074239843c9a5710742398c2d087a1b343a34d29897617b2693c4bb088134962bd85f49a4710ac30c4d218856110268fc0e70831347629e8d1b8e061c3268cc5730bd9345e26385149a2b12dc21584429a271b2c380853d0b4e10ea688c41d0d9610ea687c42b088d34362ee846e9a1710a42224d09898617ca683c429088534162ee813f05a1340e25c838f0955126626384989a031cbc2f14cff885612aa67ec5b70bfd33ee121856a99f3130c2ff4cf784860b7267ac1e1049133ce2bc85fc99e3020403f8562875b0ffc1d64cef98821b9c676c7310bc5158e296856299d7107c24d4ce98106038c0644ce7897212c264ac1c1192a0232672c0530135338e02a820c96b3036406680d716b1338619f8cdf98da01ba638c1b501e231c266ec5330ad1336e31d869905e1336601d833f19af31b40384cd58092026a669c08509d6138c064802303093346277843109551296252810e999f17542fe4ccd8922149a665c08d192a070a664c1ab058e04ba663c33906da12dc2214cc581a601041d48090998700e40374553820604142a8c5510aa61702660c4bf197f170c2f64723806a1c8a627c54d0c4601c210cc1d5189e303c10c4cbd8312070265dc1c118eb31d432f4cb987b21c1265bc5d509ce17fa65ac035075232ce0388cb19886023a657c03500e132b62b8856e9957191c60a4c8380ce320a654c285183d329e11b8c750cf5329601c807099470ad41714ca18b2e327e299856e993b120c2148618993714442024c9986060cf264bc0ff02853256315865c9917190c3164c758c4201c2637c3a9011d318e28881c28c17153430543c181ce0f0404d4c5d8e0a305262dc70518b51b7e21c811c8b0b1b7c2c2426b84d617b262bc1e5041d1cee06b873a980f301c312807698a30c0c19f4c4b8d7a1012622c5710bd91d0e37184948e7f1874038473d811a1ccc316431181ce0efc04e430f86220c3c2e0473b8b320f6c20347338c4201ba16ac6fb0a250b3616685b905a9184e03d861284230184108472b81be31ba302c3dd0c0901ce03180728e530364202472787b2312a391c07b18891c860cf8c8a8e2f01ac63a4715833e315a389c3d718b91c3e03d8c6280df0174037407580ba01d2038c05d00e101de02e807682f701f40bd421980c20862048c07b0121) (ReplayFast.packedGroup 6 0x14d429b4f4b89a639b27a4c5cb1d853d1e26186008daf1b5c22d4e6d8e5e1b9473684969d8714b476147418b8e1d026f6cded0a7d3a7674e8c2c9e8b11dc23c89289b2b36543964f4388461c224a1c943135933be23b8cee9a0f120c68348d591d20b9446a4f4186fa125279fc2e512e91c2615785cf0e1130162bd8f19180a157a79ecc3908093cee3718d629bdb1bc46f64d878a5a361a740ce811e512efe5df85e48cfb09e433e4ec58b963b1249ac2e512693ce62ef8bbf977e35f23a1c7430dfd3cde056869f09ad3cd617289989e670e0c7414f31855e17443844ed392820b944d04eb99d720b947694eb99d72247a797c5a3092d3cb60bc84969e5718d435a8e029e5314b42af4f2785ca24f21a2c34506313c961f984fe8e97102c3a54db59b6a1572791c0b70a0933be2e48cee8dd31b9c37487310de617842d0855e9e43031c14a8ccf09fe18026adcd5b0b3d3c7e1f9839c9e3b0fa41ce4f1b8af6357278cc57b0b9e17ca30dc5c70c363ba278bc3f307353c560eb86090cf608da789c2d91a093c162618eff8baa17fa24dc4951dfe126a5dcc3831e0a2ee2788c41f17713c3e1ff8ee49aeb107c6ba4f0d853e3572785c2e512553c2677c82dc9e0f021416f4f05892a3bfe0bc8efe9293172c2e489489e073c0c4c784c513053c0e26584c712ed34de1c18d369e030b7c17080871df13bfe2618e929dfb021404382e09df702dc27f4ef985760af40184219850e0862779c2e105be021c2dc8ef29def031c05b82aa9d273a4c2ff4ef5851a0922779cbe705c23bc614a85fc9ddf13fc776c3f90bf907be16e81ef0b81303608e8c0d03853bae186839a9dd315ec6ec4ee7870636926f8cdf117f13b962bd859a9c47388c38e4ee389a637626aecd5d0d213b86265847717f534de21184d31a6e125276fc4d30be53a0e2118e829c0b00c415d8e04859f0b3c6994edd809e0262765cecb1d473a8c42b49e9898e27a2466c1ff03fa233276dc1ff03fa234a4f8c4d3098e27c276cc91f1daf0ba442e4dab856a36aa4f6c4d313d93b562de82dc9c1f383c42d484585ce2112769c1fb11d13b462ec85c0920307e4480444780b201542234ecf83fe23d25eecbdd17f13b3615e82dc9abf357c6d34d8f9b1e1c1a41fc2e7107d3b2e172884185ce2102754cea905ce0ba448f4ec985ca20ea763c2e5127d3b161578de29d8707ec5e0494385ca250a754c2e5108d1b3e1908ea90d9e10ea760c17905c13afe01582489d7b05e415682e291eb07e447a4ebb921e0ba44264eb983fa235275bc2e710693ad6174884a9d670ba44244eb1899617ca42ac2e910a933f60c08cfd09593abe25485c0859f2f941674ead8bb23aae1a784649d531bc46d3484585ca21126c8c3151b213a9e23a847913d93a961728836907f0b9441f4ea385d22462750c05101353a7e23c88649d3b39ec3a34e9b853209c274cc4b50bd93a5e17388769d2b0b9c4424e938b720b7a748ca0308e627ca747c32117b13a3624484649d170c4c1f8839a9c5b38b42ff4e8988ea2242743c5b305b9389e71387b29d0b17642aa4e8389a612524f4c4cb13d13a0638687031b4d39fe24786189cfb0abc161474b88260322375ce5f098e1bac3a585f29ce339c44d44e519ca21d1a73dc73117f139e61688e77836e39d608381849ce70fd42cb4e7185ce22fa737c2e7117539b60bc82de9cd70b9c4594e698e36166a733c2e7114d399617388b69cc714b47104e6185ce22f272fc41f1b393976689872e98b7037c62d4e5b8a5a321272cc02104192fae5f585e09c270d3c7094e159c2a05d23a0c7410bc5395e26585149cab045c6964e538da21cdc5fc4e518e621a42727c8bf022e279a726c1b10191392e16c82cc9c930b9c4434ced8b9233b2723c5d30bfd39161ae85549c8704040924e4185ce1daa71bce370a1614445444e3f8ed638f617387a29c77171c2e589569c7311e423989809c6f2a1c2878b0a8e6703643994cc780b2331a665c0cf1995047e022811e8d5703643554db780f636da71ac0d50385337e06c8cde99a706e4669472b87b61caa302c0d90c0938ce2de82de9bfb15cc6fe4def807e37ba6d2c57b1b49368625c8da09b57170c6d542038072080a637c0d318dd32d60698cb48e4f03743934d8989763622701c3d51c0538060dc8e009be706e46b747f781ca1fda6c6c03d1be534ee25e8d8c8e4303ac69d470f80be1c822b2c0cd0e1d12960dc84a48783013c1e041ef8aca07ba718c3f9052a0322717c3ff0a2538b62dc82dc9c570a6417e4e29839e1492713c2e70efd389624585289c471cc42f042cf856a0b3a710c1fd0a7d387e24184409c3b174c2fe4e1b8912119a08fc439023d3866015801d041918ce31980030022335a039c0d700e5385e18183409c2b325c0bb4ce181ce027a039cce100e5384e2ea843109e21192708c0550249383e17382e91239383608b8d2a8e7b00d439e4e0b8a8636642ce4cd581c23352704c835107e0c8441b4e07885612b2702c5c1061e14de29b803097f7171c5fd4e03860a0e8c1c24be583ce2f9239ec0cd0e7938061f984a70a0537fe6ff8e01106207f441f4e0183f207ec42a4dff902e209c0ff88189bfb090c13747f784ba014c04c47e78fee1f9c23b87e08fef11e423a87f697f72fec2f9421183aa08426fdc49309fd))) (q (ReplayFast.packedGroup 6 0x612626cc4d0545304613e8c10996719840e24c81850e1c12631c45308f5313e18383dd067d30ee63a81c4985b360425d848d02ee14940b7844305b206ec085c10b028519e60eb824d0cf104be0cf8c3b025d307635286308447037463141e783ce0a4c1114bff861a3c5a5d3c3e707b6144a2c3c3e70b0d2e1602f806105912e0e2c084cf0be52dc609f817496d7131428a420f80b232041074b6788ee3a725b1c41d08ea394c21e4b5587e60e62379c52d0de21bcc7be853e968b15ec59bc2fd05323572595c059171127c61d98d1e902b11d4688407384f601ca3fac7010d96150c160843e8fdb31c41f58464802f1ac400b47d980ba30723ebc03701f2061c06a817d13e201c23e3c1ad089e2d1a3d1c3e319311e5e1eb845319311e561ee830706791d4607c819d02f91d361d38cb28e1f14340d18e348dab041c6f94641806e1902326c1a5026117de18182d388720ca210bc0e707d20ecc04d80210731085625b8e0682db068465d412d81ae01ba02dc1dd018202f428287d7025a2ebc0b687c708e237ac39689ef185a132c5fd828b0e9a1cdc37d86d30e5e1b2c2e4806900ca016c24787a3083a34b45ec8f870a26116c22c8425033e03741eb8c1f0c1a18847ca8f8e83b703543878037189d05b63e687d7025a2ebc23881dd1bd605b42658bfb0af2132c2e484710c9a01ac034848f0f2a15542958c850fd905b63eb812d175e11c424781dd1bd61cbc36587f4825b1ffc3eb80c1017a14143e681dd00d2019c096816302da1efc0ed82d30fb1076e0b1811108e22ffc40a8ba71a56085c1638f8082db3e2c0ee412d8fae030405e850503ba05b40b4847100d601a4033806500b620547c587510f7e123c3f881db042e1d44035806900ca016c16c87d90f2e04b410a82c7168a3e4c5b3421582560abc20e8e0d1a56046410a4217883a1734035806700ca116c36b8b2b16e21b541f280d50d9633645ec4215825a32ec5aa8b45025a17341638217042a30b42fb874501ba0f5c3928309182d076e59b8b6317062e145b58037022a076a0b6c7d708e20774033806502da06f47c587bf174e2ffe24787f085a70ad41694ba79f1a145237ac1dd08ee2eba22ac2e505ce1c8a0edc4550b9a132c28a86f70dea1b2c4f781db17b230b4181860b19911f5e3eb878d8f1a1f1a5b9c0d50c651f5e0ee80c1017a1414035806900ce2ffc5d785cd1b8e1efc23b8bb3174e2dcc22a8f950fae1e7a6e3c7cd03ba376c2e6806b00d2019c23b8bb3174e2dcc22a8f9505ce01a40338dc70ec92ffe0ee84cb175f379c3d2442581ee109422d4ba186fa15a23e6cba103ba37742ec87cd08ee379a3e6c5d317421e345ff80c10bb202f42e98505175e37740ee87d70b8a178c3a087370df616dc7258e7f0f99392e247806900ce2e9c1638b729c83159c1cd4bff8bb2174c5d78ba103ba37743c68e411bce17142f1864d883a1cbc39687370d9627bc36986fb1a5a2f645ff8dd908b2144c28a8117060606841f280dd0382193419f47d780d2019c72547cd8f9a38bc3eb4baf974207742e98baf09961e36173878c8feb1fd469681170f192ebe2ec8de717412e963eb83ff0f992e8e20e84589743174c6ee81dd0bb21e9423b80c1017a14143e384cb174201a40358ba300ce2dc43a08baf058e0b643cf4ba183ba17643d287c70996030405e85051bba11dc0348f97174e2fec1f2806900ca2d141b9836d174a2e847cdc0d919b13e5e2e285db0f3e3e5420e84551f2e1e8a7ccc57917f53e5e033848f16e53e563a082c71b2b36546f54f93822e046465dc0d519753e460b182fa9f1f335c5a24f8d8dee1b2c69681170f093e2e40a84cb0ffd3e26033806500460064092816e9f0f11e46174f85824a05ca7c1c5d500d6019c2188f829ba7120c6e94f8389e211ba711ce230b393e060358069172a115c5ce4f7f856a33da7becf2903e608d41374d1197f234443974f7b853237f27bcccfb1eef090c76a4cfb8ae633ea6f7c5db0aa9201622587e70fe211cc40246ab87ae1aaa6f0c0d11bdd36862b88da09a4312dc6904d77897635da306c05f0c190f2e02f8de087930f2c2f583c89eeb067c5a34cd7807601c238ac06f000e086a002c6ab0a9a1c54009800519ad3dce0268bf69ee30aa415380c89edf0bf41548ef29edb1c042a14f6b8ba63da62ca85fc9ab7356c2f04f678e6a1854715859e9ecb15e42cd4f6381e230aa7b0c5fd052a1054170810d03093d7e1488d689ebb254417388689c5312347144b8b9a66096c17e4b4f816a02dc2cb49fd810a022425849f18caa187a4f5c9f113d627f239ecb4f17161cf41138b9a9eb7137c2924b8981122e227acc3ed0a0931be0208c6e97130c34018400f8262003c3824b4781ee04c22acc55904710c5618a839896730e2c1e342b9968e2ce45c48b86856f0adc15c431180a60c42686c1bb02e92d1e6868b4685730ae401849eb899627aa686c22b044a2cfa5b0c4c31ca11cf65a7873d16c12d1e5c78b89168d18ce03186328283050468649bf8b8e26fa7abc1b50a0939467288dd89eab0a341554f5384aa1cf27a8c52d0ab934e669c8f289cd31c047344f4f85ca259a36bc5cd0dae17ca4dfc5cd0b9e26fa778c6b50d7d30c62e684d3084630c42f94c77882231da20acef105b9103620a840d01913d3623b89d48a6f) (q (ReplayFast.packedGroup 6 0x26c449084710222005c0b78af511d617a44d9813d02da24a408b82c9110a07f451f42c98a1211e444281fd105905b6238811102de04f41578af50232045c21c8067024e16cc164850908f222147b6868f02da173c4618e131cee0b7a0b6c5af0b5a16c40b642c9822e11c4088816f0592182c45642c988e204440b7813d055e2bd408c811700ce049c2d785ad0b62172c0f5816d8592084c17e816d04160d3c74289fd1ee126ce4d8892111d6045c21c88210fda2b842e581fd1ac126c60888471002e0b640bb492191d6045c00b8863022211c408b816f0c1624820b6ca1d14ea05b454949298a4a13a623185e90a4a14a41f684e892433a7c43648eb88e2044400b816f00ce05dc2d685c30b6224a44ea89b313c231cc16c8af5136204f423285c311d626d40fe89b90b5a16cc17e8c690bfa26ec34882e50e5e248416e8701048635f44db4c738b8625a409f894693c311c4088801702de24a44ea89b300ce16bc2d685b30b8616c41628af513c225a44b9813d08ca130c76789751ca215e46394ecf85fa170c4b688db0b5a13e42fe8f711faa31a24f0c4710222005c0b7892913aa26cc2e189e113b2170c47b89e303fa04f457a80670b6216b42388465058a16bc2d982fd18d231ce16e81e71d0931a61fc82911ee231cc1058a9b0a2229d24f0c2af08e2044400b816f13aa049c2e585e10e6a1cb430a868d13c20b2253eca7d0b863f5c4654a7d8b863b3a4f0c2e705fa084c14c85af0b5a170c2aa85790b3a22224d9c067024e16bc2d685c30b621fac4f089d312d604f409f846513660abc2e581eb0592084c74282fd07f23c2a4eac92908e2044400b816f00ce170c4ea8c69027a2bd453e896b06a20bf4785cf711e1531a62e189d314fb0d7471b49d588e2044400b816f02ee170c0dd8463009a0b6469e81431c3221fc53a818714e124a62388111002e05bc03385e90a4a06ec4ea85c312d21f942f485290a4a0fb4172892914f33dc417e49d588e2044400b816f0c172bd42f4852508c614a41f681bb09d3105c30584e88fc70354038460b8b5e0bf463482911d09005e00b84390c1611c42f485ad0b620d941b88377159e2bb429481530a2229942358f75033e25e432581170cbe088a305c3711501005e23885ad0b62005c02687e314fa054c30547e39fb2005c7e985110fc6054c1bb8ad48fc7013423885ad0b62182e1b2846a809b170c47889d503fa25a200bcfd9002e0134548815314ba3dd4328869b06ee11ec2888a9a809b013410681d306ee0d941b8860b02a62b3c56a8ad10a220f5c23d8c990fbf1a9c36c460b88e216b42e185b108d61f7c3f189d30a222bb457b8a69008a0c0c07b860b1e5d005e53e8a7502a60ddc0268a5b150a083402f80f703a6078453c807f06ca2a0c1b88a81008a1e5c18180169fb311c42f483770a513f5e0fe892c9fab07ec4874fd38b86277447981fd12d53f462bc8cfa9f9f31b43ca4c09981214f27e6c28904f62b327e5c1d51f8f09ec10d4e3788e238dc7e38a849f931a9c34e4fc78a1a14445834fc5876e0ce27e1c3bf19c9221644288b49f830d5c5144fbf83562d1a7b4c357159d335e06c8cd695c32b844bd47ed9302170c4ec8117113111a62348aeb0b5a16c43f680c88fcf1f9c3ff44698b5a16c40da81b308d113a657585e90a4a14a4274840e910b170c442847911512bd62d98f0695d716b42d8806700d611aa570c117112528fe46f8117104927f61fc8464882f17a420b81cd839a14a2319c17314660bd45738acb0356035c319464f8b5a06d432780c71ed21412327c1b513fa1f8407b85ad18e203241e983f907e617f427e84930c9e06ac09886510a9a1ac464c879515d62bfc35583711459193e5718ae1060e1e5435486b51c060e1456e83a1074a339451f45f7808a17da14bc5b10b5a049c2358afb15060a5c5a381ab15bd0a5e325854d0c460a5c06580e91a9228aa14bc1b513fa03dc3f082970c9e3ef24fec5e90b6202ec4fe84fe8c9f06d40648c7107a60fe41f98af715be2bd40408afd0b86017c0d5828b183e100c4ef89f6852f06d42d680c704ee14142f78adf0bfa06ac14b81311556193c163869905e53ef62e1889112f2045c4e947e18b861f843b681170f493eee229844f15f53ee61a78e849f6f15cc7dac5330ad53a4e0da81b11d253ece16d84a503dd3ec60808df29f5f0a643794d019a2634027d6c23f05c53eae2c48db89ebf0fe47af4fa98baa13ec2ff4fa787f20fcc66e4fa583720b7a7d1c43106292c9e02e805f00c62c9a5d4c3d707b62ea27d0c05d01ae09e40564f9f83be338a7cec4290bbb177409f846a9f2f131c6ec4f958b9213145ef4c0d81ee067c6064f93896a06123a1c41f0a5a0c8429e83830e853e3e02b84409af7108c6bd4f8d8af6157a757ceaf05c53e2e2b9824305c20b742de810d1be615ba7c0c101020a12b270fc4291c3d3d8e04382951ec53df61c583189e5f114c7ba4e9d819a01ba73fc1a101ba18f2729c4c713de1b8c79785f2947312fc2244a37947229bc0c98a36947306340c38a389c9706ec1ce839b09be00b40a148d3920a239c0ff88d29c6b07e40fd899e924b38d44a781f9124938d60fe81fb1215383601a808c9c0f03ec0984cbf897632fa6edc0fb02f9371e1f984a71b7534ae1f98dba9a3f067c65d4d118926) (ReplayFast.packedGroup 6 0x39d609d82b505a1399e190853c9c6f399c4c74d6781120fcc6b34de58bb60b426e4c1b91e4936d62db85bf05a135ce2118f4a9ad711d47474d458ae63edc13785791b3533b62b982430add32e64f585f299470f640d78704994304040c243cb81b60f2a630c0dd197129ce1e4857517ae12e41e844db8a1e136a4ebc03b13ad28fe01c822b049a075c630806e8cd30a345394205844e075401c89d7040a19a4312421d843a18de01c8a3e879709fc60f401187ae067c22983cb002218da1e5c19f08a60f2a628c3d718a1327e0d081c498e7068c6b54c0f81e6303a634c0090fc514060d1850098b70f6c1458c1e985708a40964c0f852230aa4dac61d13691566142855887970f2c19e4aeb8ca21ac41a14ae197a204ca56cc44d0f46136c34f86ac94f3115c1a14a7384b60aaa337c0d90fb108861ea8305070d04d616382210cde04d2532c59918b528fe607806e946f19846e4450187b21402007c6c10d7a192c00749fd80ca03ac06449e1834209f438249db80fe0a0c60f421f981e087a187c30f1a89276601c89d781b201ba4eac1cb0191274e211849493932a7452e8a97136e292a4ddca29125228b24dcc0f70c1926de2298016936b316438949b380b20ce24d8c0cd1ae524de02781249253014c2e1830d1f891e7600b860b8b86182c3ce847308ee25ca3cec60b0f3a3f4a305c60b1fa611d450181fd1205182e2e1847308ee182a3fcc453089a29b23f5ca6715f2294c7dd80168f3b11d44cb46378c6e0f2c24fc013067907260e48524876b0ed424f8d2a8ec710a4768475b8ec60b9c3ad47638f3a1d8a3f2c7e508ea11e43fc47e58fca11dc3f5492199da1be2480c3ff0a3123ae20e847508791e76174879c8eb70b943ad4495870636d424a48dd8ae6327a2b6cca10ad92216043808519451fb60c481c28fc310c4259468f8af63c320c1c183047e3c220c1c03103063c02327c2431bfa193613980e5013518ce16d85c088ab2b041ab8ac2852f0c846d3404d809a25ca0b6c0f7035a04c2026c32112c9005e22a868f002e11c408885ad0b8616c4026829702e6298c0b680e906ee0d9421c8ad508d62b444e9850b0c9e2b6222ac47115d61f8214bc01705ea1a3c2e1829711ba22144b44297809a11c42d685b1052e11541a5846a88ab1a3c22a8fbd08f21fb222ac5c312410a5e00b85b308aa0a5c0d882de88ab237400b816506ba0da422a86510a9a1ac43118633145210e44944633806e01c405280d715863264560445586d22374026893712510a5e46e801702ca01342d685b30b8618cc01b846900e21874323829706ae24dc22a89d919d219343e38fbf1bca10544ed464d8b8623c453082290a9e297a14bc03708d201c430e86470d4e0134326829711d6299a14bc68f002e06f423887c71f7e072c14b864f15cd1936026868f002e2bdc534879501ee37d43268aff160e29cc2538bc888ab013434785e90bce0f4449b890108aa290a49bc43914ca3efc56e49018b86274c4e483ff13ad18ce2f485c30bce28bc3198a13120228a41e8843907522722480ca2f009a285c347835714563ef434780170a1628cc0e5864e8c6728bc0268a170d1e005c238811101c633a413b890106ae28ac1eb864f1f7a142c3194901945e1a3c2d685b30b8628a421c89d30a1628cc20a850491bb11c402685b10b5a31ea234c0d901ae2b1a10ec1d5044e0872026c0170396053c0a68a25006e06cc03384710b8611a456a80d900e2188c34988dd063610e423d850b15b20dec23183f70fca01340648a91126e082a46ec017029e0534512803708d22b5406c80710c3a1a9c4804469802e053c234843911b911a600b81cb029e11c42e1892915ea11a449b820b152229f446d8fd512d924de15382f89253170c4b4892185ce21fa480cf6915a223ae1eb834291bb0da4567468f839e005a305c9e303fa23da274c8b703fa20ba0b6c17306e22b3a00bc471022217a400b816f00ce05b4347860b0a4a06ec57a84e908e217a4294852507da25ec46e81fb14f22442305c16d11d611c4088801702de182c09f88859c7225e2305c8eb02da1a3c49084710222005c0b780670b5a16c457a860b06ba24044428e389203019c2d685b112f2221609e846507da29e2305c8eb02da1a3c490888508e2044400b816f15ea23ac0b6868f124210e403385ad0b62182c23c8979129a04f423285cb1322179c6af89931f4e29e2305c16d002e23ac347892103e610e44cb88e71202089c115860b125226a2305c5e7158e2abc0f3860b04e524a628880d907fa2a0c6528c6d068524864668479133e239c0fd891c919b237c4c881fb12291a3e4758439022211c400b817705b21a3c1058a1d14ea2a5401b80d506ae0da40388a97153618741eb86a706851a3e2388111002e05bc03385e915ea1a3c294852507da06ec53c468f802e05b44758439110a23343478997132225342e58d608d1f11c4088816f15ea10e403385ad0b6211e471c813d08ca1a3c51b8e7509de29e2347c8e71202248454a867100a2083456081df0d1d24864738053032a29d4338820d14f6077c1148a769203286c514851106d228ba466c85308f2216a442c16d08e2044400b816f11d60d744428af500ce3ef409e834b14f1221671b84631c711a3e1148aa88c1716cc12e82dc85932334480893682db)))) (q (q (ReplayFast.packedGroup 6 0x271a4f8c9eb1401275609081230061269e77e8be68b0306742c049a58bb22df23ebc19d0fad268e1f18a788023037400849938b9a3ac23b1c5c30ec5262603f8fa092fb073c616496f81863c824b0c3dd1ba908861d182208467123c1194951897a2cc2490c3d7193124660668cae91c700d474e4857890a3e7220bc491082d20561f489f08f4711343d14751830e1d423f6c4b719fd1f860738fc28f6b01947b947b389722ce23d8c4bd18ed1ebe27b8cfc8e83038c6724619894e37222fdc05517ed160606787ec89d706947034425849e38321cfc4a7179d0e2614a856719e90cde19084791a010bae72e85e4823713ac4c9833712fa046c23b89a4823713ac4c9833712fa046c4d384cb134a1d041c4895105de268c5fd85cd0bbe1cdc37d85810b060e7c3d787b317ba145420187051d46092c47182eb032a123c5b1896e8713268c08d89a7134a13ac4c9833712fa132c5fd85cd0bbe1cdc37d85810b061d043d787b3058a2f7428a84031fb6336a08dc9a5073e046c2d8838917d625821c4c4eb1326268c1ff8388873f0cdc4be85c909d6264c23b89890bbe1cbc39b86e50df631045b5818b10ad0e2e49085128237046c19b897d0b9213ac4c984771346177c39a87370c2a1bec28984c3071225847b2838a871313ac4c989a3066e25f423b85c90bbe1cdc37d851309861cd430a8e9f0af2180208dc389066e25f42e484eb132611dc2ef87370df6046c28a84c31c8d046e2758993066e25f423b89a30b92177c39786cb091e25bc5ec841d1802011439686d30806143c22d8425033e065408d438987120cdc4be85c909d6264c23b89a3073e25841ff85df0e6e1bec7a38512873f0cdc4be85c909d6264c23b85df0e5e1cdc37286fb0c3225bc20e8c01073e26245b58c41030e215a1cfc38909723f842d685fc871717ec2d68bea871315e42e9833712fa1724275899308ee268c2ff8e2309861f8471543378f621ed419b8471071225bc21489a5073e0e2c2ea8eff09f613c427c8b7d0b2a39dc06481cb1edd0e7e1c4896f066e11c421489a5199e0e2e40a8eac87133d9c19bc33710ad0d462bc8e9e866f0cdc4d385d50f621ed475185ff1f5213c427c8f711ec2275417e43378bb20cdc4c4843106a20e2a19bc4eb1326131c1a889a3066e16042c184eb1326112c3d787b3134a2f6c28985150e8239fc244834f0d620d0c5d943518bde20544d243378bde13ac4c989a5102a0e244b08337098e0d444c4438b89123aaa1c4c5c70bde205427589930bbe1cd4396861513de0ba47cb8919131210c425c838909560e2c2ba89a30f621ed42cd83fb03060cd404b839e97b739ec37c47e1837a2f6c6f543518bb210c474683a11d461ec43da83511d161f840c08f7105f210c42ec834f08ca055c2374beb89723f824cdcc4103162daa40ac4c3134e171c1184337934613ac4c989a707fe2f72118c4eb0462112c27e8993134e1ebc3d989a3134a11dc5b38deb17f61cb439b85810b061b4c37d88e3091e25bc20e88151f0e0cdc28948e389d6264c23b8deb0e6e1bec28984eb132611dc6f5872d0da62fec2c1858116ce1ebc3d983ff12c2348c4b7841d102a3e1c19bc4591cfe1ac4628423382460cdc2224231933625f44d188e3046225bc2758993134e32744b083ff17c215e4275834f0bb210a4241846b0376170c3d887b50466140c73b80c71b8607a47198e848467170c68a8d2101fe0cdc1978e04846313ac4c989a3134e2fac1fe84030f5e1ecc7b389a50e822fec5fc85830b321cbc39a87370d96344c33a86fb063e0c9428a81a110ae307c0ca8621087a01c421082310466075460b4f6789d63d9c4c94beb89d6264c5f58f6788f226925f5c4eb13262f744d244eb89d626925f4c32f088113ae7b384c30f621ed47f389a709ce138c27684eb12fa26242e4842317d6178439786e5092e05e47b882e105fa08ec5f44beb9fce269c7b384e31312139c4be84230b92130c779817917d6125a2cbc3f90b2d3f9e0e789a30d22215c17489191ece130c72887350c2a15e43d887b51c560bf42cf82a707f638944b78fe7131213842728f709fcf1cbc372841f1cda125c2df85b30b7216f415a818f03d22d8c2aa834f12f9389625d8e249fcb0d3c2ec842908c93d9e0e78db312a23f940e789a513463d9c6c24fe5839e3f8e1fd8ccc9fc3215c17485ed0aea2462475c6cb11d538a625d8e289fbf12ec61b4fdd892230da7edc1a303421d027ecc1f903f62672734c57b1cd2369a7ebc4bf08813f5637286f7032a14527ddc5cb1ab53ede7dd85fe8c0713c42ff45178af2166428b86029e730b647db4c1d80820ca460e808e8beb14ac2d085f50ad51c7e23b8f388bf31c7c2fc400587ae00127e9c19f03853f162e98fbd89d6164c2fd4fbb85f60be47af85fc9f6f0ad4682439f87a212e41cf83c89f4f15ec7944f9980b208227c9c3e30a1a113419e87df08f50296354861f067a02940384f6988da0dec1f483989e5f03e43204f25850e089c3374f0d818a02cc20c4f0b820206c60d881849da3038c6ebc04f013531ee173898296fb122463d4b7b9f321552504c9eb14112de62b88dd6966316b45e34b2d965a2de4598822716f92de61158225165d2cb65bd8b2d04522de2767c573048609ca74fc3ff0b353a3e7c985ec9b531c043438da90a7d) (q (ReplayFast.packedGroup 6 0x3eda3a1c0191acd14de00c8536861f0064187473d80322caa398c019181d060e00c81828e1300647b146f980323c2237bc0191ee11bd600c8f5e8d9300645c4440d8032103215bc019056d185e00c874a8bc7006477c44e780323c0222cc019184510be00c8d68881f0064674438b803231c2198c0191911032600c80c885e700642074031803200c2134c019085d08c66cc8e9e83bb366c17e418b8b4e399a0b1c321066e16842d18d8f0a79030626280c117e22fd4364818b1e7503060c78fd51ac502fe30a8faf0b3902f61c18d1c8163174c3d4406984863b5467640678b123de2032c4b91889016e00c8083126e00c4217804386623f5a013c7090e8d00961818328803300643c9801905ce1d4a011c5bf14f100661188019004e12dc6e68f830f1a009416c8ddd09721f340ee87cf175e178c39b86fb004638fc2f1872f0d961074696843b00860b9c3b383210eed010e0ca875e804f08c46e687cd018202f42ff875709fd009611887cd004a374c033848916f900961188ddd00b637143e681dd0f9e1bd42f187370df60bec0de802399f2145200cc23103ba01a40328019004a008c2e180430f9a08346e98d5700b60a642478dc50bda37dc2fe824b04d215e401382e71bce1cf423b878480d711dc7ca4043804608c43e68dd304621f3401180c1017a016c24780431a2a372a021c05b05b21f340ad82fd0bfa0a642bc802705ce1e143c187cf1c45009e3df89491c461ee2011c02705b2008a013c06900ce0b34011c2310eca02c40de80230f1a07743e6805b0bfe130c013804300d61ffc3e78c2e816308c40ee802305f61d943e6805b19f20b643c6802700861e7c035cddf1c7a179439686d30b92036420e861708b20f5c66c40438f0a1dac3b685c90bca107472e872f0e5a1b2c3698d2d08b600dc68f4027804e1e141c5876c804f144c37b86f90d961cc42f287f10ffe39543df402389ce1dc4118874303ba02fc058802700321df416c816305e6008c06e806b05fa010c1558575067118361128a1e80d701ac034806700ca17b45138a15143e285c51581ab050e0b1c07b83d70e9e1832021c0bf016201a403282ab049615d41348ba50086067c3d28b191bf22c42021c06700ca2c5c5908b25161e010c0d08c948f4b01940cf82c716362d4459d8b13008e3252179c2d903ba02fc058806900ce01941798b1f165e286c59685ed16661e94155477d85f61dc63b282310e8606f40b4877d03ba01a4033806500b61dc45918b3f144a139c15c85ed169637dc3d2c2c70aea2e923a1c2310eca1e3403380651f12139c5be8b3d05ea1d0a3cfc2e70f491e3640287e68efb0bcc0b4806506e62d32179c065166a0dcc7c440238eca08c406080bd0efa14140de802300323e2409282f2837f06fc30642f380d20194179837316810bce2f7837300ce019458e8b29033e03dc5a98287058e332464882f28efb1d9411887cd0bfe016a3b2c2311b9a1d5e05e80231f0606142ea806b00ce0b7c2df848908d51d0e5a18b4884631d0c11844e780320094106423184621d9411884e70e870b6475144e785ce1e7a118c49104621df43ab84e3039e1ec46d88111017e02c417e8df709ce334c17044e78f1a17f42bc829909ce090c12f8cbf101e1fbc3f887dd10061d0c40447ef8b961784711872f0fde23ac3fe480f9022378c407478d817a008c2dc85ad05ba0b7c12f8e8e84631244118877d89861d5e7148e9c8463073c7558e291bba361439689ef0f1a08c43c182e70f7108c62e585f31e3215e43ab8eb104611d5e17382e50efa3e2c3ab4eb185fa3de46fb4eab89223a72751c49100ce01940e781749d3b008c00c81251b61343e25b8d0e9d1b0f5c19e4e8589260e6273dc49302f92d0e0348065045608945a14dcd8f9a01ac033805b0912373470d40a1814201c230bc4750c2d39763e78f869c9b068c0e14de38b96388a6abc06900ca0ae248bc41d1bc5139e2738d5690ab091c171483f907e215448b410f8856043a720c84305ce246a499cefd1f6d1f3e2e485cb0f9d15762ae859a92573d144998475125538ce48a8479121d23361d2856485930b244664891913a224426988ae95c302147264a059e0628144c249a3835a115c57089a295d72bac0984c738a1e31ca718c3e5068527062e489c098730f541d2840518720242706c48b09761122613c30300c60f946134e0788723e4a702c9d508891c7e2e4871e9bab170421a8433006123ee23a847911f5354e01e818d1aa537261ed8599081109362f0872f0e16388c126855e87870f0c6724d2399da0fd467d4a0780a208324efc9df140e27dc23989e69a03090c6474cff87ea390267ec0871c61336e22784ea98e70f5406e8c73189528164cc84d312f127b64f68a0498ef14e429d89d48abb0e8c2ae4a6587b62992635c3e519b130b622987948f670cb43d94c0197a213aa5fcc07f04f2307a5fbc96118d61e525f5c48f1a452f9e1ff859e96d7122409f817116d6040c6824bdb88f22fc25ecc58919b92f3e457847911192cc60698b3097670fd41cc4b7186d62dc25bec019004601947c24b6b827e05c45b8804b02492d8e5b1865e862b11b418a846a96c7192c2754b31874a2cc259cc4291a4d2cc61ea861285070a1c1418b8c94f316e42354a0185ce22e24e0c5cb0b8e27024e3c9bf0ba2) (ReplayFast.packedGroup 6 0xb823acc5c70d221cdc37d872d0d1a1cd430a87a9119620cc15782e7170a1d645a488429197244c2638e2f10211ea624786910e5e1c0469087a906360aec6d38ecb048e0b72462cbaf10790cde1d7833711aa1a44467872f118a0b9446c88df02c6236a19bc3af066e3b4c4658f3f1e9e058c79a48cb9276249c0b18930866f0ebc19b88ca969b0a7c5f343378d221cbc38085c7169a2c4422c8baf066e2e9a465cb4d17d90ebe1d78816918b1c0446488c51196062e190818a875f0ebc423c84705ca3b5a5d2c3211ac1211e5d28846875f043c1d74c9b8642150a1d7cb4d039e0eba5a6c6910e5e1c0441f82e5092f364c1748b110642212a1d7c6910e5e1b2c3808bed1622124422c82e7174e0ebc6b584b51eb6244222ccdff1c12150a1d7c6910e5e1b9435c82e7174e30fc190841f169a063c0cc8497075e130c7f1444986d6057c224410f9c5213cc1f681cf09763bf417e80f31012116417082dd021e110e15d8442916f22dc17389a0992b220400c4c3981a630e25d0c5791741121621484850ead31ee63d889a96d70b640e78b6a992313c45fe4c8985b234ba3a5c5d70e9531f66f48f0e98ef178c7d64b45839e2d12570cae112a531c6173886098c30ba44854c3f92260ba44284c2f85ce20a2609cc1311bd308e173881c98270b9c4124c0f85d2214a5face93081d2fa65d7885283df175477f8ccf09e207ba588cb111d75180e2e2860312912f362bc8e1c976320f41728852975f0ba41738914975b3a5c08d4bab90960b9441a4ba785d20b9c4864ba585ce247a5c4c64f00a63b3a5bec1b9019123f62e48d94910302cc77d46e18dc235f22c8c83d107601ac41c458f8b22163c06448278ee217fa132c05104c9207e4138825103e058c40e487f91fa21fc211888096ef33cc74f46cf883a11cc3674b5f854e0bd4179c2f30a51240e74889e291fb107c20e888e8a2b06f47a385148f9b1f3448188fd08e623da5aec8ad111611cc44c49ff907a20e45da883a900f10345e648018c9e013c76744cf974e133c5fd4577877a15da2dacd0d1c290c662db85b506311936326826e8fe730fc4ff47e58fca1fcc4038473100128260d68b7693e30e3465649eb93d628244f884c513f12d6e237814b08c91d8e2ec85370aa90a3e14781e88e2b14cc3b146818cde1f640668b5e84a32e1c5ab8251171919b606b827b05461a04310866d0e292d4e1d489b096a303540e24947928e25340b18944969b1c04365853d1697169c21f47f588f214620c5c18b0fe92d261ff8e9f120238bc2cf8ba704fe068c6094b43810e020c1394969884e0a166788f510ac60a1478a48fb91f625a423b896a8e9f3c1c11f874e968315d430b83c6967b100c31a423f857608fc16e40bd864202f23b8c4fb0ee1224e4bd82e711251e7e3cf88b08e9b03343a6416388f2058a59dc0d31aa52ce606f8dc8938f17244e34425819a109226dc3d909b52cae06e8b2a800b035400247a99af21ea259ac0391e49003e02f800e947f09e451f4a6584fe2992599c0c31ec11d36020874c93c3036c4f04b2f8346318226dc1a309b52b661f18ad8843b089c10e464f8ae6193a596c3f31c952cae1eb8c9a965308a403941839dfa060a592cefd0df12c8e6b2811a9007200c23c847710fd14d634887930e69137e7ed83ca88672fc468b8c931ae90d2629a8349065a10cc7be4487890e137a590c36b12f909961328d34963f120c7f24b1d82b214a226fc43109be3ab23d8c1cf0f610f4625c857507a2025c0c14b1b883627ea58cce3305d2213423c8852962f253423c894696270b9c40f4b1185ce3a92587c1cf02ed23ee23c847512f120ce17388fb1065225e173889695c30b9c43549fb89123ab24dec5c90b9626f24f4cc6d189d27762418d0a84d309a4221c48f0886123c5f4874e8ffb27a43fe44af8302277425785bf1f4927760c084b0827b0d3c24489dd0b7e04f47d28e1a8f9f3a9c3e7481793f6205c172881893f70b9c4fd4a79903227ee17488c493db04f44d249dd8bb20d3c63e49d580aa00c2499c48f1a4123ee1728eb28fff1ffc13748f38af23e5a478c575198107be0dc81ee91d7121421484bf00861d3c68348e185ce206a408ce4110220ba442c48cf919e0b94470488391c20b9c413485782ba3e420e4cfbd039120461728e40901f258c08d83831315202606180b305552016173882a8f9b23ec3e6413b82760b32401ce8911051ffe75082708f53123c68a87a91a411ff64f689fa89e712347ef4141886213cc0a047f181663c8a3f7c5c3085617023f3c4ab0bd217023eec18105bd1f3e7a689dc8f9b23c423b88f28f7f09bc50382708f733e3c22141cd856a39e46e141c98922072417981cc89cb12d4294852509ca0bca3d4c32f0e9d16562ca859301911e961a788568f3f0b9c08d448189022ce23c9c57b017d16362c5858d01911e3613881e5140d13b607182fc839313b40e447858baa180a3c1c5d705b21d2a370c6ff0dc23ca20e6c1cd01911df62f582748eef07cc6cb477189f203223b6c76d0ee20e941d18b5a8ee32eac1d48b5c8edb2d7c5d883a717591dae27686f6894b3bbc2ff41ef894a061415e81ee89c7138c7234019803233f23b3c01915c11d9600c8dd48ebf00644994757803238123a9c01918ed17ee00c85fa8e9f00644ea474b8032))) (q (ReplayFast.packedGroup 6 0x17846ad87350e6e0a6430a86fb05fa3a7c0de85d30a2d07d6296824b0b9636146af8bc10e5e1cd418d81f50e1618543d487a112ba174c72385fd0af2164c711859b1e520a841fe867d088a24cc0cd84fe8f53361439a86150e5e1c2c2968bcd0ab91d7e033811b132a254c42c85cb0bc2357c397873706361b9437d844512fe11dc4cd89331315111677e85d51dfe10a47d48ccf09061d7c1fc84450dee30d23d2c7a5128e172c6c2872f0e16174c7b58e470bfa0fe42bc8e231e520a6411a82fd17ea09b23d2c81712c5145628a82e7115221d443388b308b311646c2476b8ba62dda35cc71b16ed193e0b482fc8a2b26744c8894f12be0ffc2e58d851ab61cd439b82990c2a1bec74f8579199e0bf44bd84770a29169609c801b092f319c77e8fc50ed6391a09cc01b02720cde44287828273006c09c833705ca20cc17388111b0a20f441a84598e6a174c30a8b76866f29e422c881105d20a7c4258849066e214a22cc90b1236245448685cb1b0a0ffc39a87371ab6185437d82991d3e0bf42bc8515199e11dc48843ad922a244467789128273006c0588138866f0ffc7dd433183960bf209cc4e31de6319c4048185005600740168ef5164904a623a8916821f060417040fd8bca1cd439b86150df62d2200dc10f003604a407e83ad027239940fe82e7115e22f438f852d11362f042e587a510dd04e609c83371cc9043e198801b025203f408783ad03fa0b9c45e852d0b4a2f0408885c91b02226a087c331025203f408783ad85ce20ba087c1fd02720b9c44683211ac2172c0e78db310dd006e0948331003603f4087845902720cde173888d02c622ba00dc01b021d0cc60948e6501f904a609486910e6a1854397870101fa043c19883ad05ce207443c8e63066d0eb607e8129021e0cc434883ad0e6a18541738459052e125c6098f0f1051125e17386910e6e1bec39a86150e5e1c040fe8e630a8636a43bd877f11560c6c0888b4913ba11dc44a44598c9e2e2440080211a1e109c2dd8232884f33b46918398875b1a4439a86150e5e1c04173881f03fa35f42a183ad064221e419bc33710ed0eb6443833711110cc634887350c2a0b9c454887511661ea47bd8be6852f171c4158e5b1171062e380818a8253073c08781290b8638a42798d2905fa0a9c12f833105c104a609486910e5e1c0407e810f052e308c0fe8d7d00363a5a14bc1290d221cbc38080fd021e0b9c00d8297168a0c76443882906420ace0fe8f6c825303f4087801b05ce22c45a288b281fb11644d0896711d2043c42e84971332058c4ba824b0fde046c4d580fd05b20ad46e18d0502f2260c2e48cef0bb6357c4c782d1063634840a58d0e81fb0ffc296816312ea1f1471d89570bc2357c5e08d5b0e5e1cd418d831d064607d415086b90e16185474f89330afa263c1c18563075a0a1433e81990322109c159812901f91fbe7bf8dfd1c760a644d583ff1ab5125e22c810f092e046c4b389a1039e36cc71d8d5f06360c844ba8d891c1a16fc216874e8ec7170c3b144978f9637f43278b891d9e008402487ee852f22e414b888888b3116424b810e8f6f16cc67b44978d221cb44f787350c2a1cbc38587010b8e092c24b88c51276046c6be87b711b21e844ae896303ea186c7d38f1b170623523dbc7010236369c6be8047063614b4385831d1196265449987b702361c2c372880f131625a46ce493b918a125c49d86910e6a185419b896292771a4439689ef0e6a18546fe8b8910020a6468788cf17ce262c498cf97124f15e47bc48cf84861a4439a86151a8a2652462c4970d221cdc37d87350c2a1cbc38587010496231408d8d7d119e23643d0895912ba258c0fa8479099e186c7d38f1b11ab1344150867c919f0a5c40b8f0f12d5231634887350c2a090c46282430d221cd430a8d45102f26540b18970892f205c2e18763092e046a465c57b0ab9125e348872f0e02369c18d8481168a25fc2458d891a4216fc24b48178d221cbc380801b02362d144b1829712e1006e3278b891d9e006c0108049102d23166a28962902f37f43f7c2a7039e12442728f6900d1116622c895e8f5322a44598f0f1161116622c8991021e1a4439a8615133a3c3c5f38f7b02351d8e2b98d2888b3043c34887350c2a26745a2811b066f090c6a2410f821e3aa40878ed882730b9c43e410f907e04e419b810f102e07f417286910e5e1c042e38bc11b52150c29582e7056a36ac088831b1072343c6b9883a875f044418d8e0c821f0cdc09c883f021e0ebc22c44979ae6262a22cc6910e5e1c042e38817181e0ba40fd8d7f1782046c15a8dc30a56176c3f7871502f22144677884e875f04e441f8337021e1a4439787010b8e0ba440c8dff1b262f0418d85a70902362442785bf08563d2c428410f821e0ad448689150d221cdc37d8f131222132c23b8e2f12350cde09c883f0d221cbc3808817066e0b941738458866f1a4439783af121a243c418833702c62eba1d7c701092d0cde348872f0d9624344878d6b16d6244209cc817108e0ebc09c82e51d6a1a4417287350c2a303c5a68810827304e475b890c82730ebc19b8139107d1d660fe891a827323143ad86910e5a27bc397875908e211dc3d4813903fa36a47b682e702220c6c68588388273244c4888f97085226941a78579046604e473b876303ce) (q (ReplayFast.packedGroup 6 0xabc45c831d115604544508119110e12fc64e88951ae616fc22141198b8e11e420f8d7517b6397c2198c3d0c2203e408c83050cae14c4304411580d62fac348872d13de171c09588ab170621a415787810efe1dec0fa87370df61cd430a806b110e11e4175831b064a0c7c4148c851b4614c408a83490c120f441fd859f0b36137c28c42478d66312a0fac6910e5a27bc39a86150e5e1c2c38085c703ea091c2968d7d102215ec30d8f1b1a4a3e342cd80df035e075c1ec86790cfa398c3cd424782563b2a0fac12b0d221cbc38085c705ca046c2968d7d1d8623942e3857b049904ae03586910e5a27bc18e812b048e0d4417383af1262171c4ca88cf0f561ddc0fa43af93161e9c1d74351848e04ac03586910e5a27bc1a889310ede228c1d7cf7703eb090c0fa857119ee33ec2f18579012e3a6c6ae4351848e092c095831d0d221cbc37287010bde01ac42988250ee6090c7108d410a56169c7bc8401027a1632123c12b063a01ac2b886910e5a27bc39786e50eb608c41d78baf05ce3e5c2bc853306a2353c211841f048e11644758b10875f14cc348872d13de08c45d88f970af215c439786e506a2108c20f856916220df464e89ff05ca11621a8cf9717423672095c12b00d50c8e1c78068863b1ec40354231987e0b9c0f5cec9187d062e42c898b12e2265423c8bdb031635d2095c0650b6216bc095418b830e345a095cb791a0615e45b040b18996223a035c231016201ac00d81f30256172c2f08bc10e5e14bc2988f6d05ce2eac43c88730316006c0f985cb0bc21cbc34382af05ce1da416180450e5a27bc39a861503d62e142b98f7900ce090c2bc887d0bea39442cd8b8309a20bb42018ca3182e1a7408a8328846302c4035818b016201ac09585cb055e006c0f981eb170a14cc5e085e105ce14bc298872f0e6a1da45d588791b523db430a876319f6019c02288710af221f408a8bb71ca235742cd8607035e0bb41ec80df0c69062e09585cb003607cc5e082e70a5a21da095c2e710bd02c603580b112ba25142e5884b003607cc2f0872f0e021b941748d7d121a046c2998bc10b4e33b40338f7912c60df44b385791b3a35744ad8299072e34040288182816301ac4a285cb1096006c0f98963178214b408d8ba700ce3de44b381cf0af22cda035c06b05ce02c4035801b03e60ba4095820b0316019c08d852d1afa2efc5e086ff08e2168c2e589490dc6384c5dc894a831738ec4cc89ab123e2f042f0852b0a5a1cd408d8615046104ae00d81f302562f042f0852d0e5e046c380854306421d7c4ba8067162104ae4a48cb71c7502c6035801b03e602c42e382e7164502c62e3806b003607cc173869117821cbc39a872d05d214ac380861513de150c18d8321016204ac0c5871504160c744938e9e863b1a4439681f30e5e1c042a1831b13de14ac4bc8cfb0af23b8c2e242319fa23a7a0c5c995123624cc67d88f3131504ae34887350c2a2c444b58cfb06a225c2058c01b0ebe14ac588857319f6090c4b885790b3a0a6468084ed0ffd01ae035812b0316006c0f9831d0462172c05885e117821cd42968615117a22ac2e985fd06a222e2058c01b03e604ac035818b063a08c42e585e10e5e1cd439b8da91eda185437d81110636277405888af113611dc29c4231803607cc43788651066174c03385fd10d221ac2bc82311af90c7600d81f3063a172c2f0872f1b520ebc7b6431d83e621bc6bb88630b920c746b28868863b1d8c419418b803607cc191831d0316164218ec5cb0bc22f04397852d06390c8e00d81f3099e006c0f983230b2321840b18864899f062c191c5cb01622e94446418b90de218419085430e0e32dc3688d6b10c504ae035885d1092172c00d81f301622c8a035c5c7003607cc095869117821cbc2d3852d0e021a1c372811b10d2150c73e818b063604444438d0f13ba38344508895115601ac1d18d9c8257006c0f985c70d222f0439787350a56169c2d487010d0e18542a1831b064204ac17282c302220c8c6878e0d13ba17bc348872f0dca10042c88ced19f60df42bc8d9d1dc2223a200c83d113a22447a08cec86470b9429588370ae6090c67d85791112167416e829903c61efa095c1f30d221cbc380854306420c8c18d87370df6171c5e085310a5e169c42487610eba21343b588530e2a213c23b8b6709962f7c47e84cf05de0bb4200812b182d1c5638a89dd03c6338a3b5c321109a1d7e3b1820a8eab008421346b989a6274a21fc321087d180e2388d0a8b2320f42c883ff108517164b589331309169645482e71321157639787350e1618542ae453991821e2c3c78b488a2f12345b884808a2b11d447c450199aa33941bd445992220ba44274073845201ca222c5c31b9d0ff622589c683eb14e44f84043885a010a02dc04f00b504e606e850080e70f5c03940fd81ae28fa00dc01b066e006c2d2813903ea23842e582af0bc21cd43968c130c2a1a345c282e7105620743aa80fd1d3e11dc2bc8ccf104107d647288df11ae116446c4139803604e403385a50a2a07d40fe82e707fa1114432886910be398c2e987010d71111617385cb1b0a321439a852d0c2a22ac3b5887687fb22e46c3886a83eb006c09c80670b4a145408d852d0f4a1d7c0fa894d128a0ff42d185c50c0617fc2fe894b098615e424a43fd87fe) (ReplayFast.packedGroup 6 0x2cfc02e80e716ae01ec0788b7f01e62e3c1ee85128a3f03c45bf853106b6147a298c1a11721147e5ca86230cc2187432380ed167e01740788b7f01ce2d5c0798b8f019614c41ee82df172e147c225845f16da13ac0988b7501ea37ca28fc51f0c3232f45ba45318c3a01ec289452f86e62e6a28cc919167d104e0798b8f04fe03b459f805d01ce2d5c01a807b01e22dfc06587e30c3a104c5ce83e703461c12209c0f301da039c5ab80f116fe2cfc01a87e30c4201745c7841316ea06746db83e50a2f0d745ca44138c3a03cc5c780ed167e01740738b5700f603c45bf851307ca0f845ca8b9708263342289c9e1172113f632d80d70a220712274c8e705ce20b2271c1a10e09137e11a86e08847108c79844cf8a821b445a544c98b9a15ec76f449f81aa317224dc2e71149125617388b485ab132c16a899288b3129c5aa42bf88460afa221c07f19510e5624984fc85d30ba40474245848a234a032c5db00ca073616c81cc848b110c71a8edb123901966998245056a3c1c6e1818100ca0e5422c80c880cb12542d88064892b370c0c085db056a14cc78385c10bce33742c68459839636ca032cf7f088a0194105801b0879111616c82848887241471a893e887b2114707443390062d720f2c5c103ca043439e442180c602041ee8c1e882b18b46128c50881b24b447a896c879b020c04483cc880727ac0558325864a1ff44fa42e38b660b8a200c3211cd10ebe1a88ef11c050eb612d820a87270ea45e28c50871b03445fc435187aa0e8c39443458c8e1a9c22b83e3093e37d219ac03b00e2335c06a8b80864b1ff43f9413588a604d218fc7170aa90c761fc8c7885bf2e541f18b9c8163131c05842bf898a125214bc1cf052d0ac661982cc852f2dac28b84f2850b176c0e642678e163e9a126c24d0eb22342126c1fb03fe239211bc393065e0d12118c9971c7225ca0f8c1f1088108067e4802483ef15d4133801a83eb021c041827083df0cd41e8412f858e04ba0eec38d006107460e88a0916d107460d281a916dd065627a85931b5904f60f1812983c20b7208cc02f1cb10456105801a817f0b9c27440ab80d602fc47880aa817f02ac2e181190aae045405f88471de607bc17281290b92172c4914129817e046405582e5022a211c2e185571de607bc29685e11abe2f04397831b05ce0afc39289331072108c41d40bf863a02ac2e181190aae04544238ef302f207bc4a485e11abe1cbc18d86e512662fa422c8c41046102ae08c831d03ea02fc055852d18e2172c6428b128157092c296806b074204a42e582af0bc22f046af872f0e5a08040fb831f0e161c943468cf1083e10845c28609050a19ec35b838501560f8411b855e825314b4173886508f204f46f640bf80d607d42ba81d1063a046414b85cb0bc202fc39a824d12e102fe2ba85e10e5e1cd436586e503ba0ac405f85790bfa333c30085b90b5a130c16f85ed1f0e05e425c81951ac634b44bb40bf8bc21cbc38587351dfa14b405f855f0de608d415482a705ba38b43b882ad025225fa158c24d132907762f087350c2a214c0ee8858852f15d458b85e50e6a254c126cbcd017d07d60e8831d023207d4588852d1066172c15782e705ca04a441e883908f23bfc76284f1083e20ea0facb11063a07d463085cb03a2178439a8baf0c2a077440841f5823221244188f491031074608c81d100d6045408c831d108e15d4296899912ea217471d89570f8a1f243e58bc10bc2357c0f980470e5e1cd439b831b063e1b2c37286150df626ac05f857d0afe07d44c7841f17b61c940c78113032a0ac46b186070fea132459e41f58aea0d241e883fb0b3e0a640c1809704e9074608a82e710de14b42e584e9178104f60fe881a823301ac08c8575198204640e8813d022a07d473082e71156221c43488b908f2172c2f287350c2a077672385d3098617f47c38579037a07720fac06b0aea045425e89510bda3d742d985cb0bc20b9c39788bd0dca17fc2718cb705be130c450887f1e5904f6033811500d604ac19181f50b96178439786e505ce22344538bcf115e107c762852b19da0df45da879119f6090c6a0858d027a31ea0fac2e710dd074608c811b00ce074408a806b10ba38ec4ba89990bc20c8c397898f0d961b945ed818f19d607ae1be806883a301ac095c575097a1edc2f6411982323b2c222806a82330454035811903ea211c76582e50ae20b9c588883d08f21794175872f06361b9409581d103d507d608c811500d6046c0fa8831123e243c48a84790bca0bac397831b0d961b94095891317b6063c6b18f05075907d608c8b19022a046c423806b0ae2179439786e505d22c44689831b025621440e8c41f09360df45ec412b9dfa12e43d78e4717c6368403284f501ce16cc2d684150191046608a806b025607444238efd023221020e8c2e5025701ac08a811b1a76211c08cc4bd188a16b42d9857105be0b7420a85ff0bfa06e46698567081a074440383c70fee0bf208ac1f500d623c403586910e6a07d408a872f0232171c6af831b0aea1e4c39b86fb0dca1b2c18e82e70f7a26544b8818b08f20d241e883fb0a32144c0ca84c3099610f458d897e8233045434881f50e6a01ac2ba879302560a5c42c41158256046c173812b02361a4439b86fb0e5a1cbc37286cb00d621a43bd877f0f02))))) (q (q (q (ReplayFast.packedGroup 6 0x36345b2838d00120cf428cc453099b051c5b6438d81c22d5c0748b7f1b1a2d9406580b3011e0e3421ac1890926065e6508b7482ff03a45bf80e116ae039c5cc83a916561b0461286a10f2e17dc5b6814716c904e61bc813916ae0d845ca8053167e05fc0cb80af016e02d45bf842f171e246430f862b04ae159214fcb8f170e15446218de0832f04e45ab80e7053e2e620bfcb57167e00d40738b9907ae032c25483890c5a195c32f86b70d82065c5c9817f080a16041d083a508132dd4203cdc7172d05fe0738b990a122204249838d074a2e5c2538b75031206740bf438d819602cc6c6808f12c2144a0cbc19719690e26225845f000a2db209cc361027202560708b3f01ce2e645ca83d701963362029c0e717322e74029850b173602541aac3611729025605980b5016e039c5cc8b9d0a1e2dfc2078b570a162e6c04a829f875204e2129c24b04aa093c5c38f991719025604a8b97016602d405b80e71732143c5bf840f16ae01ec0748b3f00ba03bc5c783d904a6092c12a824f170e2e341c48cf5173e155c13f859914ca1cac26885850d89094e05980b5016e039c5cc850f16fe103c5ab80e9167e00d402e80ef171e142c5cd83d9019615943168631184a188436388e3080e0a7430984cd124204e61b68b92812b039c5cc850f16fe03bc5c780b3016a02dc2078b5701d22cfc1ec8307074a0254466862d0c5230943598795098a0e1204ac0e717320e9406580b5049609541278b87171a33d42ab83870d6e1acc31086bd11c60a7c203405381ce2e645ce83d9012a2e540298b5704a62dfc07480ef167e2e3c01a8015172e0e942cd8c3905361cca00ac0e9167e00d40778b8f0272039c5cc83d90196005420287330d7e0ae431585650496093c29c401581de2e3c0748b3f01ce2e641ec80b707420ea41c98b93171a0c346dd839b0aae0054254867a802b093c13c830d00c608e469f81d3002a2e1c39e843506aa0e340d481ad16ea041c5b64355984a0cf422b8cc7028a2db2129c07b00c6039c5cc83d90196068c1298b2f183e1af42548405167e0ea41b88b9284a7094c59f80eb06a90e4e1d083a919fe0c345c942538272039c5cc83d9019600d4254862d0d8210141d083a507522e5c5c9830d19fe2e341298197011904e60738b9907b2032c5cf8139171e03ac59f8393172e0e9428c840487272e7c09c8b8f01d62cfc0778b7f00c6039c5cc840907261c9c28cc4a90d810e4e09c8b8f01de2dfc0d180eb167e039c5cc83d9019602dc2c18393172612a436086ef080a13641d084931b7512a6310891888132cfc5bf807b01ce2e64597861d123104e603d806301ce2e6413f8599167204e43608b7f04c31884074851880a702545ca8063173a039c5cc80e501c62e3c5bf8409172e02040298b9f04fe166409c4053972e0c1c0718b7f01ca2e3c0708b3f00c6039c5cc8b9d0af209840298b9284c30f6401d835107461ccc36086bf18e608ac35086b504f20cac370822080a72e5c18380e316fe068c0728b8f00c6039c5cc83d90196014c5c68bf9184a0cf4226836d1735014e02980e316fe039407080e7173212a41308551967e0ae44ec8b868953068c0658c288813038c5bf81a301ca2e3c03180e717320f6406584090c3a189c31086a70d8e2fe4254840516722e3418083a119fe2e7a204c0e316fe068c0728b8f00c6039c5cc83d901962a9c204840516720e845cf8593171a2fe42a88c250951164e67f85471b2115460718b7f01c231a459f44a981ce2e640708713167d10260718b7f01c22cfc0738b990196164c07283558bea2e3a04ac0e717322e742e085c5172e0c4c1aa8b5701c2039459f8b8f04fe09e42a08b9f171a1b0467f8621012a0edc1c48b930572275a1aac3550c5a18c431086c70a822e3c075851886ab2e742e085c5172e0c4c0578355167e03ac0748b8f16fe09fc13c8b9f171a33fc2b383a117ae37846c684b9170e2d947c081e113a90d562e28b9708122e3c077835488130c4c13f82790a822e7c5c686c119fe18841d088e3053615921aac5c5172e029c0738b9907b2032c5538b7f1232187431186270dda1984363840508120e841d4846d1726124c26c858306aa2e7c2a88b9b09521c3c0c48b748b8b039c5cc83d90b8a1b0431085f5171e0394075851916ad17d613e8b908b8b039c5cc80cb080a0e8c2d445c1973a147c5ab80e101ca038c5c78541167e2dfc0738b990196164e02e86c10d7a1884597800300e115060738b99167215245cf451f80f6039c5cc8b9d07b2032c28f8b7f01d22cfc02e85930a8116a61ab8b928b372cfc02e807b01ce2e641ec80cb074a101435e859399462e4228fc07b01ce2e645ce83d90a82147c597454181ce2e64065861d0d7a10141d48b9306b232bc59f451f80ba01e459f451396ca05562c88b9681e7064c6558f7481db05545b640e78196039c0768b57167e00d40798070841308245c6442586ae2e52079c0f116fe14c4311866101e22dfc0738b57019603cc0e0cb6503260702209cc9316e903ce28f8b9b0c3e18ac30e86a708262e7c0768b3f01ce2d5c01a80f116fe03cc5c780cb0166144c1ae8b9506d22e4c3d18b9d0b2202346468425049615022c8c18916ea04046b745719be62dd22afc9b11bc2092c1278541970e14e61c48b8c8a272e5c28b861d01da) (q (ReplayFast.packedGroup 6 0x2e340018b9d035e039c5cc83d9019600545c780eb167e017425489da802b002416d8b8d00fe2e441418003173a06bc0738b9901960a641278015167e03a45bf850f00f2071200ac0e71732000c5ce83d9001216f42dc85bf01962a9c036805d006a19bc598861305722e5c1d481e51725001e0738b9900062e741ec80cb000e2d5c0548b7f01d203bc59f8b8f002a142c5cd80a702a22db40468ddb02122dd2046c03500ba01ec32b86590c4218bc05688e305360232084c0ef171e03a459f80950e45029e0018b9d035e2e4200ac0a916fe03a40038b5700062e7408480a70a3e166c5ca8015172d042606580e71732000c5ce83d9000e2d5c0548b7f01d203bc5c780f317262e4413e8138815302a45c840f387523cf463740a980062e740d180e71732143c0038b570196070c03cc003173a068c0738b990a1e01ec1ec80cb0cb6198c37686c709b210142f785f1074a2e7c5a78b970ace0a0c28f870500c62e52003c0e501c60bda001c19116fe14c40038b9300f22cfc01d8cbb000e2e4c073819100f22cfc19a86230cc2000c5bf8531019602a431c8880815302a45ab819116fe03cc5ba818716ca00240818007126624da079c0071726039c0c88079167e0cd430e86b300122e64059810d030a37cc07940a9800e2e4c073819100f22cfc19a861d0d662dfc0048b99016606240548b75172e04340c280af8926380a01fc3631729001e0848b3f000e0dbc5cd400782122cfc0708b5701d62e3c004819116fe14c40738b99019602cc288803f031202a45ba8b97012a0f5461c82db0002001c33e8b8c807f042459f80e116ae06445bf853101ce2e6411186630d8e02bc01f830b061a2e545cb83a5165502be0738b9903222dfc29882230cba18ac2888109167e03845ab80eb171e032c665808f04ae0e941868b96807f03845ab80090b7216fc0578aa7007e00f45c38b6502061ed2084c19100da04241b681748153064c054400588a600120f6c7d716e9042600480030166042415a8142832306445c980af016e02d42178b8f0166103c5ab80e9167e00242dc85bf01ce2e6455389190c3a19dc12983a1074a2e5c18684591e2e2dd42ab82570e4606345b2810300ae00c42fd81ed170e34fc5c64257801202bc12a8b8700b2178a0c8c0af016e02d42178b8f0166103c5ab80e9167e00242dc85bf01ce2e6455383a903222dd465a89b1031a092c12a8b65170e015462b4191816602d405b840f16ae039c5cc83a9015e10bc5c780e9167e02544d840f38926095a04ac0090b7a16e42df8aa7049e0252001c00901ce2e642258003172603cc59f8cd70c3a189c35386470d661b1c4908b9508ba118c5cd8b6d09d62e445ba8fbf021a2d940c88b7f053f3c2c24984a704af380c5cb41918a220d446f98b9681e7000c5c9844b01ce2e6406580eb01c203a40c88b8f16ae2dfc5ca807b075211742318b9b16da144402f819f01e629945b28b9f0096095c316864b0dba13ac23d8b75086e390a12bc0090b72039c5cc8aa718de33140c4824b049e2dd47d98b8c8323000c5c980e116ae01040738b990752112c49086a90d6a18ac1c6400381ce2e64001815587ae109204ac6331719000e22580090b7a16e42df80e7173202dc05a80af154e2e440018b57012a2dfc074842f167e2e3c13e8139034e06ac5ba8b6d08c62e5448c861d0d4e3a343ca8301172e11640f283a1053d04e659f803500f6002406587d90572078c6a34095972206f404a8b3f01d60bda04ac1a100062d5c03d800901ce2e64065805d006a02545cd85110fc6187431187050cc20a0c2c082db16e9000e0738b990196038407280e3167e2e3c5bf81a1012a2e6c02980030321025622e83891729014e2888c3a8013039c5cc8095172a0f5c0298b5702722e6c0048b3f01c62dfc0728b8f02aa1f8c00182219722064602e81a113c213f20aac0e71732014c5ab81391736038c5bf85110196188c3308c9f172102562d481391736002459f805316ae038c5bf80e7173214440728b8f012a0cd431386c70a81014e12b8b93032202bc05b8053016a05545bf842f171e002459f80e7173224644d8861d0c4e092c12a824f0d661b1c5c38b8d0e7633d45cf85570ace08845cb4257832202bc05b8053016a05545bf842f171e002459f825384a626c2123c3d5172d064605780b700a602d40aa8b7f085e2e3c0048b3f01ce2e641d083a507522e5c5c9830d08b22dd412b81910e4505fe55385ec82ab002459f803502722e6c02980e7173214443f1861f0c46189c31586610d8e16045ba817f172605541d083a5080d05560738b99019602cc6c6808f080a2d941ea815482ff002459f8139173600d43f186270d8e187c31580e71732144402980b3075231bc1a88d8d0a2502a62c88b64801304e45cd805301ce2e6406580b301c203a45ab8b7f0a2200245c983a90152064c0c48b6516ea16446508b9709260f541238e02815303845ab80e7173200245c983a902722e6c0748b7f0a22032c637862f0c62198436384050152088a004c00906b22e52004c0e116ae03a45bf81391736014c0738b99019605fc5c9800907420e945cb830d1a5611642498b750312067429c875102fa2d9407d84cc8a7314443298c148013039c5cc83d701d22dfc0708b5702722e6c0298b2b0d821afc61286b50c56) (ReplayFast.packedGroup 6 0x1e1b48005973204245cd80070a222dfc0a28b6d173204245cd80070a222dfc0298b9d001e2e4c0988b9508a60dc459f80050d56124c2a684eb16ea129c5cb8bf701960e8407340af87f20322003c00f17262e64003814516da05540078b9302122e6c0578453084902be0078b9300ae02a40988b95015e06947218b7482730e945ab4131801e16a2057c10917362e645e9808f0c3a02bc6a68b3e815f0564003c00f17260dc4003408f8d4e191c19e80130261001e5cc8b7f01ba014c5ce800f172604245cd8b3f00f22d5c48c803502ea189c0dd86c70b222e5c1ea800680f303740018dd707420edc5cb808107aa10143608621194a2e1c3388221171d00d606e80351232187c311862b0cc2023c6aa858107421022029cb9902122e6c0078b9300a62dfc0a28b6d01d6109406c81ad17a60d1439f40538212003c5c98053037a0dc40ba405383462e6406e83d902122e6c285800f1726000c0a38b3f00f210141d08ce516ae00d40294079834601e4361400f82122e6c5cc80af173a142c1ec813916fe003c5b68147167e04ce66b86270d8e038c394400f834603741ec850b089e058426d80e3080a1b040078b910c960bb4099416181ba1a7c36180e3080904e65cc80af173a0f640848b9b0a1605145b6844f027206b45ba8f0b0926135c0ac86ef167e188466b4139815e2e740848b9b173205145b68cdb0a9a188c66b80eb82b22cfa057c0af16fe056400180a902120c6c0578b7f028a2db45cd8b99167e0dec66b83f70c3a191c359829f16ea13ac60d844b058a1f9407540af863604245cd8b9901522a9c288813916da06ec0a38b3f06f6335c5ea84630c3a188c24986b3192e19841d780af172e1f945ba8313094616042a28b57009e0ada09ccb9902122e6c0718139167e05843608b2b02b905865cc8109173604e459f8c250f2e05761b28b948273049c08481bd00db01b40ba410982120d52057c3f70c3206e45cb80af09fd04261b6815d16fe2e640b08b3f07ae037466c8b928207300449040e380060e841d480f2800b1aac002854d16fe13ac7858b74816f05145bf40a9891e2e6c05b8b9901c6040c5c98d2102122e541bd8519015104261b28b3f19ae189c363810906a22e5c236854907422e7c1ed87288153123c0818d211726038c5cd80b7173210dc0548b9506ca2cfc66b86230d2611ec084c5110a162dfc5ce83f7179102a60818b93091e2e6c05b8b99086e0cec490837b0d5a1a4c23d85110151040e2478b9b016e2e6421b800306660cbc1b88357167e2e5407780f39bae2d5a077c9190c46189c33086c701e611342298b9d16da05145bf85110b022cac5ba83a508b22e5a071c0b7091e038c5ca8c9d08962e6c5cc84370006375c5ab80ef17260cbc1b88b3f01e71aac065854d0d262e5c23d85110a162dfc5ce845916ea05142758b6c81df248402083a90401038e64e8b99086e000c1b28357167e2e4c690803b19ae11b46eb861f172e1db433280e281d716d40da8f571ed60322074ccd707460c146e8861e816f0da45c980e9172e0c1405b84370006123c5cd8dd716ae01041d383290d3a1a94353862712322cfc1af8147172a30b45b640e9816e000c1f4841881cf3b445ab40e58fbe11f205bc0b70a2d038e1828328816f123c5cd83a1086e02dc5bf833317263f5c690830308523e4c5ce840b09fe066c0dc81bb059a2dd45b680fb08a604c432486510cca1a6c19380ab08f902de24780b7077a3302065cfcf123102de5cd8b931fae34842148bcb1e1605145ce8b7516da113c60087a2815305645bf40a7852a2e3204ac29107ea320a048c15116d902361ed83d9173e1bd45ce400987523072003c3a50809000e0038b5701c22cfc0728b8f00062e740468b7f01ce2e64065809100122e32048c1a30a1e0f6465989888013001c5ab80e1167e01740728b8f00062e740468b7f0346039c5cc850f07b200242de85b90b7e032c553863316ea2e4403e8c10800f000c5ce808d16fe068c0738b990a1e0f640658091080a1b0c33081c3012a2d940468b7f000e02cc0c481968123039c5cc83a901222e4a04ac0e71732000c5ce808d16fe143c1ec80cb007a064c0798b9301223cf40474091800e039c5cc80b707420e946dd8b96811b000c5ce80b7016602d420780ef16ae2e3c0468b65014e195c048809516ea06a40c680f902f50246053862d016602d405b840f16ae03a459f8035000e039c5cc80cb198a23340488b93172e0e846dd40a7816602d405b840f04c22d5a046c00700062e740048f0b16ea06a404680a703c60832053c0b3016a02dc2078b5700f603a459f803501de2e3c0738b9900062e741ec80cb05722e1c471868104aa187c13f82790c562e7c5c688cd01220e4c5cb408d81de2e3c05980b5016e103c5ab80e9167e039c5cc805500ae0ae45c38b9311c6095400acc431989001e00180090b7e039c5cc8493000e00545ba84ad0bd612e40468b57031206345bf8b6501d203bc5c780a700aa015c15c8b8704ea2e4c12a83a91191029e0048493000e00545ba808d16ae06345b2810300060854092408d800600242498015042a2dd400380e316fe061c5b28103126d00560738b9900062e741ec800917220b6c0d78b8d002a2d5c07080e501c62cfc5c78b7f1312143c03cc66116a100560048b9105b6))) (q (ReplayFast.packedGroup 6 0x3ae0028b65007a246400783a108da116424980a916e9038e0028b65089611840b68b6c816f2cfc5c38b8f05723d4a01ac00516ca064c2878034815300145b2818d01f21874329817d034e2e42046c00516ca061c07c8b9b011a1b7c05b8b3e814f00145b28657192502360028b65033a088c5cc80d51e5e2e4c1d884930fad01ee24983b080f3113422b80ed173500961ab802480db00145b281bb036a06e45b68b7f16ea061c7e9405782ce2cfa012c4910049014e750801a8097335c6298350804b00145b2802516da03dc5c98b9917360d9459f8cd701b2187c3208c0b05ce047a012c025029a00145874025800a0d940bb4005800a055402b8b9300962db407f80251732038c0368147167e0234029406d897605142944025804a145a025c025172a012c02dc35d1731012e02d8b3f009600945ca805717262a9c09983db0aa62e7a02dc02502b9013e1af8b948097049c0128b95000a013c02d8b3f009604941af8e2480b70554036404f80ae2e4c0aa800500062a9c0278b9d036a148c28e8b9901c6056459f808d02662d5c1ed8edd1bae2e7c1358019126e07c402d404f809e2dd40aa8b9b000a14242278cdb0ca2153434d862308f610dc075891900a724dc5ab404f80be015c5c981551736014c5ce844f035a01e40ac8b3f009e2e641ec8132809f015c0aa8f0b1a42056459f8493004a2e5400183eb0ece049413b80050a12013c02a8b57170e01ec48c80cd0c3a3cdc33b83e71a86029c5cf407980a605540938025172a0014293835f02e9014e042812700be00945ca80571726055400183f7037237cc65080c9172e124c13b808100a62dfc0ba819f06be2e641ea80dd1e55014e02b8b93000a1424291815917320ebc59f404180761f8a012c05702aa2e6c0028509008210dc25d8441020a00945b6845318c61b643538647068a1e542758b9d0ae22e5a012c0050082015c0aa8d21086e2e4c2848003028a39dc5bf8b75028e2cfc01d80d500e2187c31186650cc200942c083a101e501060298b57008202a45b640418082000c0298b571dba15d400284bd02aa2e6c02b8b930676114c2088b99078e0dec0818b7502b204046f98ccc80a70104002807908222e62020c1551736015c5c980031bae2d5c0298b97074e01045b68147167e1d3448c80cb0c3a11343598145173a25845bf81bb086901060298b9707ba000c6eb8b5700ae2e4c1d38041060605545cd80050a12114c64c8bf70d521ab424986650a9a1a4c19584eb08fe2dd4055813b1941014e0018dd716ae01e45cc833b02aa2e6c002850900a62db422980ef05be148c5bf81391f622dd209ccb630b01014e0aa8b9b00ae2e4c0a38b3f1232187435387a3173a1b5402940ef82aa2e6c02b8b93000a14242298c990d5a153434984eb08fe2dd400d81011c2101e60aa8b9b00ae2e4c002850907ae038c0698133080a2cfc3608147184a1e5c5b6405782aa2e6c0028057096a0d5c5ca8079172e0ec41da8b9d0a4e0b7c2268f0b028a2dd40e88b6d01f62baa03cc00300ae0f0c5ab800502aa2e6c28483dd060e01e459f814716da05642298b7f067a033c51b86ac80f30f74001805707862d5c0aa8b9b000a24640658627089a1b1c5ce81610a362e6202bc15517360014284800306ae2e54031807917321f845ab807b00ae2e5c1ee80ef167e246406680cb0c3a188c22684530cc22e745b683ed0a4606ec5bf858116ea0214064827709c62e42077c079011f0dac5cc405782aa01e45cc836b167e1f845ab8357172a015c5cd89190c3a188c32386610d26023c21b812501fe04045b68b7508a613aa047c155173600142848c6308f62db422680ff028a2e746f9818880f30d5c5ca81551736000c1eb80ef0d821af43108079172e04e45ab8919167e051c0ac8b6d16fe114c0cf808e82730edc6eb40ef86ae2e54077813907ae015c002850902f62cfc06c840507420ce20c4cb750b022dfa0bdc15507f62c74002413982aa2e6c1eb8003061a2e5c03c86c102c22cfc0ac832d16fe339409c8b2a82c3001428480d902c204e4202407982aa2e6c0028509184a18843ca84530a322db459f814512322dfc03c8b5681df055400180ef005a0c340218b9719ca2d5c1d2808d06e22cfa077c437172a000c1b88b3f01de1b04310891916ae0ccc6eb40ef81b205545cd83d7000a14240b0840516ae0e84077408d9232189c36386230cc2187c31580cd000a142420283d907b60f545ce8b9f172e37cc044855f16ea2e3c2c0808d16fd05863f08b990006375c002850901b204220aac491000904ce00285090265052e06a8c75038504c61b58b3e82130e841db8247080900d60668919006a188c5ce86611c99039e1b38b9a816f0dac5c9405396ea001428489190c4619842c080b6801f24640668cb0800f23ec1184005801e001400180070766375a003c005000e0ddc59f400796ae001400783e90006106448c861f0c5603340038b9300820e8417489b0801f003c029814b173502a607f893680a7003c0a38b3f000e2e4c5cb8305000a0d745ca83dd00a62d5c48c83a701961874225844d0d662e741c283ed037637ea029c04f01523154007cb97000e2e4c002800316da0dcc1ae837717362e5459f84530076032c3ca8b570d5a1ac46eb854d0c4e0e8427587e317ee2dd45bf84931e15) (q (ReplayFast.packedGroup 6 0x9f41418661171e006401e806d03722d5c2888b7504ba2e640c38f2f06222e4a005c035173e2e440098b9d037a0014001808f0016012414180570031002e0098b9b001e2e5c0028b6500be002c0318b6d172a013c5cc8359172610e41d1803e809f018c027408f973a004c0de800501ba033c06d8b9916ae2e3c041873100af06ec0b84049972206840098b9b001e2e5c040800516ca000c60f87050d42196c01e8b570092026c1d081c50a222e641af836b172a17dc5c9403d834200140e04035972206840078b97010200145b2828b006a2e4c02b8b57007a033c004813100f7017403d405797220a2c0d0800f172e02040028b6500ae2cfc02e803701aa01ee60187e280af00d45c98b910516004c5cd8359172a018c047800f172e020400180dd0a2239fc36380518212339201acb91051606840098b9b001e2e5c040800516ca10e40168b3f006a017c005806316da2e5401f83a300830d7c5cc403f801e2e5c182800516ca0114194869d0d461acc3228385023a124c0c38e7716e900d60078b970102004c5cd8b9103420a2c0168b3f006a03741bb8b98806b003c5cb808103420a2c0168b3f060a00145b28439008a307c350832907420e9c66a8b56805b017406a8c03008100960eb8558801300145b281930011004e1b683731726003c5cb8361172a0f745cc80dd06f200d2007c00f16ae00945bf800516ca064c0168008801f01440128b7f00262e4c0168b9901ba003c1e983f1172a335401accd9167d003e0168b99004a2dfc0098b93001e00145b28035007e112c22e845f172a2db41eb8c9917a23dd201fc035004a2dfc007800516ca00fc5ca846d19a2124c1b18b750fae2cfa01fc03f19aa2cfa01fc02d1732004c5c98035004a2dfc0028b6519ae1874329803f0a121864209403f805a2e640098b9319ae188c33083d700c600d40128b7f01ba02240028b65000601b40648277007e2dd425384590a0e0e7401083170b1e33ec04e403f80fa06740c3849e806b00945bf802d173203740028b65173a068c2878c8700262e4c007865f0c42335c59f803f00262e4c32f862119ae2cfc6128b9d00f22482016c373001d00960078373001e2e641aa800f01220f5c0078025006a004c5c9802d167e335c30e86470c42036402e80031bea2e7429086190e862dd413b807d034a307a01ac00516ca03dc048402d82ce003a012c0131726003c012861d19ae015a012c44b00262e4c00786a70c8e24845ca845d01c62e72009c36d001f01ec0098b57001e012401a8b9d005a2dd45cd800516ca000c04d83b3076e28e45cc8b930a1610e404a847b0896113c0128b6d086605340c38b7e812b00145b280f90db61b6460586470dbe1f1c0c3809480f7004c5ab800f009200d45ce8b9b000a2d940018b95089a026c1d083b3076e2e645c989211f9217da007c035173a004c5ab8b9b06fa2cfc007807b01ae2e645c783b306ba09945ca844d000a2d943f0801b172610e407287a2812b03b45b64035806a004c5ab805187760ee40bf403580262d5c001809f000a2d9401a8b93008a0fcc0168b7501f201f40098b570006092c04a8021009201441cc8f17167e2e1c249855700ba1f5c5bf874304ee08f45c681d7047219ec310860919ae0c0c28b8b98812b004c5ab8003013502360a68b3e806b004c5ab8003154e35c41da8d1917fd00b60098b57000600d45ce8df3003a00b4086809919ee0e7a01ac0351732004c5ab837d00f633541dc860f0aea05fa03dcb3f01b2003a01ac01316ae000c55383e9076600d4250809b19c2008468c839a806b004c10b8b5680272e6c0028b65007a004c5bf80cf032600d40048b9d07d201ec5ba84a707622e4c21c86d516da03dc6068c8b0a120e8470086190baa0c5203dc01316fe00145b2819300122e6c07c819d014e190c36f808d172619741d886551cf5004e5cd800516ca02dc59f80cd1232004c5ba818d1e5e02a4004807b1725004e05b8b3f01a62e5448c861d0d4e0df40098b9d094e02541d88bcb1726112c70b40d386fa02dc0098b9d167e00140698b750daa05ca069c313000a2d940c680ea816f0ddc04ac00516ca0664004403586fa004c0028b651736033c0d181930a1a00240e1836b0cbe2e4c61287a3009d004e59f80cd001f2e6c5cb8089000a2d9459f803700ba000c0078b990a160f64038861d0c46189c35386470dfa1a4c36387c7080a2db41d08095006a2e4c21c87a308f62e54745846d0aae124c68a854900262e7c06482770b0e135401287e90e0902563538b9707e20fd45ca8b9f089a38c201ac00f167e2e6c5cc800516ca00dc038861d0d4e0f641ab8b95089a0d0a009c00516ca06cc0db81ed16fd003e59f8369173600145b28037172601c430e86a70f46145a004c00f171e004c59f8009016e0164391824b049e0822007c013167e002405b8059000a2d9407780f916ea021407b8b6d001603d45cc80d3007a000c007891907420e943108b97061a1b2422c81e1173a2e341ec803516fe02545cf8b91035e110a05bc013016e1c8c59f40ef801200145b2803d00262cfc00789190e460e8430f824b1816047421b820f016f092c0458003016e3d5412840ed829a2dfa009c37100132e645c98cb5167e00145b28009173600fc20a8c6e801331bc316864301a610e436f80130011) (ReplayFast.packedGroup 6 0x2a43ab4013819627742148483068e014c0a3801308d5014e0658481090632741a389dd0ea6014c70f837b078235b468040a98ae614ec12080a88197120c19784290466139c0c18e771b0500c663b803081873c1c09e8030816f05146c140af81120772054c56b176615ba053c4890bb9029607084c109060dea050c1b5015d027e4df83fd13f1027620a8cc48133077c503406b88962244265806a812b399c2d3843e81230184640408f83fa0c8416186890d161bc4267408d8b720c643a7408385f2096c16e404b8d760eaa009c5b919ed001600980051c52073c25d85c30bda012c06182fd037207dc4d3404b88e2001400984f31c52020c25d804b12fa048c04685c30bda073c6328ca105fa07dc779408d8b8612ec2f68d791a420ef400d820b0232098c37c40839a5e0012009c083002611d474a896c8027004c0024083800a073c6d980ab112501ee173800a80f30b9c0274071912e013a021c2e512550016002800705ce200a002c0050156010c23b85a480870014055897b05ce3702002c471000a3454222400585b234cc0028be505610016021801b05b234cc15a825b0009010e2388043056a1d3a036c5d71b8634cc5fe81b9192a17f2035c4c5114d017e05d85370639016e6be811a80af2d6406f80d11629015640288e480a710b411b405180ca0b3a027c00b1351012e0b58448809308a43364045932a265c02280ab13210116022811b1efe2fa2022c997132201245f487ab008a15d429a8783133101264c880ab132d01164cb895d009226642e38045001e046a024cdb90af2006c0f98fab1a66137c08d4045932a01142bc857b1b722662022c52d0aae17842ae801c808315846bd403f924a235c46381ff11d900f675c8907128207e44d040379496005c54e4035942a28743ce8a30803316347bc400b933a00d44bf800b12e211d46f5872f0d9600644ca8d2d01560b1439b86fb0e5a1b4c2e4841d0f76216408982d9006e26ac2658ee116ce395c5d1845b05160f940d581be806f267405587bd0e9500d64ce8035132a02ac16c8296806b002c4b884790a1226743de80ab02c617944b1872f0e6e1b2c37286fb006a0c6c1a78811066e34cc4d5823b03160d240a0861707a100d6005897108f20bac4ce400b8f7a170c0058019132a006c0f9899d00d601942ed82b51a66046470c811b03c200c4296871f061e01546f6860312fd00766af811a80332674009cc890155003e03280aa801712fc2e18bc7102100262bd8df0800b0bdc0a28de48007000c2d4800b173600145b28009167e00dc001800f172e10e4074805a80170d84001400986ca000e009800b172a00245bf800f172e00145b280031732053459f803701b23562001c01300122dfc005800f172e2e54183800516ca000c0a68b3f02a200dc5cd80cb16ae1e5405287e10d5a19945c986930bee10e41d0805308f9004e0048b7f001606cc5ca8005089600645cd844d173a00f40098b9917963d6468a87e508661e0c0048b7f0366003c0028b650006042c0a18d3d003a2dd4673818d01362d5a009cb9500322e6c005800916fe053459f800516ca00dc0d9844b001e2e5c1ee80d9006a01c4239861f1816004c0a18d3d01ea2dd40c7811c80272e54005800916fe053459f800516ca00dc06c80710c3a187c31586b300262e4c0018aa7026e00fc5ab874107860f1201fc00916fe002c0d98b95001e2e5c0028b6516760e945ba8d1112c100f65ca8019173611345ce800916fe002c0078b9707ba14242918b99011a00d60048b7f001e2e5c0028b65006e036402580711726189c363840507420e943a08b56803300245bf815100172e540048b7f16da002c00c845302ce2e6a00ccb6d001e2e5c5ca80190f2900b67668184803300145b286ad0a9a3efc5c8400b96da2e540078b97000a2d9459f80370032002c3ca4019967e2db45ca8453173600145b28037001e2e5c5ca8373173203644f480708027003c5cb83dd1f35002e35686b10a9a189c0508b468013002c0098b990a1e03740078b9707be00145b28009172a00645c98045060a0e8c0258405167e1b041b186a105a62e6a00cc4250013004c0048b5700162e6428780dd001e2e5c001830700322e4c1b68b9b089a3a3461286c100a100660078b97060e002c0098b990a1e03741ef83a30096101459f86c1006a309474640138016068c0078b97000a2d940098b93008a0064016837506b62cfc5ca80d500e21884210402d9736003c5cb808100262e4c00583df034600640168b3f000a2d9421c830506be3e4c5ca403580f2002a00cc01900160d745ca844d0a5d00660518019167e00145b28013172601140078b9700160f7c038861d0c461a9c3498c99172a0d6c5cd850d1a9500660078b9700262e4c182800b000a2d941af8375172a381c5cd401381ce004c00581a3000a2d942868131006e052a009c00516ca064c3f08b568017003c5cb800b07ba0f545ca8b9900260d4c5c94013973a004c0078b9700160f545cc83e1173e2e6c0028b65006a2cfc01b87e30c3e199430e8677000610e4182832907420e9c1c0837f16ae1f5c0418b75037200643988b8d171e34fc7508b86806b003c5cb800b07ba2e541ea8040801700d45cf8b910342004c5cd8b9d001e2e5c040800516ca000c0058b3f006e03543f1807b0c46)))) (q (q (ReplayFast.packedGroup 6 0x26c406a8cd9148a0f7440a8b0080fb0dec42b815700fa2a145178aaf15c6295406e8a6880fb01f450d8a8101ca2a0a03ecb2700fa28ac5298a6715562b7c06ec2c703b501f606e83d701d201f45548cd9143d03a65138cd915b901f61eb80dd050e01f407a861d0d62314419f8c591451034e1b6836914622a1c5828ab115ca2be402e80d9050e0f5c07a80e90d6226d2021c5c3007e044a008c083007e16cc0a9837706f2057c00880e313920eb416e401194d62a1c5828ab115ca2be452b82c701ba0a1c1eb810a80170b6405d8083007e16bc2d685b30b6204f4005815306ca0de44fe815f0aaa047c1fa83f90fce1fac2018b0715122acc5738b0b14da0a1c008400b85b2020c01f82990b5e16b402181150aaa15e4082802b138202ac2ef872f0d96034c37b813f1aba002a069c0ab0b8600ac2d785ad0aaa16cc2d883d307ea0fe43f3840316f62a245198afb01a6279406a8cd9187904162d785ad008604542aa85790b860b6401f8299020a282c4e189f313c6280c20e8123023e0fe450684cb0bf21b5c1638ab28247267c37b8ec6822b02ec09e82d90b5a15241b0834d0bfa1bdc09d4105817604f416c8083007e16bc2d685b30b62155408a824505521bdc2ca83d307ea0fe43f38403160e2a245598a3315ce068408241158b5e16b42aa857905b200fc14c85b30b62048c04f8e710b3a1c6c38c870113de35f408a83f507f2162c3f38cb9141d048e2d6811f022b1bdc21e4043817604f401f82990b5e16b42e1847101c6277c021855506f615e418d8e0b01ff1f3c4814043807e170c003834d0dee010c09140bb8b6602ea076ca87160a2c340d080fe81070bd406780831449033e0a6836506f205645318ad115ae114c067408385ea16cc0768a910106082a076c1cf05ea00fc0718ad706da0d841b98acf15a22b54072c3d71f35038e2e180070f9a182c0fe87cf13e5029e24885e90b661ec40e782fb1a6204547d28b5e8087170c0218006807f029c01f40cd8d6203b2048ca8715622b9454e80d5043100fe2d78af5019a202477b803f0e4227f41488fb8807f033410580910896170c2d88489006e091401f81150156171c348840d0e5a27bc1a78ead0f62130c1648bf31bb211e47c38bdd05da0bbc1ed8af916e628c201bc0371521033657a85ad0b6203344d2848901ca038c0f38e7705c5033657a85b113da1bda048caf501220a9c1548141019a02ac45b41418b5a209a066c09115ea26b44848a0d03fa0334548874901cb16bc2d685b113da0392066ca0d135a24240fe8091055216cc0668037889616c44d28489029200da048c13f1286333c2c48090827f00ac0558ed2814f16c41a780a6827b16bc2d68731063d01fe03f804e8277082c5828a9d156228c458680d907b600fc113803d00720a2407982ef15c904e62bd870d1a7103460688255054504ce15d8854826339bc08d40a181420bf2091c93505ca24e4239892e81433a4c77e81cb0172072c2e98efd0bfe17f459980a0823f3bb42ff40e19c32006a016cd8b005207dc5a1402b80da047c0708ef3022a048c0168185005609243d8896e824701b40708ef303722ff409040e180da003c41f406d811a047c2e98497094a17f403680e10af202ac4de82991c4601ee03d88b2824302ac41f400b9e4e002a08fcefd0f0602ac41f8efd0163174c2ff84f709ea1bdc17e81cb017101ae03588910162226a08ec2e71409044e21982e7000d039e06f83d901cd00be15a8885030600bc3b2410d822617940868fab0009044e2f086910b9231ec086c13f05b217942388db51b0502462ea8eff1de61e1459984fb030a3afc016407d80fa0242085c07d1371042603e8c26820b01f459a410380fa2782080c07d079503fe03e8c5a81f301f433740f780fa299207ac07d1cfd03ce03e87d881df01f410840ed80fa18f2056c07d015903ae03e863481d301f438240e780fa18ea067c0cf15ad039624486f7063a3ab2071c431069613bc23240e19d260bf2069ce3701c2034c77e878301560b9c44f40e19c6e126c069c98d0f4e1e0c0558986819f005c52840cd8cd20b7205dc28d05b902e67b58195019102a61f68b7c810322fc45d857b118501fe0fe805480fb02a405d85e10152171c2e485cb0b4602e403e808100fe03343e987d10fb6391c2618ccf093a15e42c486e90fa9033605480bb0bca3ce40548065000902e605480b9019a172c2e485c70fa21e143ed40b9819e02a400780a901761a4406980b90f91034e64880050bc902e63cc881303fa02e2066c0bb0199033e05480bb0d22033440685c919221fea066c5e1015102ee397870b017633c4054800f1c4d032e70c81b1171502ee3bc82e70f5902e66be8d1b19e102a63c382e70f8102260438089017202ec2b640a58f1a09ba046c5d51dfe13c427d84f91dfa2ccc37b83310ee100c662482748027120c64e80cb0902387c4ee89330bd6004c0fa8031047e1212018c5eb068e046413a83c1014a1402009c34f011a327424180cb13ba24cc00980a9024210a42408233019a39dc6b680bb07da2d6c18c8030819b10a464e80cb011a120c499848108ce11ac1f685d51e1a140a046c429193a120c06589dd1266004c054837b028e023423540a99e3a11b478f837b028e386a029c02f0151004e46e80cb1266120c64e84290026) (q (ReplayFast.packedGroup 6 0x9f41ec81af01de287c01c80f8804b0044001800b145e2abc5638a9b08d208a431b8fca80230094001854f0052082c0088a2f143a152c51a8599009e015412681f9127900462a78029004a000c008854b04160db401a80370b322a84586822b007209140238afd08ea337a023c5c314fa236a01bc05504562a7401b80438bd2170c7ee89de806b2c2457b8a9b04fe08ac01c80350c3a18943538683189e034457f8929148500462a7802904160094001854b0022012457b40118022002c001846900862bf45798aa118a231b401a404384fe1664027805504562a5c54a8c510d5e1a0c17282a48053092c0128003001616bc2f385b1005228bc2a58a350b322894023804306da287413a826f146201fc49481e7141615a41658d830009011e517859904fe28ac06f8a2918a230843574029804a000c02e804715ee152c57e859900aa08ac5688a97008602640148ae914822b7c53383a9035603da023c54b004a000c023837b00920f5c005800308d2014c66c8ace80a7002c3274049801611a45848c6b15d9011e00585e7008609d41378929008e2a6c57f803913d200d2023c04715422c0c01c803518da317a023c1e704fe166402a822b15322a4430282cb152606ac52e40258006002c2f38ac71446153c2a580d915862b340248063147a009413781e7157a0b2c55f8a61051606ac0848605008e2b02012c00b0006288c2a78ac30a962b345638063147a01245478ba90b5e179c122802b003600f41d080531f362b044948ac50ad2317c5f286a9156e19ac01240538016288c01c8003158e2b0c06c805306da2b041818c510d521ac43328627065607ec03740538006002c5638a2315860dec4948ac518be0c1c35480530d6a3f64347838680c7002c5638049151e179c0458275048a006c1d082591361012600580430132082c5608a3d04960272023c9291589010e02c8c7e806b08ac0964017989a01ba001c3730006002c2e1835d002e2a3c50e8a9715262a7406b805d06d209f40088a95060600d454f80470c3a1a9c60c8c4f1c2e0cfc54c844b08a60f9452e8aa10a962a2c114804303b21f341628a8d0822159c5964047801635445474035835e0f8c06687a2802f0d7400585ad0b62020c00b8a23144e28ac1b4806314520c0c0238225143e152c2fe8a3507ca0cfc6128035146611940d785f101c6142456c4047802e0da4514835d1456002c5118083008e287c7e586730d621e8c70b8a330122182a023ca2b06d228a41818063144e16b42d8854b0bfa28d41f2833f184a00d451984650be2113447f40358016288c00185b1008e040450d852301c602dc01a404787da000c2f485c30bce06840d581a71436285c50c80f11786148c08384a7083200d449b83ce802f0d740058039002e2b0c56f822b01ae09f4037861d18323f2c555854b15fa03f40238abb15f6021c149838b05f9005e1b4803900ba0d74041800b002e2b74560827d0456035c037861d0d4e30640248af11f962aa42a58af307ca38c4081860b0a462a02024c1af0091005e01c800b0606028c0298227157a2a942a58acd07ca0cfc35886270fc629ec0ad8a4f0f3a005c291844d1595014e01c800b00ea18743538c19067e014c1f28aa50a962b32051c30300720fec2d685c30456035c02a806f0c3a1a9c60c87a3067e0d041f284510c162f8402980a30a9617f428a89088147002c55980918a460bf2041c00b14622b2457c8369007208ac06b8aef00de0c0c30e86a718320cfc1f28b0d0a962ac4029c1d51b7901261f180f2808f06bc1f380f28023004451480471439000e1ae800300a500a600585e703be0b2c0f387bf0415000e2d883730092049c6c18127041600a4001800b0bce020c0b780a303be1efc0f38293058a0e2c3f589a30121028e093816f01e2002c2d785ad0b66179c2d8855507de0b5c6d781c70b2a1c2428282710fd620543f3840301232c2c4db8a588107002c61a40498006082c125800b01063e7c0a48a5f00922982041c0030016020c39c8a488107000c01483730b62020c6c18a6b14ce05bc00b80f10ff20fb429181b5179602e42824083829e01f600582fc80a7000c51583731c3228c40188a170292285400b844b089a28cc0dd82d9028500c670c85c308a6005c7088a148007000c56780590016170c2f3820b0232083419c83bf0061000e00585af0b5a170c08c8abd144a00ec1ae837315a22b5c02980030aaa08a46158b290c3a0f743538c1915a6385c0ec844b15721f342088cfe80a7002c55e80d70a9631ac56d4043845209ec10f8c2a807f23dc19088ee802300ec01c8a9480172bd40418db30016079c743400b81060bec05d80830bd216bc2d6800b0a12105c24881c91fba1ec429282ab014e0bcc272837706ba391405481bb0b2e066c0b7805319c6004401f8a3115622b9453582c7012100fe01f8a1f1456289c50b8a19050e010a01fc03f0146035453b8a8314fe296c537804383aa04d201fcca50c46198434981c508fe2a0c2298a5a802329c450e8a5d151629d454980fb01aa04ba005c2d9010600fc2d685b3001600441b2835d06ae15241b085fd0086038c16e87dd1f4a0eb42018a9e808728c45778b0515ca017406c8cd70c4203b2008c00b1012092c0cd80c50166020c008804301a601f420c8373074228c45778a8715f2) (ReplayFast.packedGroup 6 0x90c2998ced1a4601b42b980030bb200247d18057053201ec6ae88b680130004191801100063de42bc806d116e3944263800a80030004002c003107d0006000802b000622da000c00100061e7a000c003005a2d14348872d13de1cd430a85c70496000c0078009000a0b1400e8b831dd23c6c7728d2509a20a8414e80010eea0092000c6910e6a19d400182e705e21a5434b8667015a018402e8001001a081c117402d80f222ca002c6910e5a27bc00280111f2e15ec00e4005800a007602780031cd5001634887350c2a3b9400283fb0aea12e43d983cd03de060a004c0030b49001600180090009003e44180038006003c00e842b085a16ec0288427005602ac086872f0e02000c00d81f30a860c6c007801d0856004421485bf0836016c6d481111c1a00d4736401d8156000c00d800f00a2038408c82b5003a111c061401d9b8612dc065400f815600b4086872f0d961c040078055012a0c847338c9b0b420b0400e40558006006c001810d0e5e1c0400781f31afa2eb2016c003021a1cbc380801b03e635f40078e4900b5000e007805100de025c05582d900a200b4086872f0e0201540398e210a560a142ed800280e700ac01680ab021a1cbc38080510aea30bc6be8535017d01be05582d9021a1cd430a806f07f6003c17c82990b3e0152037c00f005602ac16c8051005a043439a86150cea1cbc17c8299054e01bc02a859d00e60b9c414857b105d01ce38082b31c4207f418d852b045a29cc1098dee80ab00b4055810d0e5e1c0402a81fd1afa2802037c5791ce616741e4805506360aca016c00f0156043408d80510e5e1c046d3831b0e1600b4699823b046a158c1be8445097212bc5a0402d805a014605582d90156176c028406b89560042031c215002100fe0f9801b00b201340fe803e80b312544cf4009889600ac00489c51016273c2e580590bbe1cbc39a87370d961b9430a86fb1d3e2f9c71789010afa15fc26181a301b62c7c07580ad13ca195434f84dd17e2324c788405988f227940098846801331f443a82e712bd00162bd8ee1000a272c1ff8008805f00dc0084003800600ba02bc0030149014e0018d188093000c74c404780060a3a021c003177500f60018eae8077000c0f44039807233042ba8121198215d421e4039897e0ccc24784410b6e24cc0e6403780062fba01ac11d00d500ce00185ec806312e400840298af6046a012c2f10d32039a00fc3fb0801005e2bc8fb4802b000c5de4011802a0b9c4c3801505ce263400880aa802b0054452401180220056428889f0056003c71b88a10b8e14b4642882280230434397870b05ce261c015800f1a6638dc08d82351f4e013a005c0030aea17b425e85a48007002c001816500f9002e001800b019e0bfa001c0110006002c00a8017003e288c55b8aa508d2301c0ec401f802e005400880030016179c01a820b0f7e074c0148469003e2abc6038fc6803f002c23485e70016082c3df81d3003e09c470c80770c3a30647e38024805300542f3800b006a082c3df81d304e2005c02a8011000628bc50f85991f8e28d433985490d6200f200bc0150022000c00585e70052082c1388017006628bc50f8a25144201840188037145615241a78361146a28c42cc8042806f0c6c51780df06760f5c628837b184a055c0b48bf9142e067c50d40318232170c5148fc106da24a44d98a2b146228b41d08c4f0062309450b86c1029e2cac50d40338bce002c10587bf03a6007c1388e1908d208a45578025954609e412585c3004a2aa466b861d0c4e19dc35386c7047231442ab8aab0a920d3c1b08ab5156216643958b39000a279c50586cf13ed00962e1835712522aac5568c5f024a1ac40128a4c802f00542f3800b002200a410587bf03a6007c1388e190006170c5638a23156e2a942348017158211544948ac518be04943588a4f004b189c6a4401780760a04105824b194d0056001800b004a082c0f08c470496083402c8015158e288c51e8b531581005600a802503c2083402c820b0496311c0088003002e08a45578a3b16a62aa200bc003004a311c0f0820d00b2082c1258a2f142628a466283a90c6210543638a2b0e56152451a4015804a311c00181e1041a0164019820b049600440058055002a015c00b8a2f142628a42cc8cc5146a10542a48a2a802f00dc557827b002d00de2cc803715522bcc039854915d100de4eb861d0c3e1a9c3158c51198a291c2a48a40802b002c5638a23147a2b0400a89d6804b002c01a8a8f00222a940ea8a230072000c2348ac7005201542e180250496330c10e82050c3a187c3538c190c7e086c6df82031f9a378c157854911ee2b0c66f8c510e26174420e8309181100d6008802900aa000c00585e7006a00dc5178a1f0b323f2c51a8673004a15243588275007b28ac6278c51137500de008802900aa00d4001800b0bce11a401b8aaf0b322ad4012854904ea2aac661861d0d4e317c6288aad12522aa201bc0110052015401a80391f96306430e8c2a806b00440018a1d15162a6c0398599152e15245504029805200d450e8229151500d6115860c8053002c5118a8f044e2a92012c0250022000c00580550052288c5478aa508d2087466182450b9618747118c191b7d00a62cc8029143a2a2c55080730a922a5a014c0df048a00ac01e8bb71ca2))) (q (q (ReplayFast.packedGroup 6 0xabc0078035006e023402e84331b46000201bc07d00220b9c00d803500ae01dc015801f0052090c2b98017006e0aa47bc858d00320b841398179008a07cc72986851cf900de03e802b006a007c1218019191d00d6018807d00f20b9c007801b00ba0054157805b011e0002018c01100f900ae039804e804f3ccc74181eb0011009603e80670012001c173808d01420a9c1548efd00b600742e985ff0bfa047c2618579019206e401a82e1046a0102011cdfb023e0e52008c88500ca008c3c180108047176c44283370016370c15a82d91cea0b4409b8d10802334cc0f98007046a00240088000803f0024014808100ae007c0118f390039008e699823513261d141338000803f015c04080290012006c00f801d13261d14380870b00023e9c0128ee70046016c01c800e804b01dc00581f31af9007e00f805680473694263841f0ab6008a00fc0090026003c00d8029000214b400f84c7083e008e78c80270129007e0048081005201dc00581f3003e0004296801b0b9e14fc37f89ef0be6130c4fd40218dc20002005c00b008a0b841218235000e021c004800100de004637082e70101002e00580b5018e0a9c11d82dd1bfa09bc33f826d0b7e17ac17c82fd0136053c010839b00d6319c2828169069e008a005c00b0022319c03d825f05b900460128053002a16fc2dc85bd056a319c37b8047006e00f4035400b800e010c15a8031005e16f400580590056178c2dc85bf007600f400885eb0efa09bc04982db01920c740264011800e010c2dc85bd005e002c15a80590b7e00ec01e802b002200fc064402b800200242de85b90b7e0a6437b8047007a00fc01580730af61674173871b00fe0acc02e403f863a01aa01ece731d161552018c0430b7a00c437b8d23007d00c601080430b7e00c401780110192026c01e806904d900466fe8009000e000400884ed04d900462df823505b60144008837d0fe2158c00982e70e22015402b805b00fe012a018c0310efa13b404d403f8042010c00382b500b200bc00482bd0b7216fc37b803d00be17ac015864d00e608d42bd803e80bf017c035406985b60142021c00700e6001c0218cf700120004173805d1cc61c0c09c404380b2001a00cc24305ba0aec15e8f7900d20fd417085730112010c00c80450116025c057408b81360084742404384860b7415e82e100d202cc0498d110086178a03fc00f0642016a039c2e700a9004e009807c80bf031c01d805e80c7000c03180511a4e00dc775406d80e6108c036407b804a00ca03cc079011601f400381cf1c5601fc38e807900f6045c24b859d0af23de4040407f802a045c02d87030582326c00040798222383459084f280df00040fe800500fd0046256801080a312c4008404d89660042024c38f002101160c0801080870e5c008403d8722004201bc4e1002100d627b8010805712dc0084025896a004200fc4310021006646e8018800f007c01b8011000e02340024007805600d400f8015008a01d400380c1004900ae478801f800a174c6798005009e01bc00f8045007a0024000852d00563d4438886bb07560c6c026808d00ea0afc499801080570014037803d001201e41c180b10021007e24b8005809e00ac037801f00220004024803d006a002400280bc8057007c008802b0aea00f400480510086011200fc01f006e01ba00fc3a1003d0126037802b000200f400480050a5a004c03a86b90022007e037801f013a004c03a842b0056012418d8d891a420114238809e809300ac000809d002601d42e6803d0122002200fc06f000200ac01a804d007a002402485eb014a01d42e6841d014611c4003801f186d02960378035000200f400480a500550126015800100de00d401e8009013a0124052c487008a0ffc20040a38a5a10ec2d586cd055a04e2024c07500920114003809f87fe0b5204ec5791ef2001204cc4cb17c10256028803d0011014604a8035083e131c000852d013201442e78f19180a1d1411a86e50e4a3af46ba40998af60ad46e18f1302f230c403a40959dce00e4037403d8ae6090c033802b002e019402885cf007a00447bc85330b1633b41be80950e8a17cc26184c709a6011403a82e1002a17647d18e7708da11ba04ac09500ce00aa04ac6e5007a00441218095008a3b0424c40958dca00f400882430ec600d47608cea807b0c8c01e400b8ae6090c6fe8d2300161d54326403d80ce3ddc2b98089048633ec6768397012a1ffc64780930bc6151c01e40958ae602241218d2300150246296853d1b3e1bfc1be89ef1a121fb2045c03505ce003a02cc2e7005100fe00086e1007e3a02000c00100b1021e00084e88103000404040838002027a03fc001048901f6000843c80f70004727404d8002013203cc0010f8501de000878880eb00044c04073800226ba037c00112c901b600089cc80c300044e8405d800220b202dc00110f5015e00088ac80ab000445f40518002255201ac00112e500b60008a10805700044d640298002230a012c00110b50076000889880370004436400f8002222a004c0010261001600089ad0052013a001c42b002100060028003000201b47bc85790012003c01c8323025603fc1928bfb116d003e000801b001b23742998119084e090c6768d230ae6002c3df8133094200ca005c10f0ded00260008f790af2) (ReplayFast.packedGroup 3 0x1102000c007001e01f43b18009000a006400a8011000214b402c801300c2005c37380268027001c00984c91a6e01b43a34019800e004c03a82e70039003e0038039001d005e0038013005a01c47a18ae0801f01f40028007002600c4041800f1ef215e401582e700ae0074014805b07fe0262007c07d000a00ac173801e801b00e4012400780fa001c00c807d005600d41738021003e15cc0148243002e004400d85cf00ae003c2998ced06fa00343758048803301f4015803505ce008400f80191d9d008601b82c100fa00d401285d300ce17f4046802f0bfe00242bc802303720b8411a8020806f01f400882e70036)) (q (ReplayFast.packedGroup 1 0xcc000857300f900060008007001e001447880030976122c6c4832f0f72018c042800b04d2178c0944005801e001c25d80330002000c24684f30aee) (ReplayFast.packedGroup 0 0xe0034003800f0976))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23991 : (runProg 6 (evenMask 217) (s23991,get4 s23991 0) p23991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h78 h84 h90 h93 h95 h96 h100 h115 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u51 := (R u115 Z2613 115)
  have u52 := (R u116 Z2666 116)
  have u114 := (R u116 (R u115 (R u100 Z2695 100) 115) 116)
  have u120 := (R u116 (R u115 (R u100 Z2698 100) 115) 116)
  have u124 := (R u116 (R u115 (R u100 Z2700 100) 115) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4616 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z884,(R Z5837 u124 124),Z884,Z884⟩,Z2045,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5013 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z6318,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2269,Z3547⟩,⟨⟨(R u65 Z418 65),(R (R Z5172 u84 84) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1659,Z6658,Z1659,Z1659⟩,Z2450,Z3776⟩,⟨⟨(R u93 Z641 93),(R (R Z5388 u90 90) u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1874,Z7418,Z1874,Z1874⟩,Z2833,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4912 u78 78) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z943 u51 51),Z5982,(R Z943 u51 51),(R Z943 u51 51)⟩,(R u57 Z2093 57),Z3353⟩,⟨⟨(R u7 Z304 7),(R Z5032 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1201,Z6398,Z1201,Z1201⟩,Z2330,Z3635⟩,⟨⟨(R u76 Z470 76),Z5212,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1729,Z6750,Z1729,Z1729⟩,Z2487,Z3830⟩,⟨⟨(R u7 Z713 7),(R (R Z5407 u90 90) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1924,Z7609,Z1924,Z1924⟩,(R u57 Z2939 57),(R Z4269 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4933 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,Z6074,Z1056,Z1056⟩,Z2183,Z3413⟩,⟨⟨(R u71 Z329 71),(R (R Z5055 u78 78) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u30 Z1305 30),Z6502,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R Z2396 u78 78),Z3691⟩,⟨⟨Z538,(R Z5302 u114 114),Z538,Z538⟩,⟨(R (R Z1789 u36 36) u51 51),Z6813,(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,(R (R Z2585 u54 54) u58 58),Z3880⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5480,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,Z1965,(R (R u121 Z2964 121) u125 125),(R (R Z4307 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4956 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,Z6190,Z1108,Z1108⟩,Z2224,Z3472⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R Z6578 u95 95),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,Z2429,Z3732⟩,⟨⟨(R u76 Z587 76),(R Z5369 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z6997 u28 28),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4059 u78 78) u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5772 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1993 7),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4554⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4686 u114 114) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5852 u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2055 u36 36),Z3321⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5018 u78 78) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z6338,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u100 (R u76 Z2277 76) 100),Z3568⟩,⟨⟨(R u65 Z427 65),(R (R Z5192 u84 84) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1675 1),Z6686,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2454,Z3801⟩,⟨⟨Z654,(R Z5393 u90 90),Z654,Z654⟩,⟨Z1899,(R Z7512 u28 28),Z1899,Z1899⟩,(R u115 Z2862 115),(R (R Z4116 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4917 u78 78) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z976,Z5998,Z976,Z976⟩,(R u121 Z2112 121),Z3372⟩,⟨⟨(R u7 Z315 7),(R (R Z5036 u78 78) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u96 Z1222 96),Z6418,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2339,Z3644⟩,⟨⟨Z505,Z5268,Z505,Z505⟩,⟨(R Z1734 u36 36),Z6759,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2506 u128 128),Z3840⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5415 u90 90) u120 120) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1937,Z7717,Z1937,Z1937⟩,(R u57 Z2946 57),(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4937 u78 78) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,Z6102,Z1072,Z1072⟩,Z2188,Z3424⟩,⟨⟨(R u71 Z333 71),(R Z5062 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),Z6518,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2405,Z3707⟩,⟨⟨(R u76 Z575 76),(R Z5318 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u115 (R u100 Z1794 100) 115),Z6835,(R u115 (R u100 Z1794 100) 115),(R u115 (R u100 Z1794 100) 115)⟩,(R u116 (R u115 Z2645 115) 116),Z3884⟩,⟨⟨(R u76 Z791 76),Z5708,(R u76 Z791 76),(R u76 Z791 76)⟩,Z1972,(R u57 Z3021 57),(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4962 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,Z6214,Z1118,Z1118⟩,Z2238,Z3495⟩,⟨⟨(R u71 Z365 71),(R (R Z5087 u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6602,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2434,Z3738⟩,⟨⟨(R u76 Z591 76),(R Z5373 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z7178 u28 28),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R Z2766 u125 125),(R Z4079 u78 78)⟩,⟨⟨(R u65 Z851 65),(R Z5790 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2007 71),(R u126 Z3205 126),Z4563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4714 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5872 u120 120) u124 124),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R u100 Z2067 100),Z3327⟩,⟨⟨Z270,(R Z5022 u78 78),Z270,Z270⟩,⟨(R u71 Z1165 71),(R Z6362 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u100 (R u76 Z2286 76) 100),Z3579⟩,⟨⟨Z440,(R Z5199 u90 90),Z440,Z440⟩,⟨(R u65 Z1695 65),Z6718,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2472,Z3808⟩,⟨⟨(R u30 Z660 30),(R (R Z5397 u90 90) u114 114),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1908,(R (R Z7588 u28 28) u95 95),Z1908,Z1908⟩,Z2866,(R Z4120 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4921 u78 78) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z6014,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,(R u121 Z2121 121),Z3380⟩,⟨⟨(R u71 Z319 71),(R (R Z5043 u78 78) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1250 57),Z6434,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R Z2346 u125 125),Z3651⟩,⟨⟨(R Z515 u12 12),Z5276,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1743,Z6782,Z1743,Z1743⟩,(R u57 Z2516 57),Z3860⟩,⟨⟨(R u71 Z733 71),Z5464,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1951,(R Z7754 u28 28),Z1951,Z1951⟩,(R u121 Z2952 121),(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4944 u78 78) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R Z6130 u28 28),Z1082,Z1082⟩,Z2197,Z3430⟩,⟨⟨(R u7 Z337 7),(R (R Z5070 u84 84) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1390 u95 95),(R Z6542 u28 28),(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2411,Z3713⟩,⟨⟨(R u76 Z579 76),(R Z5323 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u115 Z1808 115),(R Z6848 u95 95),(R u115 Z1808 115),(R u115 Z1808 115)⟩,(R u115 Z2651 115),(R Z3967 u124 124)⟩,⟨⟨(R u96 Z804 96),(R (R Z5750 u120 120) u124 124),(R u96 Z804 96),(R u96 Z804 96)⟩,Z1976,(R u57 Z3034 57),Z4335⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5002 u78 78),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1126 u94 94),Z6238,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2242,Z3505⟩,⟨⟨(R u71 Z369 71),(R Z5148 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1574 u29 29) u32 32),Z6618,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,Z2439,Z3754⟩,⟨⟨(R u76 Z595 76),(R (R Z5379 u90 90) u120 120),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z7275,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u126 Z2806 126),(R Z4094 u78 78)⟩,⟨⟨Z859,(R Z5800 u124 124),Z859,Z859⟩,(R u71 Z2016 71),Z3231,(R Z4582 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,Z5966,Z938,Z938⟩,(R Z2080 u120 120),Z3339⟩,⟨⟨(R Z294 u78 78),(R (R Z5027 u78 78) u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1182,Z6378,Z1182,Z1182⟩,(R (R Z2319 u46 46) u61 61),Z3611⟩,⟨⟨Z460,(R Z5204 u90 90),Z460,Z460⟩,⟨Z1706,Z6735,Z1706,Z1706⟩,(R (R Z2480 u46 46) u64 64),Z3826⟩,⟨⟨(R u30 Z669 30),(R Z5402 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1919,(R Z7592 u28 28),Z1919,Z1919⟩,Z2888,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4928 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,Z6042,Z1046,Z1046⟩,Z2151,Z3386⟩,⟨⟨(R u71 Z325 71),(R (R Z5051 u78 78) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R Z6454 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2382 126),Z3672⟩,⟨⟨(R u76 Z523 76),(R Z5296 u124 124),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1763 u114 114),(R Z6796 u28 28),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u121 Z2550 121),Z3864⟩,⟨⟨(R u71 Z746 71),(R Z5471 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1959,(R u121 Z2957 121),(R (R Z4302 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4949 u78 78) u90 90) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1093 30),Z6158,(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2210,Z3446⟩,⟨⟨(R u7 Z341 7),(R (R Z5077 u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z6558 u28 28),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,Z2425,Z3725⟩,⟨⟨(R u76 Z583 76),(R Z5363 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u100 Z1848 100),Z6987,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2735,(R Z4055 u78 78)⟩,⟨⟨(R u1 Z823 1),(R Z5759 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1986 7),(R u121 (R u115 Z3058 115) 121),(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z5009 u78 78) u120 120),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u7 Z1132 7),Z6302,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2254,Z3519⟩,⟨⟨(R u1 Z392 1),(R Z5156 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z6638,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128)⟩,Z2444,Z3760⟩,⟨⟨Z599,(R Z5383 u90 90),Z599,Z599⟩,⟨(R u116 (R u100 Z1864 100) 116),Z7398,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,Z2825,(R (R Z4099 u78 78) u114 114)⟩,⟨⟨Z875,(R Z5816 u124 124),Z875,Z875⟩,(R u71 Z2023 71),(R (R Z3235 u61 61) u64 64),Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4642 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z885,(R (R Z5841 u114 114) u124 124),Z885,Z885⟩,Z2050,(R (R Z3263 u95 95) u125 125)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5014 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),Z6322,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u100 Z2270 100),Z3550⟩,⟨⟨(R u65 Z421 65),(R (R Z5176 u84 84) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1663 1),Z6670,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2451,Z3778⟩,⟨⟨(R u93 Z644 93),(R Z5389 u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1879,Z7420,Z1879,Z1879⟩,Z2834,(R (R Z4110 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4913 u78 78) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z5986,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u57 Z2095 57),Z3355⟩,⟨⟨(R u7 Z305 7),(R (R Z5033 u78 78) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1203 u32 32),Z6402,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2332,Z3637⟩,⟨⟨(R u76 Z481 76),Z5213,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1731,(R Z6754 u28 28),Z1731,Z1731⟩,Z2489,Z3833⟩,⟨⟨(R u7 Z714 7),(R (R Z5412 u90 90) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1925,Z7615,Z1925,Z1925⟩,(R u57 Z2940 57),(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4934 u78 78) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1058 93),Z6082,(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2185,Z3415⟩,⟨⟨(R u71 Z330 71),(R (R Z5056 u78 78) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6506,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2401,Z3692⟩,⟨⟨Z545,(R Z5312 u124 124),Z545,Z545⟩,⟨(R (R Z1790 u36 36) u51 51),Z6814,(R (R Z1790 u36 36) u51 51),(R (R Z1790 u36 36) u51 51)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3881⟩,⟨⟨(R Z780 u12 12),(R (R Z5497 u114 114) u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1968,(R u126 (R u121 Z2997 121) 126),(R (R Z4308 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4957 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1109,(R Z6194 u28 28),Z1109,Z1109⟩,Z2233,Z3475⟩,⟨⟨(R u71 Z362 71),(R (R Z5084 u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z6582 u95 95),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2430,Z3733⟩,⟨⟨(R u76 Z588 76),(R (R Z5370 u90 90) u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u100 Z1853 100),Z7079,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4060 u78 78) u90 90)⟩,⟨⟨(R u65 Z845 65),(R (R Z5777 u114 114) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1995 7),(R (R (R Z3094 u28 28) u58 58) u64 64),Z4555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4689 u114 114),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z5860 u114 114) u120 120) u124 124),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,(R u100 Z2057 100),Z3323⟩,⟨⟨Z247,(R (R Z5019 u78 78) u124 124),Z247,Z247⟩,⟨(R u7 Z1149 7),Z6350,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u100 Z2279 100),Z3569⟩,⟨⟨(R u65 Z428 65),(R Z5193 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1689 65),Z6690,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2459,Z3803⟩,⟨⟨(R u30 Z655 30),(R (R Z5394 u90 90) u120 120),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1902,(R Z7527 u28 28),Z1902,Z1902⟩,(R u115 Z2863 115),(R Z4117 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4918 u78 78) u84 84) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z6002,Z982,Z982⟩,(R u121 Z2115 121),Z3373⟩,⟨⟨(R u7 Z316 7),(R Z5038 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6422,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R Z2342 u125 125),Z3645⟩,⟨⟨Z509,Z5270,Z509,Z509⟩,⟨(R Z1735 u36 36),Z6761,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2507,Z3854⟩,⟨⟨(R u7 Z722 7),(R (R Z5416 u90 90) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7742 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4941 u78 78) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,Z6114,Z1076,Z1076⟩,Z2189,Z3425⟩,⟨⟨Z334,(R Z5063 u84 84),Z334,Z334⟩,⟨Z1375,Z6522,Z1375,Z1375⟩,Z2407,Z3708⟩,⟨⟨(R u76 Z576 76),(R Z5319 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u100 Z1796 100),(R (R Z6839 u28 28) u95 95),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u116 (R u115 Z2646 115) 116),Z3885⟩,⟨⟨(R u96 (R u76 Z801 76) 96),(R Z5719 u114 114),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,Z1973,(R u57 Z3022 57),(R Z4312 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4963 u78 78) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,Z6218,Z1121,Z1121⟩,Z2239,Z3498⟩,⟨⟨(R u71 Z366 71),(R Z5092 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u30 (R Z1521 u29 29) 30) u32 32),Z6606,(R (R u30 (R Z1521 u29 29) 30) u32 32),(R (R u30 (R Z1521 u29 29) 30) u32 32)⟩,Z2435,Z3739⟩,⟨⟨(R u76 Z592 76),(R Z5375 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u100 Z1857 100),Z7199,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2767 u125 125),(R Z4082 u78 78)⟩,⟨⟨(R u65 Z853 65),(R Z5794 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2010 71),(R u126 Z3207 126),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4719,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z5954,Z917,Z917⟩,(R u100 Z2069 100),Z3328⟩,⟨⟨Z285,(R (R Z5023 u78 78) u114 114),Z285,Z285⟩,⟨(R u71 Z1167 71),(R Z6366 u95 95),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2295,Z3598⟩,⟨⟨Z447,(R Z5200 u90 90),Z447,Z447⟩,⟨(R u65 Z1698 65),(R Z6722 u95 95),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2475 u46 46) u64 64),Z3818⟩,⟨⟨Z663,(R Z5399 u90 90),Z663,Z663⟩,⟨Z1909,(R Z7589 u28 28),Z1909,Z1909⟩,(R u115 Z2868 115),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4922 u78 78),Z35,Z35⟩,⟨(R (R Z996 u28 28) u52 52),Z6018,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u121 Z2126 121),Z3382⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5044 u78 78) u114 114) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1251 57),Z6438,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R Z2347 u125 125),Z3661⟩,⟨⟨(R Z518 u12 12),Z5278,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u100 Z1749 100),(R Z6784 u95 95),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 (R u115 Z2544 115) 121),Z3861⟩,⟨⟨(R u71 Z736 71),Z5466,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1954,Z7827,Z1954,Z1954⟩,(R u121 Z2953 121),(R Z4299 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4945 u78 78) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1084 30),Z6142,(R u30 Z1084 30),(R u30 Z1084 30)⟩,Z2198,Z3441⟩,⟨⟨(R u7 Z338 7),(R (R Z5071 u84 84) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1391,(R Z6546 u28 28),Z1391,Z1391⟩,Z2413,Z3716⟩,⟨⟨(R u76 Z580 76),(R (R Z5324 u90 90) u120 120),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u100 Z1845 100),(R Z6851 u95 95),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u115 Z2656 115),(R (R Z4050 u78 78) u84 84)⟩,⟨⟨Z811,Z5754,Z811,Z811⟩,Z1977,(R u121 (R u115 Z3055 115) 121),Z4339⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5005 u78 78),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1127 u94 94),Z6274,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2243,Z3506⟩,⟨⟨(R u71 Z370 71),(R Z5150 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1578 u32 32),Z6626,(R Z1578 u32 32),(R Z1578 u32 32)⟩,Z2440,Z3756⟩,⟨⟨(R u76 Z596 76),(R (R Z5380 u90 90) u124 124),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z7287,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u126 Z2807 126),(R Z4096 u78 78)⟩,⟨⟨Z864,(R (R Z5805 u114 114) u124 124),Z864,Z864⟩,(R u71 Z2018 71),(R (R Z3232 u61 61) u64 64),(R Z4584 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4906 u78 78) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z940 u51 51),Z5970,(R Z940 u51 51),(R Z940 u51 51)⟩,Z2083,Z3341⟩,⟨⟨(R Z295 u78 78),(R Z5028 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1183,Z6382,Z1183,Z1183⟩,(R (R Z2320 u46 46) u61 61),Z3613⟩,⟨⟨(R Z461 u12 12),(R (R Z5205 u90 90) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1712,(R Z6739 u95 95),Z1712,Z1712⟩,Z2482,Z3827⟩,⟨⟨Z705,(R (R Z5404 u90 90) u114 114),Z705,Z705⟩,⟨Z1920,(R Z7593 u28 28),Z1920,Z1920⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4189 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4929 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1051 93),Z6050,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R (R Z2157 u46 46) u58 58),Z3388⟩,⟨⟨(R u71 Z326 71),(R (R Z5052 u78 78) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6466,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u126 Z2386 126),Z3677⟩,⟨⟨(R u76 Z525 76),Z5297,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1765,(R Z6797 u95 95),Z1765,Z1765⟩,(R u121 Z2551 121),Z3866⟩,⟨⟨(R u71 Z749 71),Z5472,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1960,(R u121 Z2961 121),(R (R Z4303 u90 90) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4950 u78 78) u90 90) u124 124),Z88,Z88⟩,⟨Z1103,Z6174,Z1103,Z1103⟩,Z2212,Z3469⟩,⟨⟨(R u7 Z342 7),(R (R Z5078 u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1490 93),(R Z6566 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2426,Z3726⟩,⟨⟨(R u76 Z584 76),(R Z5365 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u100 Z1849 100),(R Z6993 u28 28),(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2738,(R Z4056 u78 78)⟩,⟨⟨(R u1 Z825 1),Z5760,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u7 Z1987 7),(R u121 (R u115 Z3059 115) 121),Z4367⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5010 u78 78) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z6306,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2264 u12 12) u36 36),Z3521⟩,⟨⟨(R u1 Z398 1),(R Z5158 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z6642,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,Z2446,Z3762⟩,⟨⟨(R Z620 u29 29),(R (R Z5384 u90 90) u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u100 Z1866 100),Z7400,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2827,(R Z4105 u78 78)⟩,⟨⟨Z877,(R Z5817 u114 114),Z877,Z877⟩,Z2030,(R (R Z3258 u125 125) u128 128),(R Z4599 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4666 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z887,(R Z5842 u114 114),Z887,Z887⟩,(R Z2052 u36 36),Z3318⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5015 u78 78) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z6330,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u76 Z2272 76),Z3563⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1666 1),Z6674,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2452,Z3780⟩,⟨⟨(R Z647 u78 78),(R Z5390 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1893,Z7471,Z1893,Z1893⟩,Z2849,(R (R Z4114 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4914 u78 78) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R Z5990 u28 28),Z971,Z971⟩,(R u57 Z2099 57),Z3357⟩,⟨⟨(R u7 Z306 7),(R (R Z5034 u78 78) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1206 u32 32),Z6406,(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2334,Z3641⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5216 u114 114),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1732,(R Z6755 u95 95),Z1732,Z1732⟩,(R Z2503 u128 128),Z3835⟩,⟨⟨(R u7 Z716 7),(R (R Z5413 u90 90) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1928,Z7624,Z1928,Z1928⟩,(R u57 Z2941 57),(R Z4278 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4935 u78 78) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1064 93),Z6086,(R u93 Z1064 93),(R u93 Z1064 93)⟩,Z2186,Z3417⟩,⟨⟨(R u71 Z331 71),(R (R Z5057 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,Z6510,Z1341,Z1341⟩,Z2402,Z3694⟩,⟨⟨(R u76 Z573 76),(R Z5316 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u100 Z1792 100),Z6815,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u116 (R u115 Z2642 115) 116),Z3882⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5498 u114 114),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,Z1969,Z3018,(R Z4309 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4959 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,Z6202,Z1114,Z1114⟩,Z2236,Z3489⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5085 u84 84) u90 90) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6586 u95 95),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2431,Z3735⟩,⟨⟨(R u76 Z589 76),(R (R Z5371 u90 90) u124 124),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z7097 u28 28),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,Z2758,(R Z4062 u78 78)⟩,⟨⟨(R u65 Z847 65),(R Z5778 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1996 7),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4556⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4691 u114 114),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5862 u114 114) u124 124),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,Z2058,Z3324⟩,⟨⟨Z268,(R Z5020 u78 78),Z268,Z268⟩,⟨(R u71 Z1158 71),Z6354,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u76 Z2281 76),Z3572⟩,⟨⟨(R u65 Z430 65),(R Z5197 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),Z6698,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2461,Z3805⟩,⟨⟨Z657,(R (R Z5395 u90 90) u124 124),Z657,Z657⟩,⟨Z1903,(R Z7568 u28 28),Z1903,Z1903⟩,(R u115 Z2864 115),(R Z4118 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4919 u78 78) u84 84) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z6006,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u121 Z2117 121),Z3375⟩,⟨⟨(R u7 Z317 7),(R (R Z5040 u78 78) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,Z6426,Z1235,Z1235⟩,(R Z2344 u125 125),Z3647⟩,⟨⟨Z512,(R Z5271 u114 114),Z512,Z512⟩,⟨(R u100 Z1739 100),Z6779,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u57 Z2512 57),Z3858⟩,⟨⟨(R u7 Z723 7),(R (R Z5417 u90 90) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7743 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2949 121),(R (R Z4291 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4942 u78 78) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,Z6118,Z1077,Z1077⟩,Z2194,Z3427⟩,⟨⟨(R u7 Z335 7),(R Z5066 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1388 u95 95),Z6530,(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2408,Z3710⟩,⟨⟨(R u76 Z577 76),(R Z5320 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u115 (R u100 Z1797 100) 115),(R Z6843 u28 28),(R u115 (R u100 Z1797 100) 115),(R u115 (R u100 Z1797 100) 115)⟩,(R u116 (R u115 Z2647 115) 116),(R Z3911 u90 90)⟩,⟨⟨(R u76 Z802 76),(R Z5723 u124 124),(R u76 Z802 76),(R u76 Z802 76)⟩,Z1974,(R u57 Z3030 57),Z4326⟩⟩,⟨⟨⟨Z141,(R (R Z4964 u78 78) u124 124),Z141,Z141⟩,⟨(R Z1123 u94 94),Z6222,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2240,Z3501⟩,⟨⟨(R u71 Z367 71),(R (R Z5096 u84 84) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1571,Z6610,Z1571,Z1571⟩,Z2437,Z3750⟩,⟨⟨(R u76 Z593 76),(R (R Z5376 u90 90) u114 114),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z7217 u28 28),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R Z2769 u125 125),(R Z4086 u78 78)⟩,⟨⟨(R u65 Z854 65),(R Z5796 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2012 71),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z4566 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4730 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,Z5958,Z919,Z919⟩,Z2071,Z3335⟩,⟨⟨Z289,(R Z5025 u78 78),Z289,Z289⟩,⟨(R u71 Z1171 71),Z6370,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2316 u46 46) u61 61),Z3609⟩,⟨⟨Z450,(R Z5201 u90 90),Z450,Z450⟩,⟨(R u65 Z1703 65),Z6726,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2477 u46 46) u64 64),Z3823⟩,⟨⟨(R u30 Z664 30),(R (R Z5400 u90 90) u120 120),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1911,(R Z7590 u28 28),Z1911,Z1911⟩,(R u115 Z2869 115),(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4926 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z6026,Z1023,Z1023⟩,(R u121 Z2128 121),Z3384⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5045 u78 78) u114 114) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6446,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u126 Z2377 126),Z3663⟩,⟨⟨Z519,(R Z5283 u124 124),Z519,Z519⟩,⟨(R u100 Z1751 100),Z6788,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u121 (R u115 Z2547 115) 121),Z3862⟩,⟨⟨(R u71 Z740 71),(R Z5467 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1955,(R u121 Z2955 121),(R Z4300 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4946 u78 78) u90 90) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,Z6150,Z1088,Z1088⟩,Z2204,Z3443⟩,⟨⟨(R u7 Z339 7),(R Z5072 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1392 u95 95),(R Z6550 u28 28),(R Z1392 u95 95),(R Z1392 u95 95)⟩,Z2420,Z3718⟩,⟨⟨(R u76 Z581 76),(R (R Z5325 u90 90) u124 124),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u100 Z1846 100),Z6866,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u115 Z2665 115),(R (R Z4051 u78 78) u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5755 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1981 7),(R u121 Z3056 121),Z4355⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z5006 u78 78) u114 114),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1128 u94 94),Z6294,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2245,Z3512⟩,⟨⟨Z387,(R (R Z5151 u84 84) u114 114),Z387,Z387⟩,⟨(R u96 Z1649 96),Z6630,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2441,Z3758⟩,⟨⟨(R u76 Z597 76),(R Z5381 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u100 Z1862 100),(R Z7322 u28 28),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u126 Z2818 126),(R (R Z4097 u78 78) u114 114)⟩,⟨⟨Z868,(R Z5806 u114 114),Z868,Z868⟩,(R u71 Z2019 71),(R (R Z3233 u61 61) u64 64),Z4586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4910 u78 78) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u51 51),Z5974,(R Z941 u51 51),(R Z941 u51 51)⟩,(R u57 Z2086 57),Z3351⟩,⟨⟨Z296,(R Z5029 u78 78),Z296,Z296⟩,⟨Z1189,Z6386,Z1189,Z1189⟩,(R Z2321 u61 61),Z3632⟩,⟨⟨(R Z462 u12 12),(R (R Z5206 u90 90) u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1718,Z6743,Z1718,Z1718⟩,Z2484,Z3828⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5405 u90 90) u114 114) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1921,(R Z7594 u28 28),Z1921,Z1921⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4930 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,Z6058,Z1053,Z1053⟩,(R (R Z2159 u46 46) u58 58),Z3390⟩,⟨⟨(R u71 Z327 71),(R Z5053 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6494 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u126 Z2388 126),Z3689⟩,⟨⟨(R u76 Z526 76),(R (R Z5300 u114 114) u120 120),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1787 u36 36),Z6802,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3868⟩,⟨⟨Z758,(R Z5475 u114 114),Z758,Z758⟩,Z1962,(R u121 Z2962 121),(R (R Z4304 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4951 u78 78) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,Z6178,Z1105,Z1105⟩,Z2220,Z3470⟩,⟨⟨(R u7 Z343 7),(R (R Z5079 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R Z6570 u95 95),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,Z2427,Z3727⟩,⟨⟨(R u76 Z585 76),(R Z5366 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z6995 u28 28),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4057 u78 78) u90 90)⟩,⟨⟨(R u1 Z827 1),(R Z5768 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u7 Z1990 7),(R u121 Z3060 121),(R Z4546 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5011 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z6310 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2266 u12 12) u36 36),Z3524⟩,⟨⟨Z410,(R (R Z5163 u84 84) u124 124),Z410,Z410⟩,⟨(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),Z6650,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128)⟩,Z2448,Z3763⟩,⟨⟨Z621,(R Z5386 u90 90),Z621,Z621⟩,⟨Z1871,Z7412,Z1871,Z1871⟩,Z2828,(R Z4106 u78 78)⟩,⟨⟨Z879,(R Z5821 u124 124),Z879,Z879⟩,Z2038,(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z4610 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4668 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z889,(R (R Z5850 u120 120) u124 124),Z889,Z889⟩,(R Z2053 u36 36),Z3319⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5017 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),Z6334,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u100 Z2273 100),Z3564⟩,⟨⟨(R u65 Z424 65),(R (R Z5182 u84 84) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1672 1),Z6678,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2453,Z3782⟩,⟨⟨Z653,(R (R Z5391 u90 90) u114 114),Z653,Z653⟩,⟨Z1894,(R Z7491 u28 28),Z1894,Z1894⟩,(R Z2851 u51 51),(R (R Z4115 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4915 u78 78) u84 84) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,(R Z5994 u95 95),Z973,Z973⟩,(R u57 Z2102 57),Z3359⟩,⟨⟨(R u7 Z314 7),(R Z5035 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u96 Z1210 96),(R Z6410 u28 28),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2336,Z3642⟩,⟨⟨Z493,Z5267,Z493,Z493⟩,⟨(R Z1733 u36 36),Z6757,(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R Z2505 u128 128),Z3837⟩,⟨⟨(R u7 Z719 7),(R Z5414 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1931,Z7627,Z1931,Z1931⟩,(R u57 Z2945 57),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4936 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1067 93),Z6098,(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2187,Z3422⟩,⟨⟨(R u71 Z332 71),(R Z5058 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,Z6514,Z1358,Z1358⟩,Z2404,Z3696⟩,⟨⟨(R u76 Z574 76),(R Z5317 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u100 Z1793 100),(R Z6829 u28 28),(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u116 (R u115 Z2644 115) 116),Z3883⟩,⟨⟨(R u96 (R u76 Z790 76) 96),(R Z5508 u124 124),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,Z1971,(R u57 Z3019 57),(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4960 u78 78) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1115,Z6206,Z1115,Z1115⟩,Z2237,Z3491⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z6590 u95 95),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2433,Z3737⟩,⟨⟨(R u76 Z590 76),(R Z5372 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u100 Z1855 100),Z7104,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2761,(R Z4078 u78 78)⟩,⟨⟨(R u65 Z849 65),(R (R Z5786 u120 120) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1997 7),(R u126 Z3204 126),Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4710 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5871 u124 124),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,(R u100 Z2061 100),Z3326⟩,⟨⟨Z269,(R Z5021 u78 78),Z269,Z269⟩,⟨(R u71 Z1161 71),Z6358,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u100 (R u76 Z2283 76) 100),Z3574⟩,⟨⟨(R u65 Z431 65),(R Z5198 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),Z6714,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2463,Z3806⟩,⟨⟨(R u30 Z658 30),(R Z5396 u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1905,(R Z7578 u28 28),Z1905,Z1905⟩,Z2865,(R Z4119 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4920 u78 78) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z6010,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,(R u121 Z2119 121),Z3376⟩,⟨⟨(R u71 Z318 71),(R Z5041 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),Z6430,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2345 u125 125),Z3649⟩,⟨⟨(R Z514 u12 12),(R Z5275 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u100 Z1740 100),Z6780,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u57 Z2515 57),Z3859⟩,⟨⟨(R u7 Z725 7),(R Z5462 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7751 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2951 121),(R Z4297 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4943 u78 78) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z6126,Z1079,Z1079⟩,Z2196,Z3428⟩,⟨⟨(R u7 Z336 7),(R (R Z5067 u84 84) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1389 u95 95),(R Z6538 u28 28),(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2409,Z3712⟩,⟨⟨(R u76 Z578 76),(R (R Z5321 u90 90) u114 114),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u115 (R u100 Z1799 100) 115),(R Z6844 u28 28),(R u115 (R u100 Z1799 100) 115),(R u115 (R u100 Z1799 100) 115)⟩,(R u116 (R u115 Z2649 115) 116),Z3915⟩,⟨⟨(R u96 (R u76 Z803 76) 96),(R Z5742 u114 114),(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,Z1975,(R u57 Z3031 57),Z4334⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4965 u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1124 u94 94),Z6234,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2241,Z3503⟩,⟨⟨(R u71 Z368 71),(R (R Z5146 u84 84) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1572,Z6614,Z1572,Z1572⟩,Z2438,Z3753⟩,⟨⟨(R u76 Z594 76),(R Z5378 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u100 Z1859 100),(R Z7254 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R Z2770 u125 125),(R Z4092 u78 78)⟩,⟨⟨(R u65 Z856 65),(R Z5799 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2013 71),Z3211,(R Z4578 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4904 u78 78) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,Z5962,Z922,Z922⟩,(R u100 Z2074 100),Z3337⟩,⟨⟨Z292,(R (R Z5026 u78 78) u120 120),Z292,Z292⟩,⟨(R u71 Z1174 71),Z6374,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2318 u46 46) u61 61),Z3610⟩,⟨⟨Z459,(R (R Z5202 u90 90) u114 114),Z459,Z459⟩,⟨(R u65 Z1704 65),Z6731,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2478 u46 46) u64 64),Z3824⟩,⟨⟨(R u30 Z666 30),(R (R Z5401 u90 90) u124 124),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1914,(R Z7591 u28 28),Z1914,Z1914⟩,(R Z2875 u120 120),(R (R Z4182 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4927 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1044 u29 29),Z6038,(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2136,Z3385⟩,⟨⟨(R u71 Z322 71),(R (R Z5046 u78 78) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),Z6450,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2380 126),Z3665⟩,⟨⟨(R u76 Z522 76),(R Z5292 u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u100 Z1753 100),Z6790,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u121 (R u115 Z2548 115) 121),Z3863⟩,⟨⟨(R u71 Z742 71),Z5469,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1957,(R u121 Z2956 121),(R (R Z4301 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4948 u78 78) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1090 30),Z6154,(R u30 Z1090 30),(R u30 Z1090 30)⟩,Z2207,Z3445⟩,⟨⟨(R u7 Z340 7),(R (R Z5073 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1393 u95 95),(R Z6554 u28 28),(R Z1393 u95 95),(R Z1393 u95 95)⟩,Z2423,Z3722⟩,⟨⟨(R u76 Z582 76),(R Z5326 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z6961 u28 28),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,Z2719,(R Z4054 u78 78)⟩,⟨⟨(R u1 Z817 1),(R Z5758 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1984 7),(R u121 Z3057 121),(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5008 u78 78),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1129,Z6298,Z1129,Z1129⟩,Z2248,Z3517⟩,⟨⟨(R u1 Z389 1),(R (R Z5155 u84 84) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),Z6634,(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,Z2443,Z3759⟩,⟨⟨(R u76 Z598 76),(R Z5382 u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z7359 u28 28),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R (R Z2821 u114 114) u120 120),(R (R Z4098 u78 78) u114 114)⟩,⟨⟨Z873,(R (R Z5814 u120 120) u124 124),Z873,Z873⟩,(R u71 Z2021 71),(R (R Z3234 u61 61) u64 64),Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4911 u78 78) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u51 51),Z5978,(R Z942 u51 51),(R Z942 u51 51)⟩,(R u57 Z2089 57),Z3352⟩,⟨⟨(R Z297 u78 78),(R (R Z5030 u78 78) u114 114),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1195,Z6390,Z1195,Z1195⟩,Z2323,Z3633⟩,⟨⟨(R Z464 u12 12),(R Z5207 u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1720,Z6749,Z1720,Z1720⟩,Z2485,Z3829⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5406 u90 90) u114 114) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1923,(R Z7596 u28 28),Z1923,Z1923⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4931 u78 78) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1054 93),(R Z6066 u95 95),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R (R Z2161 u46 46) u58 58),Z3403⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5054 u78 78) u120 120) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u30 Z1293 30),(R Z6498 u95 95),(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R u126 Z2391 126),Z3690⟩,⟨⟨(R u76 Z529 76),(R (R Z5301 u114 114) u124 124),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1788 u36 36) u51 51),(R Z6808 u28 28),(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3875⟩,⟨⟨Z773,(R Z5479 u124 124),Z773,Z773⟩,Z1963,(R u121 Z2963 121),(R (R Z4306 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4955 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1106,Z6182,Z1106,Z1106⟩,Z2222,Z3471⟩,⟨⟨(R u7 Z344 7),(R (R Z5081 u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R Z6574 u95 95),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,Z2428,Z3729⟩,⟨⟨(R u76 Z586 76),(R (R Z5367 u90 90) u114 114),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u100 Z1851 100),(R Z6996 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4058 u78 78) u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5771 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1992 7),(R (R (R Z3092 u52 52) u58 58) u64 64),Z4553⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5012 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z6314 u95 95),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2267 u12 12) u36 36),Z3546⟩,⟨⟨(R u65 Z415 65),(R Z5164 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6654,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,Z2449,Z3775⟩,⟨⟨(R Z623 u29 29),(R (R Z5387 u90 90) u120 120),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1873,(R Z7413 u28 28),Z1873,Z1873⟩,Z2829,(R Z4107 u78 78)⟩,⟨⟨Z882,(R Z5827 u114 114),Z882,Z882⟩,Z2044,(R (R (R Z3260 u95 95) u125 125) u128 128),(R Z4614 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23991 ok23991)
