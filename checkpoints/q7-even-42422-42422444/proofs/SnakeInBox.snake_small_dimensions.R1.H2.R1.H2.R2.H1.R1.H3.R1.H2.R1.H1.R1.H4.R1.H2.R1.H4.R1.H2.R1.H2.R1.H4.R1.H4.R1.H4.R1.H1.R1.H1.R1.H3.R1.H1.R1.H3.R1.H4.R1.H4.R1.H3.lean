import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s20796 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053942375477051446) (lf 90117) (lf 90117)) (node (lf 6862972516324592599178) (lf 6493920523659648335884) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 16040845519) (lf 3522845)) (node (node (lf 1155085) (lf 1035940071326974024) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 7674566191972782178324) (lf 12550824099) (lf 12550824099)) (lf 12913288357382577569822) (lf 3359067)) (node (node (lf 14161240211) (lf 128650914381920) (lf 14161240211) (lf 14161240211)) (node (lf 96111964126363120197550110) (lf 7674638250666331865110) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1957999) (lf 98962489376779)) (node (node (lf 10671579287) (lf 7674539163777948139528) (lf 10671579287) (lf 10671579287)) (node (lf 56629748359235) (lf 909828290939273254) (lf 56629748359235) (lf 56629748359235)) (lf 17114783975) (lf 1026915281094344748))) (node (node (node (lf 1204359) (lf 8486367067296275890234) (lf 1204359) (lf 1204359)) (node (lf 11611185293) (lf 6272586616372495335436) (lf 11611185293) (lf 11611185293)) (lf 132505178595533) (lf 3244337)) (node (node (lf 647215) (lf 128649974775880) (lf 647215) (lf 647215)) (node (lf 11437512784544503578662) (lf 7305676346494193844244) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15369789635) (lf 3457381)) (node (node (lf 10134659209) (lf 891794097932124180) (lf 10134659209) (lf 10134659209)) (node (lf 9371810785588751548590) (lf 7305631313796454940698) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 140203907735727) (lf 105562176749632)) (node (node (lf 2885984291) (lf 7674584199774221926408) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 1071964475802632260) (lf 58829979607107) (lf 58829979607107)) (lf 140204310388959) (lf 98961684234292))) (node (node (node (lf 4630683653) (lf 1144016568389992506) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 7305676342096147333132) (lf 11745452199) (lf 11745452199)) (lf 12544308434414017740820) (lf 3522875)) (node (node (lf 7600842271574581133446) (lf 112158239785036) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953526455) (lf 7453367392674450538516) (lf 12953526455) (lf 12953526455)) (lf 1892455) (lf 3473779)) (node (node (lf 50031738707987) (lf 6493884492663606050824) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691323553) (lf 7010501426313609642016) (lf 106115691323553) (lf 106115691323553)) (lf 132507191877809) (lf 119856096542810)) (node (node (lf 56628540137507) (lf 7231916385199915925512) (lf 56628540137507) (lf 56628540137507)) (lf 1495239061920104516) (lf 3416479) (lf 8634103146174271488052))) (node (node (node (lf 1630343) (lf 1035933474257272896) (lf 1630343) (lf 1630343)) (node (lf 106114751766673) (lf 8781325800401094754324) (lf 106114751766673) (lf 106114751766673)) (lf 1558297154224275530) (lf 3457353)) (node (node (lf 10805715081) (lf 1144039658134208596) (lf 10805715081) (lf 10805715081)) (node (lf 105015911211163) (lf 828750302432985110) (lf 105015911211163) (lf 105015911211163)) (lf 1974503) (lf 3506557)) (node (node (lf 156132798791692) (lf 7305577260705321746440) (lf 156132798791692) (lf 156132798791692)) (node (lf 15235375299) (lf 936849888300892192) (lf 15235375299) (lf 15235375299)) (lf 2023603) (lf 819749695819005996)) (node (node (lf 1450149) (lf 8781505937789120135176) (lf 1450149) (lf 1450149)) (lf 7449747535) (lf 3211535) (lf 864791188845625398)))) (node (node (node (node (lf 155659) (lf 100063611977782) (lf 155659) (lf 155659)) (node (lf 8633913991695749628042) (lf 7305577262904345001996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 53331750395977) (lf 3162407)) (node (node (lf 774698310208405636) (lf 125351037141064) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1387172460461703204) (lf 7674584206371291693076) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1144036915530023070) (lf 3490139)) (node (node (lf 12147925139) (lf 1053967665184194660) (lf 12147925139) (lf 12147925139)) (node (lf 140200686117051) (lf 936849887629803542) (lf 140200686117051) (lf 140200686117051)) (lf 69826572574823) (lf 100064618414134)) (node (node (lf 14966579351) (lf 6493974564656153624584) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106338197510) (lf 936849888971980842) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16577781943) (lf 1144008871808794668))) (node (node (node (lf 1335435) (lf 1026922976333332538) (lf 1335435) (lf 1335435)) (node (lf 3288719399) (lf 7305604284502109274124) (lf 3288719399) (lf 3288719399)) (lf 1080978823360118928) (lf 3424565)) (node (node (lf 1302673) (lf 1080989262411497544) (lf 1302673) (lf 1302673)) (node (lf 105015777091751) (lf 7453277320681902964756) (lf 105015777091751) (lf 105015777091751)) (lf 15504007331) (lf 3391851)) (node (node (lf 1319063) (lf 891800695001890848) (lf 1319063) (lf 1319063)) (node (lf 9371806279240076607646) (lf 7305676349792728727578) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 9372026984762366017742) (lf 9328820296)) (node (node (lf 12013854883) (lf 7010510420318724866056) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 936859785516154954) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140204243271870) (lf 918833288083767348))) (node (node (node (lf 13221601413) (lf 9371981919621785370682) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 855785093665898508) (lf 16040452263) (lf 16040452263)) (lf 1728663) (lf 3375425)) (node (node (lf 3288473613) (lf 8486529206778466173004) (lf 3288473613) (lf 3288473613)) (node (lf 1581241) (lf 7674737328758622568468) (lf 1581241) (lf 1581241)) (lf 16040911015) (lf 3424633)) (node (node (lf 837756402512576650) (lf 7453115184498247565320) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4765294659) (lf 6494001599448057430048) (lf 4765294659) (lf 4765294659)) (lf 958563) (lf 131950455947360)) (node (node (lf 10847144912193109417990) (lf 8781442887394336833544) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 114912724082885) (lf 3383707) (lf 1035926878395613236))) (node (node (node (lf 9740205138888510980100) (lf 105561170116672) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8855301943827497320592) (lf 7010456383720266088468) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 122610245066955) (lf 3293515)) (node (node (lf 14027202705) (lf 128650914381908) (lf 14027202705) (lf 14027202705)) (node (lf 1532077) (lf 7231862349700968775702) (lf 1532077) (lf 1532077)) (lf 61030076604459) (lf 3408255)) (node (node (lf 4228128799) (lf 8781316786604770230280) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 7453367399271520305184) (lf 55530505183301) (lf 55530505183301)) (lf 135255098540210) (lf 8633941012189639344172)) (node (node (lf 12416589961) (lf 8781532959386884407304) (lf 12416589961) (lf 12416589961)) (lf 6375989319) (lf 3326223) (lf 864791192066850870)))) (node (node (node (node (lf 548883) (lf 1035927977907241014) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 8781316788803793485836) (lf 24741897609229) (lf 24741897609229)) (lf 62128917192777) (lf 3309863)) (node (node (lf 253969) (lf 8053751880) (lf 253969) (lf 253969)) (node (lf 12148170917) (lf 7231871355800711905300) (lf 12148170917) (lf 12148170917)) (lf 1585320401457250336) (lf 3408225)) (node (node (lf 10256632915856606773254) (lf 1080990362460094566) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200686117039) (lf 7305793441184017317910) (lf 140200686117039) (lf 140200686117039)) (lf 110621361578709332299202606) (lf 864793392365174842)) (node (node (lf 4362346513) (lf 7305631303900850290696) (lf 4362346513) (lf 4362346513)) (node (lf 44535120453701) (lf 882806693846089776) (lf 44535120453701) (lf 44535120453701)) (lf 206716307161204) (lf 8633895980591412068404))) (node (node (node (lf 1597603) (lf 1144016568389795898) (lf 1597603) (lf 1597603)) (node (lf 4228243499) (lf 828750301761896460) (lf 4228243499) (lf 4228243499)) (lf 6107603027) (lf 3408183)) (node (node (lf 1433739) (lf 126451891093576) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925158) (lf 882806691967041556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1876069) (lf 3285391)) (node (node (lf 1220745) (lf 936853183950094398) (lf 1220745) (lf 1220745)) (node (lf 175926223028256) (lf 909828290133966874) (lf 175926223028256) (lf 175926223028256)) (lf 9372022478413690945710) (lf 125351037042699)) (node (node (lf 8338730055520019054755) (lf 7674593206973476683784) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206375243971) (lf 7674737351848366751806) (lf 129206375243971) (lf 129206375243971)) (lf 3162371) (lf 98964100251700))) (node (node (node (lf 1105927) (lf 981890277923422272) (lf 1105927) (lf 1105927)) (node (lf 62125695672337) (lf 7305766414088694906892) (lf 62125695672337) (lf 62125695672337)) (lf 2023623) (lf 3522881)) (node (node (lf 5435957257) (lf 119854821228628) (lf 5435957257) (lf 5435957257)) (node (lf 1414164371814629418) (lf 8191291198819703324692) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 131407143526567) (lf 3539321)) (node (node (lf 8043618172539877081226) (lf 5682263782215928414216) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 6644359235) (lf 7674593220167616217120) (lf 6644359235) (lf 6644359235)) (lf 974931) (lf 125353654681700)) (node (node (lf 15503646887) (lf 909828288926007304) (lf 15503646887) (lf 15503646887)) (lf 114362968260804) (lf 3260681) (lf 1080962874669400116))) (node (node (node (lf 106507) (lf 9371972915721065496640) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 6125039689778361270292) (lf 3959873587) (lf 3959873587)) (lf 122060489179290) (lf 3178833)) (node (node (lf 1812111379) (lf 119854821277786) (lf 1812111379) (lf 1812111379)) (node (lf 105565599989932) (lf 7231871356900223533078) (lf 105565599989932) (lf 105565599989932)) (lf 131407411962059) (lf 112159246352395)) (node (node (lf 6375596059) (lf 7231799291609604079624) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 7674755349754201849888) (lf 125907840311491) (lf 125907840311491)) (lf 958517) (lf 918828890037256236)) (node (node (lf 1400875) (lf 7674755336560062316552) (lf 1400875) (lf 1400875)) (lf 14027448519) (lf 3277079) (lf 1026920777310076982)))) (node (node (node (node (lf 1138821) (lf 1144014369366933558) (lf 1138821) (lf 1138821)) (node (lf 11611234469) (lf 828744804203675660) (lf 11611234469) (lf 11611234469)) (lf 101553310987325458780586000) (lf 3309867)) (node (node (lf 385035) (lf 1035947767908483144) (lf 385035) (lf 385035)) (node (lf 1499191) (lf 8781397857995132813332) (lf 1499191) (lf 1499191)) (lf 7181475939) (lf 3539297)) (node (node (lf 1237139) (lf 1144046255204139120) (lf 1237139) (lf 1237139)) (node (lf 140200551866527) (lf 6125039693076896153626) (lf 140200551866527) (lf 140200551866527)) (lf 132507192090799) (lf 102263910301754)) (node (node (lf 12953329823) (lf 8781370829800298774536) (lf 12953329823) (lf 12953329823)) (node (lf 1477224663142154308) (lf 909831590682116158) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 69826438225983) (lf 837768494790950964))) (node (node (node (lf 2483101701) (lf 102262635135034) (lf 2483101701) (lf 2483101701)) (node (lf 11879702699) (lf 7453205258689818394636) (lf 11879702699) (lf 11879702699)) (lf 14698569923) (lf 3391803)) (node (node (lf 1695879) (lf 139646433427528) (lf 1695879) (lf 1695879)) (node (lf 9076653868811560468630) (lf 1071957876316946452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1603345245796859940) (lf 3457393)) (node (node (lf 828750302433935496) (lf 5682227753418909384712) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953575609) (lf 7674737332057157451802) (lf 12953575609) (lf 12953575609)) (lf 202317723713584) (lf 112159515148364)) (node (node (lf 10773348927598900822020) (lf 7305676339897124077576) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 8634058124478226456714) (lf 3252619) (lf 1026919677798645812))) (node (node (node (lf 581639) (lf 1144019866924679232) (lf 581639) (lf 581639)) (node (lf 11216124835161333678096) (lf 7305586274501646270484) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14966907031) (lf 3227975)) (node (node (lf 9731940489) (lf 1035953265466703956) (lf 9731940489) (lf 9731940489)) (node (lf 12819325083) (lf 7674539171474529533974) (lf 12819325083) (lf 12819325083)) (lf 135805189808295) (lf 3391869)) (node (node (lf 2214764557) (lf 6493920521460625080328) (lf 2214764557) (lf 2214764557)) (node (lf 15235326147) (lf 7674638256163890004000) (lf 15235326147) (lf 15235326147)) (lf 679987) (lf 131950456012912)) (node (node (lf 12416589991) (lf 7231979435594699227144) (lf 12416589991) (lf 12416589991)) (lf 114362968211596) (lf 3195149) (lf 837769592691966006))) (node (node (node (lf 1155211) (lf 1080969471739166784) (lf 1155211) (lf 1155211)) (node (lf 12148170899) (lf 7010483405318030360596) (lf 12148170899) (lf 12148170899)) (lf 69825498701915) (lf 3424597)) (node (node (lf 14161191059) (lf 1080983765390327898) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244511) (lf 7231889371298733047830) (lf 35738356244511) (lf 35738356244511)) (lf 130857656139946) (lf 837768496066019380)) (node (node (lf 10805829787) (lf 828747002958528520) (lf 10805829787) (lf 10805829787)) (node (lf 1026932878448541828) (lf 7231889380094826070054) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8121147447) (lf 94566053740588)) (node (node (lf 90067113590792198824411146) (lf 5903624713299868942348) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14966972619) (lf 3244315) (lf 918834387595395126))))) (node (node (node (node (node (lf 155653) (lf 100063611879478) (lf 155653) (lf 155653)) (node (lf 8633859947400709554314) (lf 828743704692031500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1712209) (lf 3244321)) (node (node (lf 5167751181) (lf 1080976068271767624) (lf 5167751181) (lf 5167751181)) (node (lf 12550824083) (lf 8781370836397368541204) (lf 12550824083) (lf 12550824083)) (lf 17114587355) (lf 3391835)) (node (node (lf 7748434236364146507923) (lf 131949449314400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96114251527134608588390430) (lf 882806692101259286) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 62129856929895) (lf 98964099989515)) (node (node (lf 12819095707) (lf 6051252706886319079432) (lf 12819095707) (lf 12819095707)) (node (lf 56630151028807) (lf 936849888703545382) (lf 56630151028807) (lf 56630151028807)) (lf 2089207) (lf 8634112148975479734316))) (node (node (node (lf 1335431) (lf 864793391090106426) (lf 1335431) (lf 1335431)) (node (lf 792728653582860428) (lf 828747003226963980) (lf 792728653582860428) (lf 792728653582860428)) (lf 132505178579089) (lf 3309873)) (node (node (lf 81605370723245044590002182) (lf 8053850184) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578646) (lf 7674611227969055965204) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15369789603) (lf 3506533)) (node (node (lf 12416376981) (lf 720660610626617370) (lf 12416376981) (lf 12416376981)) (node (lf 9371810785588751548574) (lf 7305649328194964455450) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 140203773485287) (lf 5637734407)) (node (node (lf 2886000675) (lf 6272640657369000624136) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 936857586492899398) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140204310257855) (lf 1026919677798449204))) (node (node (node (lf 9463472261) (lf 1026922977675739194) (lf 9463472261) (lf 9463472261)) (node (lf 12819226795) (lf 7453250294686092181516) (lf 12819226795) (lf 12819226795)) (lf 1531287650685190164) (lf 3244351)) (node (node (lf 1187857) (lf 1144026463994544204) (lf 1187857) (lf 1187857)) (node (lf 1515703) (lf 7674728321559367811092) (lf 1515703) (lf 1515703)) (lf 61029808136231) (lf 3252619)) (node (node (lf 85232590957989897410068490) (lf 828739306377019400) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953460897) (lf 7231862355198526914592) (lf 12953460897) (lf 12953460897)) (lf 16174948529) (lf 1144034161448697946)) (node (node (lf 56628540203047) (lf 7305703361494888349704) (lf 56628540203047) (lf 56628540203047)) (lf 1495239061920104460) (lf 3449251) (lf 1026919679140855860))) (node (node (node (lf 1122313) (lf 105561170018368) (lf 1122313) (lf 1122313)) (node (lf 12953460881) (lf 6125012668180596998164) (lf 12953460881) (lf 12953460881)) (lf 1558297154224275482) (lf 3162443)) (node (node (lf 14026940553) (lf 1053968763756265556) (lf 14026940553) (lf 14026940553)) (node (lf 855786745484361882) (lf 7231844335302459260950) (lf 855786745484361882) (lf 855786745484361882)) (lf 1974501) (lf 3539325)) (node (node (lf 1302559) (lf 7453151213295266594824) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 7231979448788838760480) (lf 1613893) (lf 1613893)) (lf 1859795) (lf 819749698234925100)) (node (node (lf 12416491657) (lf 7453367386077380771848) (lf 12416491657) (lf 12416491657)) (lf 5302214727) (lf 3244303) (lf 864791189650931766)))) (node (node (node (node (lf 286731) (lf 1144014369366736950) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 7453151215494289850380) (lf 1417261) (lf 1417261)) (lf 62127843418185) (lf 3211559)) (node (node (lf 918813498284261508) (lf 126450682986568) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1387172460461703188) (lf 6272640663966070390804) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 53332689952801) (lf 3277151)) (node (node (lf 12147925125) (lf 1080989262948466788) (lf 12147925125) (lf 12147925125)) (node (lf 106115691372719) (lf 1071957876451164182) (lf 106115691372719) (lf 106115691372719)) (lf 69826438324327) (lf 981884783653765174)) (node (node (lf 14966841503) (lf 828750301493461000) (lf 14966841503) (lf 14966841503)) (node (lf 13893165251) (lf 7674701312056231444522) (lf 13893165251) (lf 13893165251)) (lf 2023607) (lf 819754093865517108))) (node (node (node (lf 1597579) (lf 1035930175722291258) (lf 1597579) (lf 1597579)) (node (lf 4228259887) (lf 6051252709085342334988) (lf 4228259887) (lf 4228259887)) (lf 131955422773392) (lf 3473717)) (node (node (lf 1433745) (lf 125352379449416) (lf 1433745) (lf 1433745)) (node (lf 135802505339063) (lf 7674638249566820237332) (lf 135802505339063) (lf 135802505339063)) (lf 15772442819) (lf 3441003)) (node (node (lf 1237129) (lf 855777395541000234) (lf 1237129) (lf 1237129)) (node (lf 1581121) (lf 828759098794573850) (lf 1581121) (lf 1581121)) (lf 9372026984762366017710) (lf 119855827861576)) (node (node (lf 15235080355) (lf 7231871349203642138632) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 999913478834339920) (lf 120410416455883) (lf 120410416455883)) (lf 140204243140798) (lf 1026919677798547508))) (node (node (node (lf 11074183301) (lf 1080966173204283450) (lf 11074183301) (lf 11074183301)) (node (lf 16040583343) (lf 882806691430170636) (lf 16040583343) (lf 16040583343)) (lf 1827015) (lf 3408193)) (node (node (lf 5435957261) (lf 1026932873280389196) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 8781541973183208931348) (lf 1531963) (lf 1531963)) (lf 16577781959) (lf 3449251)) (node (node (lf 981871590588432522) (lf 7674476113383164837896) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033730115) (lf 828753601639006240) (lf 5033730115) (lf 5033730115)) (lf 958547) (lf 9060679776)) (node (node (lf 88859811120685952352403462) (lf 855785093397463048) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 114912724082829) (lf 3178761) (lf 9371981916323250487348))) (node (node (node (lf 1188989885118226438) (lf 1144019866924875840) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1466419) (lf 7231817312605183361044) (lf 1466419) (lf 1466419)) (lf 122610245001371) (lf 3342667)) (node (node (lf 7674638256168252833928) (lf 1144042956669141076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1581237) (lf 7305649325995941199894) (lf 1581237) (lf 1581237)) (lf 1630363545429098570) (lf 3539327)) (node (node (lf 6375612447) (lf 5682272789415183171592) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 7674728328156437577760) (lf 55531042054213) (lf 55531042054213)) (lf 991349) (lf 864785694508711980)) (node (node (lf 1515697) (lf 7453376393276635529224) (lf 1515697) (lf 1515697)) (lf 7449731143) (lf 3162391) (lf 100061195862070)))) (node (node (node (node (lf 548899) (lf 9371981917422762115126) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 5903633720499123699724) (lf 26941055082509) (lf 26941055082509)) (lf 53331750363153) (lf 3326247)) (node (node (lf 385041) (lf 139646433132616) (lf 385041) (lf 385041)) (node (lf 12148170901) (lf 7305658332095684329492) (lf 12148170901) (lf 12148170901)) (lf 193520556703776) (lf 3440993)) (node (node (lf 1252017190627065862) (lf 1144040757646000230) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 140200686117023) (lf 8781532967083465801750) (lf 140200686117023) (lf 140200686117023)) (lf 132507192090855) (lf 102263910203450)) (node (node (lf 6510092321) (lf 7453205256490795139080) (lf 6510092321) (lf 6510092321)) (node (lf 40136939708425) (lf 891813893100847152) (lf 40136939708425) (lf 40136939708425)) (lf 25233924212) (lf 819754096281436212))) (node (node (node (lf 7158066364012550996100) (lf 918836586618650682) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228243495) (lf 7010483400919983849484) (lf 4228243495) (lf 4228243495)) (lf 1794259) (lf 3424567)) (node (node (lf 1695883) (lf 1144040757645852744) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925142) (lf 891813891221798932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1603345245797105732) (lf 3309935)) (node (node (lf 1515669) (lf 1071961172771455038) (lf 1515669) (lf 1515669)) (node (lf 1441187619047604256) (lf 936849887898239002) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1974385) (lf 9060679752)) (node (node (lf 1351717) (lf 8781397851398063046664) (lf 1351717) (lf 1351717)) (node (lf 129207314784459) (lf 8781587032269226901566) (lf 129207314784459) (lf 129207314784459)) (lf 3187075) (lf 1144013269855010868))) (node (node (node (lf 73735) (lf 1026926274868215872) (lf 73735) (lf 73735)) (node (lf 62126769446929) (lf 6124994653782087483412) (lf 62126769446929) (lf 62126769446929)) (lf 1630359) (lf 3547567)) (node (node (lf 3288604689) (lf 125351037239380) (lf 3288604689) (lf 3288604689)) (node (lf 1414164371814629402) (lf 8781587009179482718228) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 127008828350631) (lf 3187075)) (node (node (lf 2214813717) (lf 5903624711100845686792) (lf 2214813717) (lf 2214813717)) (node (lf 13356277955) (lf 7305676353091263610912) (lf 13356277955) (lf 13356277955)) (lf 974899) (lf 126452897874022)) (node (node (lf 8486322024707295297670) (lf 936849886690279432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 936861435992506508) (lf 3293449) (lf 1144013269855305780))) (node (node (node (lf 221195) (lf 1035933475465379904) (lf 221195) (lf 221195)) (node (lf 12282405043) (lf 6272613642368306118676) (lf 12282405043) (lf 12282405043)) (lf 120410617757850) (lf 3211601)) (node (node (lf 1812127763) (lf 1026940569861783642) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 7305658333195195957270) (lf 1564735) (lf 1564735)) (lf 131407411962027) (lf 9060483083)) (node (node (lf 4228112407) (lf 7305586267904576503816) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 882806693040783396) (lf 125907840311429) (lf 125907840311429)) (lf 2023543) (lf 1026915279752036396)) (node (node (lf 58827831877675) (lf 8781559980984648679432) (lf 58827831877675) (lf 58827831877675)) (lf 14966989007) (lf 3293463) (lf 1035927976699035702)))) (node (node (node (node (lf 1204357) (lf 864793387868880954) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 7305586270103599759372) (lf 95119232770189) (lf 95119232770189)) (lf 101553901283135817486237712) (lf 3457325)) (node (node (lf 385031) (lf 119854821228616) (lf 385031) (lf 385031)) (node (lf 30239992635415) (lf 6494019607249497178132) (lf 30239992635415) (lf 30239992635415)) (lf 7181492323) (lf 3375461)) (node (node (lf 1499287) (lf 666607519493423112) (lf 1499287) (lf 1499287)) (node (lf 140200551833775) (lf 828750302701420570) (lf 140200551833775) (lf 140200551833775)) (lf 140203907735783) (lf 1053944576715079738)) (node (node (lf 12953329809) (lf 6493992579054663139336) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 936853188446388286) (lf 1663051) (lf 1663051)) (lf 1720444884563640414) (lf 864790089333997620))) (node (node (node (lf 4630585349) (lf 1144016568389894202) (lf 4630585349) (lf 4630585349)) (node (lf 11879702695) (lf 7674566187574735667212) (lf 11879702695) (lf 11879702695)) (lf 14698569875) (lf 3440955)) (node (node (lf 1433759) (lf 1026932871938080844) (lf 1433759) (lf 1433759)) (node (lf 12416639157) (lf 7305766418486741418004) (lf 12416639157) (lf 12416639157)) (lf 15369789637) (lf 3482023)) (node (node (lf 1269787) (lf 5903588682303826657288) (lf 1269787) (lf 1269787)) (node (lf 12953575585) (lf 6125057710773940551712) (lf 12953575585) (lf 12953575585)) (lf 202317723467824) (lf 9060483156)) (node (node (lf 12148056227) (lf 7674611221371986198536) (lf 12148056227) (lf 12148056227)) (lf 8634058124478159274122) (lf 3318163) (lf 1035926877187604532))) (node (node (node (lf 1122439) (lf 918839885153534016) (lf 1122439) (lf 1122439)) (node (lf 12953460911) (lf 7453160227091591118868) (lf 12953460911) (lf 12953460911)) (lf 1108007568218308758) (lf 3260743)) (node (node (lf 10805715085) (lf 1053967664244621396) (lf 10805715085) (lf 10805715085)) (node (lf 12550824107) (lf 6051252714582900473878) (lf 12550824107) (lf 12550824107)) (lf 9076870067985174806694) (lf 3416479)) (node (node (lf 156132798840852) (lf 828743704423596040) (lf 156132798840852) (lf 156132798840852)) (node (lf 13624729795) (lf 855785095008075808) (lf 13624729795) (lf 13624729795)) (lf 13651122103079349665842) (lf 131950724448368)) (node (node (lf 1450151) (lf 7305766411889671651336) (lf 1450151) (lf 1450151)) (lf 1695823) (lf 3244301) (lf 8412553067204515938358))) (node (node (node (lf 1269899) (lf 1144019866925072448) (lf 1269899) (lf 1269899)) (node (lf 12550856883) (lf 7231844334202947633172) (lf 12550856883) (lf 12550856883)) (lf 12913153249393756454942) (lf 3473749)) (node (node (lf 10403111059) (lf 1144034160576233562) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956091) (lf 828759098526138390) (lf 69823350956091) (lf 69823350956091)) (lf 130857655943338) (lf 98965106786356)) (node (node (lf 10805829783) (lf 7231817306008113594376) (lf 10805829783) (lf 10805829783)) (node (lf 125357547602052) (lf 855785095410728998) (lf 125357547602052) (lf 125357547602052)) (lf 8523800679) (lf 1144008871808499756)) (node (node (lf 90068884478223274941366282) (lf 6051198665889813790732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16040714443) (lf 3375389) (lf 100062001266742))))) (node (node (node (node (node (lf 286725) (lf 1144014369366638646) (lf 286725) (lf 286725)) (node (lf 8633913991695816810634) (lf 7010429357724455305228) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 53331750412361) (lf 3277089)) (node (node (lf 81000834017446539126980612) (lf 112158239719496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6863008549520194945170) (lf 7231862348601457147924) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 17114587343) (lf 3440987)) (node (node (lf 1220629) (lf 139646433427552) (lf 1220629) (lf 1220629)) (node (lf 96114251522628260181950494) (lf 891813891356016662) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 69826572574827) (lf 98965375615028)) (node (node (lf 14966579355) (lf 6125039683181291503624) (lf 14966579355) (lf 14966579355)) (node (lf 12027628456416746422278) (lf 882806693443436586) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 17114783927) (lf 1035922480349102124))) (node (node (node (lf 1597575) (lf 102260219117626) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 7010456379322219577356) (lf 1433647) (lf 1433647)) (lf 131955422773452) (lf 3375413)) (node (node (lf 1187979) (lf 1035953265466703944) (lf 1187979) (lf 1187979)) (node (lf 105015777091763) (lf 7231916391796985692180) (lf 105015777091763) (lf 105015777091763)) (lf 15772475619) (lf 3539301)) (node (node (lf 1237141) (lf 855768599447978010) (lf 1237141) (lf 1237141)) (node (lf 9371810785588751483038) (lf 828753601236353050) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 140203773485263) (lf 9060384840)) (node (node (lf 11476967587) (lf 6494001586253917896712) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 999907981276201030) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203773386943) (lf 98964100153396))) (node (node (node (lf 13221568645) (lf 9371972912422530613306) (lf 13221568645) (lf 13221568645)) (node (lf 16040452267) (lf 828759097855049740) (lf 16040452267) (lf 16040452267)) (lf 1827027) (lf 3309887)) (node (node (lf 1140957193) (lf 981896877006602316) (lf 1140957193) (lf 1140957193)) (node (lf 12953526453) (lf 8781532965983954173972) (lf 12953526453) (lf 12953526453)) (lf 15504007367) (lf 3375481)) (node (node (lf 120409073901723) (lf 7231754255613330292744) (lf 120409073901723) (lf 120409073901723)) (node (lf 869299194036617376) (lf 7305649331493499338784) (lf 869299194036617376) (lf 869299194036617376)) (lf 132507124760752) (lf 125353386082400)) (node (node (lf 10846928735012479320070) (lf 7453277314084833198088) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1495237412451287052) (lf 3482023) (lf 9371972909123995729972))) (node (node (node (lf 1188959098322862084) (lf 1144019866924777536) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16174686353) (lf 6493947549655459119124) (lf 16174686353) (lf 16174686353)) (lf 1558297154224209946) (lf 3195211)) (node (node (lf 11879587985) (lf 126451891093588) (lf 11879587985) (lf 11879587985)) (node (lf 1581243) (lf 7305631311597431685142) (lf 1581243) (lf 1581243)) (lf 16108011748) (lf 3359103)) (node (node (lf 2214846491) (lf 7674512142180183867400) (lf 2214846491) (lf 2214846491)) (node (lf 55530505150531) (lf 7305766425083811184672) (lf 55530505150531) (lf 55530505150531)) (lf 1859763) (lf 837764096744439852)) (node (node (lf 1515685) (lf 7674728314962298044424) (lf 1515685) (lf 1515685)) (lf 6375989323) (lf 3260687) (lf 8412580088802280210486)))) (node (node (node (node (lf 548875) (lf 1026920778652483638) (lf 548875) (lf 548875)) (node (lf 26941055131685) (lf 7674512144379207122956) (lf 26941055131685) (lf 26941055131685)) (lf 62128917192781) (lf 3227943)) (node (node (lf 918828891648401546) (lf 128649974677576) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11363716796102272647188) (lf 6494001592850987663380) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 193520556818512) (lf 3318163)) (node (node (lf 98966046916740) (lf 1144039658134372452) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115691372703) (lf 7231979443291280621590) (lf 106115691372703) (lf 106115691372703)) (lf 110620845065368920025317422) (lf 100064618610742)) (node (node (lf 1318945) (lf 7010483398720960593928) (lf 1318945) (lf 1318945)) (node (lf 15503777987) (lf 7305793452179133595690) (lf 15503777987) (lf 15503777987)) (lf 206716307161204) (lf 819754094670823476))) (node (node (node (lf 1335443) (lf 1053944574500208698) (lf 1335443) (lf 1335443)) (node (lf 7449485359) (lf 6125039685380314759180) (lf 7449485359) (lf 7449485359)) (lf 131955422757008) (lf 3506485)) (node (node (lf 1695889) (lf 1144039658134208584) (lf 1695889) (lf 1695889)) (node (lf 135802505322647) (lf 8781442893991406600212) (lf 135802505322647) (lf 135802505322647)) (lf 15772442787) (lf 3457387)) (node (node (lf 1515671) (lf 1071950177655177258) (lf 1515671) (lf 1515671)) (node (lf 35738356162593) (lf 855785094605422618) (lf 35738356162593) (lf 35738356162593)) (lf 8855513644349823500462) (lf 9060483144)) (node (node (lf 12013887651) (lf 7305658325498614562824) (lf 12013887651) (lf 12013887651)) (node (lf 129206509478091) (lf 7305793463174249873470) (lf 129206509478091) (lf 129206509478091)) (lf 140203706269886) (lf 1035926877187506228))) (node (node (node (lf 13221666949) (lf 1144016568390189114) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 891813890684928012) (lf 1450033) (lf 1450033)) (lf 2023647) (lf 3440961)) (node (node (lf 2214731785) (lf 1053954471044661324) (lf 2214731785) (lf 2214731785)) (node (lf 34638576050203) (lf 7674755343157132083220) (lf 34638576050203) (lf 34638576050203)) (lf 15503777959) (lf 3473785)) (node (node (lf 981886983952621706) (lf 8781280757807751200776) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 5033746499) (lf 7231871362397781671968) (lf 5033746499) (lf 5033746499)) (lf 958515) (lf 9329115232)) (node (node (lf 12282290339) (lf 882806691161735176) (lf 12282290339) (lf 12282290339)) (lf 112713566560397) (lf 3211529) (lf 1053941276905127988))) (node (node (node (lf 9731907717) (lf 8634103152771341254720) (lf 9731907717) (lf 9731907717)) (node (lf 3691421747) (lf 7305604288900155785236) (lf 3691421747) (lf 3691421747)) (lf 122060489244874) (lf 3457357)) (node (node (lf 1204243) (lf 131949449314388) (lf 1204243) (lf 1204243)) (node (lf 1581229) (lf 7674584207470803320854) (lf 1581229) (lf 1581229)) (lf 1630363545429098538) (lf 100064618266635)) (node (node (lf 2080595991) (lf 5903633718300100444168) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 8781532972581023940640) (lf 55531042086981) (lf 55531042086981)) (lf 958565) (lf 94563637723180)) (node (node (lf 1515657) (lf 8191246156226359771144) (lf 1515657) (lf 1515657)) (lf 7449862223) (lf 3211543) (lf 981884780365283382)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053942376416755766) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351106279510458404) (lf 6051207673089068548108) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 62127843385361) (lf 3162411)) (node (node (lf 647185) (lf 119853210615880) (lf 647185) (lf 647185)) (node (lf 12148056213) (lf 7453232284685629177876) (lf 12148056213) (lf 12148056213)) (lf 1859683) (lf 3490145)) (node (node (lf 1252030384766599174) (lf 1080992561483350122) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 140200551866551) (lf 8191246163922941165590) (lf 140200551866551) (lf 140200551866551)) (lf 140203907735787) (lf 981886982677020730)) (node (node (lf 53330676293649) (lf 7674566185375712411656) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535120453641) (lf 936849889374634032) (lf 44535120453641) (lf 44535120453641)) (lf 3113076) (lf 837768491569725492))) (node (node (node (lf 872488965) (lf 102261024522298) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 7231844329804901122060) (lf 7449468967) (lf 7449468967)) (lf 1728707) (lf 3522871)) (node (node (lf 1302663) (lf 128650914381896) (lf 1302663) (lf 1302663)) (node (lf 9076626847213796245654) (lf 909828289731313684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1603345245797105700) (lf 3342703)) (node (node (lf 1319049) (lf 5460866824533992112136) (lf 1319049) (lf 1319049)) (node (lf 1441187619047604256) (lf 7305793443383040573466) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 62129856716849) (lf 9329115208)) (node (node (lf 55528894341157) (lf 828755799051681800) (lf 55528894341157) (lf 55528894341157)) (lf 129207314768067) (lf 3195139) (lf 8412697181293080428596))) (node (node (node (lf 188423) (lf 1035933474257174592) (lf 188423) (lf 188423)) (node (lf 11215908654132681342992) (lf 6272568606372032331796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 2023575) (lf 3162439)) (node (node (lf 5436088337) (lf 8053850196) (lf 5436088337) (lf 5436088337)) (node (lf 1414162721943142426) (lf 828747003898052630) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 135805726941351) (lf 3219847)) (node (node (lf 2214813709) (lf 6051198663690790535176) (lf 2214813709) (lf 2214813709)) (node (lf 13624713411) (lf 7231916398394055458848) (lf 13624713411) (lf 13624713411)) (lf 811091) (lf 126453166309478)) (node (node (lf 12416508069) (lf 999900281473581064) (lf 12416508069) (lf 12416508069)) (lf 114362968260748) (lf 3326217) (lf 837769591081353270))) (node (node (node (lf 352267) (lf 9371981922920320254016) (lf 352267) (lf 352267)) (node (lf 12550840499) (lf 6493974571253223391252) (lf 12550840499) (lf 12550840499)) (lf 999919527894007962) (lf 3342673)) (node (node (lf 10403094675) (lf 1035947769116541018) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 7674593214670058078230) (lf 35738356244535) (lf 35738356244535)) (lf 131407411765419) (lf 1053936879865249836)) (node (node (lf 6375596055) (lf 5903651732698609958920) (lf 6375596055) (lf 6375596055)) (node (lf 125358017388738) (lf 891813892295540772) (lf 125358017388738) (lf 125358017388738)) (lf 8523817079) (lf 1035922479140995116)) (node (node (lf 58827831894059) (lf 5534689831825006821388) (lf 58827831894059) (lf 58827831894059)) (lf 16040730831) (lf 3326231) (lf 100063611781174)))) (node (node (node (node (lf 1335429) (lf 864793388674187322) (lf 1335429) (lf 1335429)) (node (lf 11611234445) (lf 7674521151578461880332) (lf 11611234445) (lf 11611234445)) (lf 101553901350691461298487312) (lf 3178801)) (node (node (lf 385055) (lf 125351037239368) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 828755799856988180) (lf 34638307581975) (lf 34638307581975)) (lf 15504023779) (lf 3391845)) (node (node (lf 12282159251) (lf 101164197519368) (lf 12282159251) (lf 12282159251)) (node (lf 140200551833759) (lf 7010483408616565243930) (lf 140200551833759) (lf 140200551833759)) (lf 132507192058031) (lf 102263910498362)) (node (node (lf 105563922088080) (lf 828752500516749320) (lf 105563922088080) (lf 105563922088080)) (node (lf 58829979623499) (lf 891820490707484740) (lf 58829979623499) (lf 58829979623499)) (lf 1720444884563640382) (lf 864790090944610356))) (node (node (node (lf 1409392645) (lf 981886981401952314) (lf 1409392645) (lf 1409392645)) (node (lf 12819243183) (lf 828752500785184780) (lf 12819243183) (lf 12819243183)) (lf 1531287650685304900) (lf 3473723)) (node (node (lf 1695903) (lf 1035940071327039564) (lf 1695903) (lf 1695903)) (node (lf 12416639157) (lf 7674701299961603538964) (lf 12416639157) (lf 12416639157)) (lf 15369543845) (lf 3359091)) (node (node (lf 6107389979) (lf 6124949611188743929864) (lf 6107389979) (lf 6107389979)) (node (lf 106115691389105) (lf 6272631663363885400096) (lf 106115691389105) (lf 106115691389105)) (lf 16175194321) (lf 8053751819)) (node (node (lf 12148056197) (lf 828759097586614280) (lf 12148056197) (lf 12148056197)) (lf 1679437) (lf 3326211) (lf 98964100350004))) (node (node (node (lf 1237127) (lf 105559559405632) (lf 1237127) (lf 1237127)) (node (lf 16174686383) (lf 7674521155976508391444) (lf 16174686383) (lf 16174686383)) (lf 1794139) (lf 3293511)) (node (node (lf 11879456909) (lf 1080989262411497556) (lf 11879456909) (lf 11879456909)) (node (lf 12550758555) (lf 6125039690877872898070) (lf 12550758555) (lf 12550758555)) (lf 16175128805) (lf 3441021)) (node (node (lf 156132798840844) (lf 7010429355525432049672) (lf 156132798840844) (lf 156132798840844)) (node (lf 15235342531) (lf 882806692772347936) (lf 15235342531) (lf 15235342531)) (lf 2023651) (lf 139647305891960)) (node (node (lf 1515687) (lf 7453340364479616499720) (lf 1515687) (lf 1515687)) (lf 5436465223) (lf 3293453) (lf 8486340043499488362550))) (node (node (node (lf 1400971) (lf 981896874993221704) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 7305631310497920057364) (lf 12282388643) (lf 12282388643)) (lf 105785658228184424664121374) (lf 3490133)) (node (node (lf 14161207443) (lf 125352379449440) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956087) (lf 7231916392896497319958) (lf 69823350956087) (lf 69823350956087)) (lf 129207784521898) (lf 98962489376775)) (node (node (lf 12819112095) (lf 7305604282303086018568) (lf 12819112095) (lf 12819112095)) (node (lf 125358017388676) (lf 882806693175001126) (lf 125358017388676) (lf 125358017388676)) (lf 8523800631) (lf 981879284820557868)) (node (node (lf 90068884532267569981440010) (lf 6124985642184786214924) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14966972615) (lf 3440925) (lf 1026920777310175286))))) (node (node (node (node (node (lf 548869) (lf 981884782378696758) (lf 548869) (lf 548869)) (node (lf 8633913990596238000266) (lf 7231790286609372577804) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 62127843434569) (lf 3195173)) (node (node (lf 112709673787525) (lf 119852807913544) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482805) (lf 7305649324896429572116) (lf 1482805) (lf 1482805)) (lf 17114587295) (lf 3473755)) (node (node (lf 5704687637) (lf 1035953266674679908) (lf 5704687637) (lf 5704687637)) (node (lf 106115691405495) (lf 909828289865531414) (lf 106115691405495) (lf 106115691405495)) (lf 62129856929871) (lf 837769595577647158)) (node (node (lf 12819095703) (lf 6272613635771236352008) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 891813892698193962) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023655) (lf 1080958476622889004))) (node (node (node (lf 1204363) (lf 981886979388538938) (lf 1204363) (lf 1204363)) (node (lf 3288719403) (lf 7231817308207136849932) (lf 3288719403) (lf 3288719403)) (lf 114912791199888) (lf 3391797)) (node (node (lf 1187975) (lf 1053967664244621384) (lf 1187975) (lf 1187975)) (node (lf 101717107957927) (lf 7305703368091958116372) (lf 101717107957927) (lf 101717107957927)) (lf 15504007363) (lf 3359083)) (node (node (lf 12416458903) (lf 855771897982861344) (lf 12416458903) (lf 12416458903)) (node (lf 9371810785588483047582) (lf 7305658335394219212826) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 140203773485231) (lf 5637734411)) (node (node (lf 11476983971) (lf 828753600028393480) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 1071965575314260038) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 140204243271902) (lf 1144013269854912564))) (node (node (node (lf 10000375941) (lf 1035930176930496570) (lf 10000375941) (lf 10000375941)) (node (lf 12819226791) (lf 7305703363693911605260) (lf 12819226791) (lf 12819226791)) (lf 1728711) (lf 3350935)) (node (node (lf 2214731789) (lf 112158239883340) (lf 2214731789) (lf 2214731789)) (node (lf 1515701) (lf 7453376399873705295892) (lf 1515701) (lf 1515701)) (lf 16040911047) (lf 3408249)) (node (node (lf 120409073868947) (lf 7305541231908302716936) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 7674584212968361459744) (lf 1597507) (lf 1597507)) (lf 974965) (lf 126452897726560)) (node (node (lf 10847144907794593103878) (lf 7674638242969750470664) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1495239061920055308) (lf 3547567) (lf 8634112153373526245428))) (node (node (node (lf 9740205138888510980100) (lf 981890279936835648) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 132504104607889) (lf 828747003763834900) (lf 132504104607889) (lf 132504104607889)) (lf 1558295504352788506) (lf 3244363)) (node (node (lf 14027071633) (lf 1144040757645852756) (lf 14027071633) (lf 14027071633)) (node (lf 1532085) (lf 7674566193072293806102) (lf 1532085) (lf 1532085)) (lf 1925227) (lf 3383707)) (node (node (lf 2214846487) (lf 8191020976244990836744) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 7305793446681575456800) (lf 46734412161093) (lf 46734412161093)) (lf 1728691) (lf 864785692092792876)) (node (node (lf 1351817) (lf 8191237149027105013768) (lf 1351817) (lf 1351817)) (lf 7449731147) (lf 3293455) (lf 8486367065097252634678)))) (node (node (node (node (lf 286739) (lf 9371972910223507357750) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 8191020978444014092300) (lf 26941055131661) (lf 26941055131661)) (lf 62127843418129) (lf 3260711)) (node (node (lf 918828891447050372) (lf 131948912214088) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1387172460461588500) (lf 828753600833699860) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 193520556818464) (lf 3342687)) (node (node (lf 1237015) (lf 1053968764695822438) (lf 1237015) (lf 1237015)) (node (lf 140200686117047) (lf 7305766419586253045782) (lf 140200686117047) (lf 140200686117047)) (lf 110621361578709332567638062) (lf 100064887242806)) (node (node (lf 53330676293663) (lf 7231844327605877866504) (lf 53330676293663) (lf 53330676293663)) (node (lf 1035941177349128326) (lf 8781532978078582079530) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 206716307161204) (lf 8412535051706494795828))) (node (node (node (lf 1597587) (lf 102262635036730) (lf 1597587) (lf 1597587)) (node (lf 3154468903) (lf 6493974566855176880140) (lf 3154468903) (lf 3154468903)) (lf 1728595) (lf 3522869)) (node (node (lf 1302667) (lf 1053968763756265544) (lf 1302667) (lf 1302667)) (node (lf 7010591510958326464662) (lf 855785094202769428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8634112179769926238370) (lf 3162479)) (node (node (lf 1319061) (lf 130854232694894) (lf 1319061) (lf 1319061)) (node (lf 175926223028272) (lf 891813891624452122) (lf 175926223028272) (lf 175926223028272)) (lf 9372026984762097385646) (lf 125351037042695)) (node (node (lf 15235113123) (lf 7453232278088559411208) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 7674728344649111994430) (lf 120410282221763) (lf 120410282221763)) (lf 1148553160883421374) (lf 1053941275965423668))) (node (node (node (lf 7231862348606289805445) (lf 105558754000960) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 62126769446957) (lf 936849886958714892) (lf 62126769446957) (lf 62126769446957)) (lf 1826967) (lf 3506497)) (node (node (lf 3288473609) (lf 1080976068808933452) (lf 3288473609) (lf 3288473609)) (node (lf 32439015923739) (lf 8781559987581718446100) (lf 32439015923739) (lf 32439015923739)) (lf 131407143526599) (lf 3506553)) (node (node (lf 981886983751221386) (lf 5534689829625983565832) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5570617411) (lf 7305658338692754096160) (lf 5570617411) (lf 5570617411)) (lf 974947) (lf 139647037456480)) (node (node (lf 12282355879) (lf 891813890416492552) (lf 12282355879) (lf 12282355879)) (lf 114912724033677) (lf 3227913) (lf 9371999930721760002100))) (node (node (node (lf 1122437) (lf 1026926276210622528) (lf 1122437) (lf 1122437)) (node (lf 3959857203) (lf 7674539170375017906196) (lf 3959857203) (lf 3959857203)) (lf 122060489244826) (lf 3490125)) (node (node (lf 1543675923) (lf 139646433427540) (lf 1543675923) (lf 1543675923)) (node (lf 1482925) (lf 828753600967917590) (lf 1482925) (lf 1482925)) (lf 1630361895557480490) (lf 9060286475)) (node (node (lf 4228112411) (lf 828744803935240200) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150469) (lf 8191246169420499304480) (lf 55530505150469) (lf 55530505150469)) (lf 958549) (lf 94566053642284)) (node (node (lf 828759099600830600) (lf 8781541966586139164680) (lf 828759099600830600) (lf 828759099600830600)) (lf 14027448523) (lf 3227927) (lf 100062001168438)))) (node (node (node (node (lf 1106053) (lf 1080963974181027894) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 6124994649384040972300) (lf 97318390292645) (lf 97318390292645)) (lf 62128917192721) (lf 3195179)) (node (node (lf 253963) (lf 1026940568519524424) (lf 253963) (lf 253963)) (node (lf 828761849185206420) (lf 7674593213570546450452) (lf 828761849185206420) (lf 828761849185206420)) (lf 6913040483) (lf 3514795)) (node (node (lf 1252030385236402182) (lf 1144042956669255786) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 140200551866543) (lf 6051252716781923729434) (lf 140200551866543) (lf 140200551866543)) (lf 132507192090831) (lf 102263641866298)) (node (node (lf 10625756967207516225552) (lf 8191075019440519381000) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535120437257) (lf 891817192172601406) (lf 44535120437257) (lf 44535120437257)) (lf 2089087) (lf 837768493180338228))) (node (node (node (lf 1409359877) (lf 1026922976333430842) (lf 1409359877) (lf 1409359877)) (node (lf 7449600047) (lf 7305631306099873546252) (lf 7449600047) (lf 7449600047)) (lf 1728659) (lf 3359035)) (node (node (lf 1433735) (lf 131949449314376) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651826838) (lf 936849887495585812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13134604253569890156580) (lf 3408241)) (node (node (lf 1515681) (lf 5534653800828964536328) (lf 1515681) (lf 1515681)) (node (lf 175926222913568) (lf 7453376403172240179226) (lf 175926222913568) (lf 175926222913568)) (lf 202317723713616) (lf 139647037456456)) (node (node (lf 10773348923200854310916) (lf 7231889363602151653384) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8043708269824413548682) (lf 3227907) (lf 981883682867068980))) (node (node (node (lf 319495) (lf 105561169920064) (lf 319495) (lf 319495)) (node (lf 11216124826914795126800) (lf 7231799298206673846292) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14967005383) (lf 3211591)) (node (node (lf 5436219409) (lf 139646433230932) (lf 5436219409) (lf 5436219409)) (node (lf 12819325099) (lf 7305604289999667413014) (lf 12819325099) (lf 12819325099)) (lf 131407143297191) (lf 3375485)) (node (node (lf 1812111373) (lf 6124985639985762959368) (lf 1812111373) (lf 1812111373)) (node (lf 14161584323) (lf 7305703374689027883040) (lf 14161584323) (lf 14161584323)) (lf 811059) (lf 128652189565034)) (node (node (lf 1368229) (lf 1071957875511640072) (lf 1368229) (lf 1368229)) (lf 112713499443340) (lf 3178765) (lf 837769591886659638))) (node (node (node (lf 614411) (lf 1053947873974894656) (lf 614411) (lf 614411)) (node (lf 12148170915) (lf 828750302298767380) (lf 12148170915) (lf 12148170915)) (lf 1826911) (lf 3391829)) (node (node (lf 12013707411) (lf 1053962167626055770) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244527) (lf 828755799991205910) (lf 35738356244527) (lf 35738356244527)) (lf 130857656139978) (lf 94567329103916)) (node (node (lf 6375858207) (lf 6125012661583527231496) (lf 6375858207) (lf 6375858207)) (node (lf 112163408068740) (lf 936849888569327652) (lf 112163408068740) (lf 112163408068740)) (lf 8121147495) (lf 1053936877918912556)) (node (node (lf 58827831861283) (lf 5682263784414951669772) (lf 58827831861283) (lf 58827831861283)) (lf 13893198023) (lf 3195163) (lf 1144014369366540342)))) (node (node (node (node (lf 1597573) (lf 8412580091001303466042) (lf 1597573) (lf 1597573)) (node (lf 11879686285) (lf 8781325796003048243212) (lf 11879686285) (lf 11879686285)) (lf 101553901350691461298454544) (lf 3211569)) (node (node (lf 647199) (lf 126450683084872) (lf 647199) (lf 647199)) (node (lf 65424633159703) (lf 7231889370199221420052) (lf 65424633159703) (lf 65424633159703)) (lf 15772459235) (lf 3424613)) (node (node (lf 10805764245) (lf 666609718516678668) (lf 10805764245) (lf 10805764245)) (node (lf 7084410014100092207262) (lf 7231844337501482516506) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 140203907735759) (lf 105562176553024)) (node (node (lf 2617548835) (lf 7010501413119470108680) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 936856486981271620) (lf 58829979639883) (lf 58829979639883)) (lf 1720444884563509310) (lf 864790092555223092))) (node (node (node (lf 2483200005) (lf 102262635233338) (lf 2483200005) (lf 2483200005)) (node (lf 16040468655) (lf 7305658327697637818380) (lf 16040468655) (lf 16040468655)) (lf 1531287650685304852) (lf 3506491)) (node (node (lf 1695919) (lf 1080976068271833164) (lf 1695919) (lf 1695919)) (node (lf 12953526455) (lf 7305793440084505690132) (lf 12953526455) (lf 12953526455)) (lf 125909249589412) (lf 3424627)) (node (node (lf 50031738740763) (lf 6272523563778688778248) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389089) (lf 6493992592248802672672) (lf 106115691389089) (lf 106115691389089)) (lf 16175194289) (lf 9329115220)) (node (node (lf 15369412773) (lf 7010555456314998652936) (lf 15369412773) (lf 15369412773)) (lf 44535388921925) (lf 3350935) (lf 8486529193584326639668))) (node (node (node (lf 1368199) (lf 1026926274868314176) (lf 1368199) (lf 1368199)) (node (lf 11879686289) (lf 8191029990041315360788) (lf 11879686289) (lf 11879686289)) (lf 52232909840411) (lf 3342663)) (node (node (lf 14026940557) (lf 125352379449428) (lf 14026940557) (lf 14026940557)) (node (lf 105015911276699) (lf 6493974572352735019030) (lf 105015911276699) (lf 105015911276699)) (lf 1892581) (lf 3473789)) (node (node (lf 156132396138508) (lf 7231790284410349322248) (lf 156132396138508) (lf 156132396138508)) (node (lf 14161633475) (lf 891813892027105312) (lf 14161633475) (lf 14161633475)) (lf 2023635) (lf 810742498980167724)) (node (node (lf 1368201) (lf 7674701293364533772296) (lf 1368201) (lf 1368201)) (lf 6376005711) (lf 3162383) (lf 837769594302578742))) (node (node (node (lf 1663115) (lf 1026932871938015304) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 7453205263087864905748) (lf 12282388627) (lf 12282388627)) (lf 12913288357932668928030) (lf 3539285)) (node (node (lf 12013756563) (lf 126451891093600) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705591) (lf 7305703369191469744150) (lf 69823216705591) (lf 69823216705591)) (lf 1071985919098699946) (lf 98965106982964)) (node (node (lf 14966595743) (lf 7453178234893030866952) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 891813892429758502) (lf 1630279) (lf 1630279)) (lf 7986798647) (lf 94566053838892)) (node (node (lf 129205167022243) (lf 6272559594774731063308) (lf 129205167022243) (lf 129205167022243)) (lf 16040714439) (lf 3490077) (lf 1035927976699134006))))))
set_option maxRecDepth 524288 in
private def p20796 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b542da46078daa181a2cac6e30b291b0637085948d7b1b7c2ca455b8d82156a2dec6bd0ab500562de80148b6f16dc00a45b58b6a00522d8c5b1002908c6166816f04620c0261dc05718753166079805518b1320e2b88c8297ff01f45ff4c0180fa30020d2c07d03490ede03f83b6811f01e404741d380be074a104c07d0411080603e8200840701f4101420580fa08125e4c07d1791081e03e8206871f01841c7408b80f2022a044c0790111023603c808c829701ec0a5414980f605220a7c07b029d2ede02f8bb6997715fc5e64cb9895600ca30dc6bb0c3531be0678c6e996f01e41108088996b08ac069832d04a932ce2f78642996310cc23946458d1a19125c0cb81053a2c1a335c6470cd530de03d818519592f2e03e8bca8147028c29a8c36838f015c0e345e58bca028a657c0e907e20302656c0e919570fcc06045bf8b7e021212dc25b018132a612e80c0994f01d463b4ca58caa172a651c5f70cad327e60d819699230d3464841c98392028a61dc22f1875177e07485de8ccb195c32cc6d50cc9177e03e823901810ee603f83b880d3014c05185df0da6172c03480050c21178e05185df0bc61b4c36185cb0cb2327c1c243bb80fe0eea650c05f0476030264dc16f00e6326a64fc00700d1327614e8c4e993703cc64cc29d18ed325e01a80848bd317a405143058b320c1264ac0a30bbe1b4c2e580689927014c0894c9189d20ea220fc48b083d323e1678bcc987f177c0514c37986e0962308cc3f038d17762ee86109917014c6454c8d8b9e1882035c05300d5322e01c806498d703341148c4e98bb0cb412c4c4f80a631743468611038a003c0028c4e98bb014c2e985f318d5072662e81c89913014c08b4c878bde17e262ac015014631542da46198d1a18625f0c1870561197e323865e8b7f16fc05145e18bc2028a20fc0a3083e2f842ef4c85847a0c920fcc07503f11b6e37486398db618e260dc5ef0c05177634685dc8c9b1b2432645bb8b7619d22c7c58f0db3165436386db0db11a0e36d86828c6f306c31b46c98d961b222f3c5e7014519de36d8676990709bc14546498c9218da640c26f051315c41444c7f8ad615d42c74bbd977a165263ec27105fe0b4a63dc56b04de0b4c31b86e70d8a163a63cc3f50181036620084888087036402146158da61852306c6c30c19173e36185ce98df015c6374c7780aa317a63ac6e70c6d31be01b80648bb31b542ec4c399872095a5e6c55b0b2a2f3435e459f9846167a5eac56b17a9312625a855b18921a6a630cbed096907ee03a8057034631bc0fd860b0c2f1b5430b4c5d98c21832304c05718dd16fe2ef86d30bad010e03c8043011116ee05185bf0bd116ce30486110b6616ec2e5865d18b931ce2f180a298bb31740344c718d861962637c1a3038d31b61a6838898d70194001811098d3176436a861e98cf01fc632c3ef0181318e63180a298bf317c05145ef8d8617ba631c5ef18c31b0c2f14c5f8bca2fd408846238b76188a62ec007070d30ce03c8c328bd71b4c2f54c5180aa314262dc0550072033461ac065014630d42e54c4b9896182262cc16d0221315e36986088bef1b542fb46558da6195262ac6d50bc1314e1a08324829b01ec0a64c5181e616e605185e30b7217bc08945f18be21ac43074c4f82220194626c5eb18971b4c2e54c498dce1af261ec07d1879311e2dd8610988b1264621c4eb184330843534c418dd21aa636d86a8987f184405185bb0bcd30f612182049877068c0e24c39814630de30e8c358da6177a619c04701111ae629c85c58b8a1ae22e4c5750b921672618c57b185f308c2ce4bc388060f420a8c07b02a10c8e2ba8bc286430c8c05d83208c6b146c2d445c78b8e18d260ccc190c6d06a60d481ab0ad11b9660f848c8b931b942e486c50b1930b6169855908c52f566118bd49857046c15a4c298aee1632613c13d02b52f562ba859e8b83170436c8bd49817302c31b46278db6189a2e1c6c90b8619341974c2581ce0672611c6e51843172436bc6d70b29307e60886908c9317243244c1d8afa167a60dc5c90c920cc233cc6790b861b7636e859498331b9c3124beb851618a62ca8beb0c51305e0c98c158662304e3258c118b821b642ca46bf8d7e156a607c4230a89303636586788d031b9c3404c0b8dce1b12604c5c30c660a8a603cc030ad117f62fe8c058d9618a2601c02d005e12ba600c24304012ffe120820297fb0ecc1e84bfb891a10b636486cb0d25109621280ad08590a862be82fd0541086600d802f06ed06960d2821904012f7e1ad8bde97f31824369861c97ef196c5fac6b10be12fce1c784c5099615a25f8c0b3017200ca5f7c56d09722fb62ca869f17d71b2c36e4be9814e02d40ce4be78ed60ba44114be5817606725f1c34301ca09a25f0c6d30ce12f7e03f83f7076d2f6603f835517b12f761f88bdb80c20d4c1c74bd987920fbc1db4bd78b2a0cbc36c86db0c952ef636e85c30c521b642e086c717792f562b5859497a70e745e8c461179f16543408bcd8dce1b5a5e5c24504092f260d38200978f15ac2c784b50d8e1a7636d869c978b0e742334bc38b1e16743628bc18dce1b922c8c56b0af216425dfc56b177b16442a982889777093c29d4bb984e20bd41684bb7834e09040e94215849e08522c6c56b0b192ed62058411118d) (ReplayFast.packedGroup 6 0x151c2ca410f8df21d7409280af0e1e09c4058811f065229e40878740823f048c03c807b144a2cb408f8b5a8247049c091870a8ebb0bcc09286f9089e11542d5875c8a6f1af42e285369aff07cc16a84ed1af71ab431e475d8e1e0bfc3ae4d738d7a1a8425946b98d721af2604c6ad09d9127624e8568963b30842764a7980fe01ec524c433090611d2519c07f00fa3362512c07900f629223a1c49909691c2e03c807b0b8f28cc512410f821e3022092c6f9024a04b42e381291af5171e22a844f0e261be4087870b04e2171c17982ff0b561d0a2e3c5790b8d28ce6b98a7902ae28ca512ca25163935f62188bcf979e118a6bdc13d00f201ec58d8a2302b2299a2e3c2a30b1a171c3684c09827a0b4c604863a999309bc6644d7988560f5238cc26f17d51c5623c84628e2701fc03d8cb08e230bd460a46f98e0e01fc03d87190e221c742bc8449089e11d43898715086216343638677087e041c17586f89aef10c4688cd110db935d633c843c94d314542a2471985921c62512ca6902b228926b9c15302aa281238cc12d0e231c4438380af01620c7c38c8aaf815e02940ce4a49965a29240ab8aae8e3301e46b98b5b05ea1c625adca4902aa2d6a38ccd7300f21c640c98a3102ae049453b4d7380f62c6c596819305ea1c626b8c571182130c62858c309adf07cc36b8c7505a135b60d681af0ad1199603a82270bcd0ea61f1834d071219941d445b180ae067c2d84d6b87ce0d346b4c4c30711359e68483ba9acb01dc1f286969ac70324069893a9ac3060c17081489abf139c1014d5d8af616720bfc0e502fe030225bc499096d356e2b586d98db216426acc24f17ad329665283849aaf0ffc2d34d5581ce036c5064d53845208b454c44cf88960d742d384cf071d266e0f2899a9aa308f418f4d4f98ba176a4d0c1e51341353603e82430181352e07f82df02a2120c1904d4981de03cc4fb4d478b6a17326a2c64b0661350e01b80648b7301542dc4d41841e068c0fc4c6998d2095a69bc3f71a6d297e52f844b14b1318e0b38c63022d34fe0c182e104860c7a69ec2e1180134ee24b84b49893125c6244d3981ea052269bc35b071d34d6300815e9a6712cc355c69f0d5534c62b7867908850df62b886bc86eb0dd400f837c8a771af42e2853a9a5f18bc1444d2d8aca12fa695c479091d0f165f983c49a5319dc34e84b30aaa10f2693c5010b3534960df82969a47162c22d4d218b160aca68fc6bd0d5a13ba68ec273052d346e2c5811b056534662ba8d178ad6163a68ac49f09ed344e1d9846c9a23303421f4d0f84860c92686c6c70b191a4e34886930cee1b2421f85510b19342e2a784b28947128c2508032878710345f983c29a1310cc2374d078a420302682c64d0661340e083815e8bf731d42fd4d018c02165267fc6d704de31d416a4cfd8b060c2467dc4830b5533e636486aa99ef064c0ae46858d0a1b242c64cf580ae19746388c4718e6002c0e34cf380ee0f9c34b4387994a0e1a678c17f01ce32aa5fbc0550d862fdc088430184560cb41804cef894a13da652cca500cd031e0638993018a28e2063c0cd018e2522676c43308d933ae0c080fb029133a62c185a899cf14fc1344ce582e60a740884cb9895a32e2625c61703f930ee62581c697330a7407786e718752e065c08b9886af0d5c1bb4ce38a3e169a670c19f1916312c0e24c3381ba30ca66fc05d030e030266ec5250b4d336e19e831e843f087c0444cd98a2a13ea65ec22f034601d402b8c730bce183430c8cbc99af062c18f4cd5847a062c6564cd3894a13f228bc517018133461ab837a998b10046624ccf893e13f2662c5a51989333613782d099970fc4213463f8c7e1a242304cc985a6331e63a86d69837306c0894cc5849614ba661c32905ca0c9a660c20b0111326e64d831e997f18a41444cbd838a07f414c8caf85960c7a64dc24b0b4d325e2c185a6992716941258326992317c462c4c7b897a0dea636c68108c131ae165832b063d31762e7806498b7019461fc5cb0bd61aea1abc35906ae15a25f9c66f0d811b9e3078bf502210ade06f8088855f0abc2b082b68b7f01c42df461180ae18420e4c05703911b8e2bc8c7a8dc301845f945b380b216ca36fc16718b51b561158c5c8da701dc64846cb8466326a361c3e518d91afe0308cae8d77059c64946b582ce31aa359c071192d07ee11781fa80cb014c032406780a6019a25bc56d096d071602b81c4810b01c4042414380e6050a1c3c059070d0e9603b83a4870b01641c2438980b20e220e5c0570395044e02a8112822b015408a411780aa045a088c05502210e8e03b83a2874f01dc1d346b1881a0f02146c57105190a2e2b8828a851f15c414744438ade110a220c56f088110fe2b7843e83fb01d40fe43a980ee0ea22c9c56b0b2510f62b7843c897315b425c44b38ada12ca25ac56d09691abe36586be8c671b2c319469f8d961a7a2dbc6c30b6d1a5e3698c3e8b631b4c2d846638da61aba329c6d30cc5194632986508c83194c320462f8ca618ba300c6530c011a5634b86948d131a5c344467d8d2e19f2337c6970cdd17fe34b85fe8d5b1aec356466d8d7619b2330c6bb0cc11a8635d86a08b7b1b9c2de46a78dce1a9a323c6470d691a3e323868e8ceb191c33a468d8d1a1aca345c6b10d15181635886048b6b)) (q (ReplayFast.packedGroup 6 0x27b65d18393173d27a6202805f00ba009401080170046270c1c989e917562e0c5848b61173e113422280cd02ce0dec4f784b109762ddc2b480391916067c2e585cd0bd6181c35d8117037203cc14c829d050e2ccc14282df173527a61c980b9014e109c4f489ec93df009400b8c7a93db02e4053842b0726009400b8dd30172029c215805f00ba01445be8b0316ba36142a180cd02ce2e845c8806507d608d426185cf18e627ae6dc800d071127a60538017006a00e44f48a4b196e2dca4f4c025002e0dec1e784bd1479270e05c80a700c201745d18b0516be109c0668413165e03cc35d8bf50ba2019401a803b149a0f3c5ce4413816a008400b8d3905ce0432202c06100be017402d80250042005c01184130b8210144e78b7f160a2e946e389c3156604bc1bd844d088a2d7c25884bb097a059c2b48b750072322c0cf85cb0b9a17ac30386bb022e06e40798299053a0a1c597828505be2e5a4e1c40500c2170402d805d160a017c5bf84090826104405a810501de270c2e585cd0ba617ac2ec862319ca2e5c4f48a4d13d6369409c49eb80c2017c5bf80a7002e2e4c1148cc104ad27a602d8061139e02d401186b302b2055c1058b5f165e34f46d28b87041e2e4a4e1c05b00c2350c4e749ad935a2c840ab8a36935b05640a98a2892e3138c1bc440592e20e5c2e0840508261044030805d004a005c09989ad06f6270a4d6c9ad072e018402e89c392be2c4409b803701de316c5b349ad80c2017c02e8137135a2bcc5a78a93006e03bc62d49ad826e12f425d84b100c201740108023058a297c5728b1515d600dc2268445033e322c2b485cd0ba6181c31181b9050e26b458782a5050a0b7c4dcc15315ad26b6030805d0daa07ac57f42c58962018416289ad041626e403085cb0b9a17ac30381130006003c07781b7150d26b603089ad0b9626e66458d43150d26b60308051004617ac0898117001203bc079829d0d2e29b455d822f1a7a2a82162c137016a01840108023013a05cc0b6816716ca2d145908b6f089a1114670856905320b7c6a582c5050925ce14e823318c525c62e0805b00c227b44b88405082604cc09b89611322016c030805d12e6059c077805f135a02dc05a85b9046a08bc119822913de26e44ed89c30b4a0cf419282e102a625f24b8c05b00c201dc03989eb12fa1d662358dd68b8310444b887590b26170436349e7833e36da2e0c5c10eb1278e2ba858e92e30e441ca84050812104c02d8dd5139a279c02d839100ba0e544b881370266263c4af816701de044c2f6865913d211740a9897b08d6278c1a683a293d3016c02e897102ce017c4d580b9016a008424489e9029625ea4f4c0730d9631444ec82350b4a27a26ecc16d18a1375e05a80210295375601280171ba7138c1bd4dd1853a317a6e7cdcd12a624d40aa89509b9b373449d815712e937360ac815312711bc602d807100ee1bc44a183cd13a1372e11a822913ae14fc4de4387802600141c34dc9892e12ca4afc06112be0e541cb8abe92bf018402d89610722257a6e3c395072e2e726e2cc8b0b96070c34b47358e6a34ea373c6e703950cbe1978dc38ca21baa6e0c0ef0b7136fe08f8c829b0b02e40538d849b7b017c02e830f055d001e2e8865b072a0e140038066860305a41804dbb989a045a6dcc22919e936de11486108b6716cc0e34db5841236ce17482029b63067c6d7c235038d2fc65f8838e9b5b0ffc1c744ff894a13fa6d5c5a50a6136a61e68da786aa0eda6d2c0e51b470d040ce4da18b0a16a26cfc22d019231ca334c3a50a1a1a343344d9d88be050a4ddc07500e626ec1708980860b05dc11b83049b3710d41b085689a0b08bc0e5425182e604420fdc4c300ee13a40d18611038e07ec30982510c8e143231fcd050b25154e25285530aa218fa6ccc6ad09d518fe67784f9073607c431f82d08d0f1ab43434d978a3636562c085a69b27162c2b44d918aae0a326c7c36b1b1b12642594d8b8236162c6b841238aa2154c0914d898b0a0c3c2d54d71886611b469b845a9a670da425946a387660f5a1e0c49709660f04337c66f0d4534be24c8d3309d52fce23c84608d632fcc3584cd38a06126c2754c3b85fa0cc25e6c049011d2e3603f807d19a52d6e5d089d707262e9a093c571024d1d5624c84b50e6b34bc35247078e6a1c746ad87068e9b30ec0334735965a1bdc387827105921cfc2b78b8d16b61d543ab875b0e9a02cc052842b00fa362420887348eab01fc03e84fd092a12945e6857f0ea92d6e5968d7100fe01e45ad83d48c6b160431a4b8f85e616a25c6c07f00f610bc21884730e812de62b7827105fe35ba5adc6f7016201fc03e80290a7a13ec3ab81f316b61cd439f80b30056006403e84e109c61d541c7875106f60dac5c78b8d09862de26b8cb2d059235c26c4c1f3171135c639c873f0e9a02cc052802b003235c439a4d87882214da6c2c53d08551c3e596870e9b0715c46c0cc1f091d35c6213837708120d9c5cf4d3586da12ca5adc4e103a52cb62b58a7798221b1c2c94a678b1a35c43634a2594ee299c0aa8a028ebb12d4350862a8e1709b414546f9836a2f1a191c56b05fe0c8a33fcd350b29049e3148c80824b10c421f4123887e0a2c08fc62f0cfd043e05880af0df204943ae811f065229e4387874104e204f41698641021e) (ReplayFast.packedGroup 6 0x2a9a48ec0b900c201c403b8a091b522b1a209c13301e50e660f98bb88537018407981b70172029c02e8427079204cc52c8ac702ea0f9403080b9014e109c09983cf1412016c030896100e2017452c805f152602e4053842b00a2246c2a18aa681e703cc012801706f602e405383988373150c21540f380b606dc02f805d00a206e41f480f3156e274c5848b8302ea27bc0978b7716c200e406680650b9619542f581170d7600240088dc5071103ce0db81b900b60e544ad812f13160354245805b025e262c02e896f02ea009400b8377077a1bc448e805f134e0fa4028841312f225cc3a580f30536044c2e485f50d1e11fa0dcc06115662e8c097805b00c2273c0dc8b5e9237033c11487498d2e16e42e5800300c91d162618db08e77068c30846cd845e1822362c2131a9e1aca303c97d0bb70ba40a444b1814e02e42148025002e25c2222c0a7002e022a1c1c229033e084c1c14407814e005c04443838b7e02141c185db0c1a071a16fc05f00b608a411389a28373009400b837b09620334030805f00420e545bf89ef16ea00e40cf8c8b0b9a181c0dc828702190b165b3839516d506de0db874b05be101c3a385770b1a1b1c33b82c507261112162c2c5026606dc3a584070e8e15dc2c686c70cee0b7c02f805b134e130c4eb8d8513a60e44222c4430e75101e16f81b70e961bcc16280b9014e018402f805d00b601440128017080e11140998a5313aa25bc097837b0b0e262c26e84bb08561d2426d89d3082a14041ee8973139617242d2874e888b0b1416f84070172029c02d8445139a0e4449089d2888b04cc1624407804a005c22283950172029c03084e1085604cc4f642df858a0b7c030805b025e04cc4e78dc713850b7e0db82c505be009400b837b0de6018402f805d00b60144099812f139e2dfc5828b5f01a2059c4f78b751916172c27184df0bd61d243a38117080e371216fc2c5004a005c1bd80b9014e0b7c1ccc4e308550b7e030813317450b160db82df00c20e645648ab300c2016c4b080d112be017452c805f1526009400b89ef06f612ec162840709c61d22330c6c70cee110a30fca6d14fa05545044399836e0b7c20180b9014e10ac27184e10e8a1d1c3a585770b1a1b34330839906d61cea16fc2df07260e540db86c50c3e2b42362c0b9014e017c2158d85018e2ae454784c309c21d1a30fc395156e19a416481eb0c3e2aaa222c4df06f50b7e0db805b12ce1d2c379805f12ae01744a7891b12b602dc05a8051004a005c1a886c512ca257c1ee813706f611142268953097615a40b380d512e6318c628829b12ba0a644a889690b4a0b7c19446c580b629542dec13712a50d4602d805f12ae08a41a7c1eb12b10a6e261823518e631c41c4801106a20d3c63b829f053616342de86c48ea70d8c24a84bb09661d120dbc05b080a06dc3a9895b026e254c02d896514ab017402d894f02ce02e4053842b00be255c030896100a2150c6c2895912d2354c06983eb098629541c4800d002216e252ac65b18e22fd4639800902251d4e0db806100b61d4c09989ce8ea710140db80b9014e017c02d813313a6269c2158d850ea6275a529c05f00b604cc4d34753898613843a949e983d6271a0dbc1b7026627a2525c233193928f6314870a924313842154753947a1d4a0dbc405036e018449086e48deb0f2c50441b793d210140db466983ca2a2230fc05f152e08a4067819f00ba297405a81371502059c35a8c8b193a0a642e58abd18ae324c0e384c315a517760f58aaa836f0e4c0638ac300be2a5c02e8a5d004a005c011813706f627bc54084b1151203340b380391916067c2e585cd0bd6181c0f581170d7606dc555829d01e6082c1068abd14de34f455140c78172029c21383bd0856150c2998d8500be031c5488ac5154a0fac2ee866915820f2c1728a0700e22fa430f821303ca2a12334c05f1522130c11a83eb0172029c21383bd085614cc05b8023069a19a427384e91b662a7a2eec05f15222b14261823507d60ef429980b700461774560834d0cd2139c2748209153d177602f8a910a862a940678ac5046a0ef429980b700460f2c503807114a6080454f820f0c12177435940c7877a150c29983c9079e292c37a8a5514162b3c03883eb018d2956525807707c6031e5298137018d294e05a80a70042082c1768149033a187c53a8a0102aa299230fc05d00a2033c1148c3904ae187c2ec86b313f2059c4fa46f5816a029c02f805d00a200845468a53152a27f40678d5307c600d437a820b05da16fc0a4819d02da059c58c46f580be2a6454a80b70046080427d8a8b041e13a437a4a4b816a029c02f805d00a20ba4172819d018e29c45468a53152a27f406681671aa60f8c01a85bf02aa083c53182dd1515031e02e8051018e29845568a83159e2844067822902ce01dc1f180351869031e02e805b00a20fac52a80c714fe296c5548a0b02ce01c401a8a4a94ab130c11a83eb016e0174028802300ee0d3433484e709d2080c52a89ff153629cc01a80c502ce292e03285cf1b3d27a620280b9016e029c030805f004627a455b8ab3151e10ac21383930a660ef455883c91b0a2ad455c83e3069a08d4261866909ce13a46da8a9c93d304bc4f44a3d97f6164a514c06100be0e4c01d8b7f16be2e4c11a80cd00ca174c311819304b1))) (q (q (ReplayFast.packedGroup 6 0xd0605a8021079a0a6e527815717d20d0459941c1818e03cc1ca805d161203bc02f8b830b9a172c01b8051004a005c5d48077069a16c40fd8b77171212f41bc829b07a9045609985cd0bb2172c33180c7006e03cc05c80b7014e017c02e8023079e04545778a19084e10ac6c283bd079214cc2a18b0b010a2c1c57d83eb098608b428684e90416139c1018af6822b172c2f580c7006e03cc05c80a700be017407784270792044c08a8097013e05b40e08b31036e2e020e0c3bd0b96194c32a85cd00be01441a683a3071216d422e81c11bae2c92202c0ef0225086e0ba8112826703cc1c9805f16fa0e545cf85d30c46172c3318c57017202dc053806100b6008c2158d850a66150c5ad8b9107d6130c11682570c1214341058d5f170903ce06380b9016a029c030805f01e604cc2dd8b7f0436371c5d1842b1b0a14cc2a18ba7172608b40678c6f0ba6188c12c832b03390d061728148843703cc2dd8061018e00dc099805d160a16f45d180d101de017c5bf805b00a2008c1a08ba502ea0f7c20285db172608a463785cb0d2e01d40388073170e293459781ef043634f22edc5bb01e6031c02e8061160a03bc01b81330b7a2e8c0688341174a05d41ef8405016a029c6d1440580ba0184582805f16fe01441578b9704660a743768c5e868316ec03080f3018e00dc099805d160a16f45d1805f16fe11dc202874b0bb60d04179829d055e1c321a0c061172606345cb83410e420cd432685928bb716ec02f805b049a27bc0f745bd80c202e405a80a7079e10ac6c28a4d0a66150c5d380c500ca2e4c11685d30c4609641958c24879f029c00b83cf011516ee09b81328593093c19b413380c204cc5af82c903d62d5a164c0c700c201740998ae501de017c5a780f3016a008463782290b9618542f58ce516ca0b2451b89ad1ac205245a982cb1a810b2606380f30266018402e8ae501de017c5a78c6f0b9617ac67285d30c4608a406780a7002e022410582550662194403089290b2905a6066803718b504ce099834b02d2031c03082c90b76054c59c45bb81e6031c030805d080e0b1c16186ff0e1a1d2c4dc80cd006e01942e585eb014e018402f801701de054c0448b2705d23394371871685930d2c0b480c700c226b20b4c0f3019a018402f816502d2059c10e8a3f03d6291c35a82990592104c1148c9d14a1104e05b80b505b20c7a1a5c0c7020a088602e805b027108760ac80c682d3031c030805d02b2286a0b2c0b5014e008400b85db011104ce05a806100ba008410e816702ca05a456b8133161d087607980c7016a018402f805d0042056410e8a3f135a286c0a482d905ba29445cc8a40843b029c00b808b079e0f2c05380170112054c0668037016a018402f805d00a2008410e822105d2052459b8b2316522cd45938ad70696322c07781fb0b9903ce030805b018e273c09b80f31321101e24584048537029c00b821b011107ee03a81a30b6906de05a802102670b640a440f380c2016c0ac8947016a029c030805b0042005c0a986070111031e063829b01e6016c09b813314aa254a079c0b9014e0a6c2158427018e03cc0db806100be017402d8051139e269c4b789cd07d205d41a48d850a86372c5ad89bd09860e2432f841312860f2c4e8840703f608744da429b818e03cc030805b0536273c4e6839113a50a6e07980c702660a6a23fc06100b6263c4ca8391132111ee1c889b0883b252c1c88944882b27041c889c6882701c411480c90bd10a6e02d895f12c9031e030805f018e0a6c5bf813315250a6e063829b0826018409b813314f9104e0638061156604bc5af429b8172104c053842b0a660a6c01d80c7036e0184028818d019a05ac20a8d850a8601945d38a290b960fb411a86f30d2d10560b580cd0172029c213806100a204cc4908d8515960fb403285cb1aca1a5c56380710de9104e14d8397018e01845d1813315910e0e14e86b486a3084c042429b80c203cc0638b9d02662afa063c395072606dc1f480f30172029c030805f00b6014414d8175018e27b45be842b1b0a150c5ad8b910986033c4f5891a818f03cc1c983950266031a14dc05d160604cc52b40c7818e2b0a079c025002e0ddc079813305350d3e02f805b136203544c2429b869e06dc14d83e901e60d8c02f805d06a2031c52e8a9702ea0e0c50683cd159a07ac555807700a2246a1c1c363018e0ef42ee80c5006a017c54b8051070619a21a8c05b07d201744b2894f08fe0f241e7817512c624d405c80a70856016c02f895700a236142a1896912b235ac6388d9e869f06dc14d83e901e6016c1ca8413069e122c2de434f80b611fc25e895506a201744a78175077a014420a841d01ae0d3a20ec5bb0839105620a847a88ff01c403b8935079a258a23dc05b00be255c0cf835100ba253c0ba80510bd21a3c23f86110b2e14cc05c80b700b61304284852f12d1104e012801706f50a6e07981b700c20a6c2098ac908f6122c09b8a7c88f7018402d89611242017452c817507be034402f8a9300a2009400b847b123a31cc2f485cf0c1a19d44a88379077a107429984e5098207940e3819f150d254625e8c8b150d11ee22e806100b62584490805d14b205d41ef80d100a225442f4868f08f525460538061002e01c403b8a09158e0f34045492180be0184549822903d6) (ReplayFast.packedGroup 6 0x26244c98d6304520f8c1a681b902da05cc4ba898d0382195c6b5834a8383016c028802103f635844c341b980a2056401e808100e203bc02d802118be087c14e81fb131a261c6b08dcc82d304dc077805f00b605a41e78949127624f403b83e303d606e44a04169826e016c4ca89e900b627c41f1807700be26c407781b881970324012801706ee05a406483cd01960454011813700b60704038894b1276101c37941c181920f341de80cb022a008c09b80f3018e016c0e08995131224ec1ee80d7041e05d40b689970eb225d2107c03d00b6017c4c2822900a216fc1098340838303241e680cb022a031c07780f300be016c10e894b127a25041ee81b984520212099c46b0295032e1e4820e819304540118137018e03cc0b481330372032c06480b9014e109c1e5805b03820fac0ac8d851299070605c80a7084e0f2c0b3805f00b6056449e89410452034c6e040c98192016c19c80b9016e02d405384271b0a0f2c4cc83eb053e375c16c841308d60c9415585a6819303bc02d80c906920b1404f83eb022617cc3228301068607041a5cd8513310d0e02d8d851391070602f805b038236144d9430180b636144f041c1817202d4053805b00420a7418082cb02b2054c0a48427079624e2064c0b9014e016c4c781590192109a065c0f3022a04cc0dc8169004604dc06380ef00be016c02880cb03820f8c1a682c51356263c4e089d90452059c0698dd0858b03bc02f805b00a201041628985131a33942f685b5033e0d060f28982858b0104077805f00b6014416289bf134a33942f685b5033e266a162c04101de017c02d82c5135208ac04242c581a6059c077805b00a208a46398c5f0b6e0a740cf81e5133d070602f805b00a2264c4d789c513ba059c0698229053a317c1f58d8513e5069616b81a48197008c08a80c7016e02d419c80cb0382029c00b82e90111032e09b80ca810b059c04240cb8672032c1618412853f016c02f8985131225d46b1822902da37020dcc07300e201d405a805b004206e449c893f05ba05220dcc07300ee029c02d801702ca022c1e5897e82670454079805b026601c4039841d02ca26041c8897a826703cc08a8133004604dc23f8167018e03bc60d821f053e008c09b811508fe016c0b480f3082a034c0b383dd080e06e40cb429f80b601444f28349008216d40cf89a0843f17b408941b980b604540b480f3082a008c09b847f065a06e420e81330452034c0b380c7016a029c0288021002e087c1c889d902a602244bd820b0292358416589b7034607e430c866485370a6469f421f826e11fc19681330452034c0b3805b13be370419580b7016a016c4dd81c185860c7a0dcc115004604dc10e847e82d307ac011413380be016c23d89aa822b008c09b80f3018e0e4c0b4811502660f3c0dc81eb16a906e602f83cf169a02e40538051019e31bc11485cb084e36141e58b6d16d20594679816d163d04ce08a8169018e00dc011813700be04cc51681e5041e031459d83bd03d61b145a44133804607ac08a8169004604dc07980c7037204cc06280cf145d04ce10783c9026e02e40538133038214cc215420f8172029c2134133806e03bc517813303ca2cfa0e0c03701de31bc11485cb0ba6188c12b81c11472079403b834d0b6228aa0e0c0ef18de172c2f58ce5006e0084099820f02ae07945a08b3d1ac22c5a0dcc11501e60e4c0638037004604dc0778a35026607945a14115822a031a0b4c0f3018e008c09b811507260e5401b80ef00c2017c1628b5102d228ec0f28133168d05a60b481e5168d05a602f8b51006e01440cf8445079a07ac5b88b5900ee0d346a38c6e8267067c03880c51916172c2f58c570b62044c1c0809d038d045607781688197016c6e640c987962512042c0d30b71008e07980c700ba016c08a896f01de008c4e9839107ba27340dc8175038226f4099829b077a087c02d8115018e01744b780ef0046274c07983dd072227340dc8175038226f406485ed0bb20d2c02f89a7016e029c02889ef133a067c2da834d13a20f341a18943019602142dc820b1b9609a214dc05b022a008c4e980f307222734012801706ed087e08a805b01e6008c4e98391139a01c43788943077a11120e0c05b00ba25bc02f89a7004a005c11480d70b721bc41de83768373045402d80f30046274c1c889cd00be269c030805d13aa17043a581b90e1a0abc1798bd50e9e16942d189d7056a130c2b284db0e8d06e63a5805b13aa01744b7805f134e018414e829f13962f542c6874f0d8e16942d1869d13ae130c3a3875309b504ce01f81e11339008e08a8023019217d432f80f300b627341a4805f134e01846c28b5b07d635a2064c05b022a0324053805f134e01744b780c701de33944e580b506760672064c05b022a031c02e896f01de262c0b381128047031c02d805d022a25bc077805f134e03cc1e78943007a12c41de83c913a20f8c1a680230bda339409989cb02da06dc4bc402380e2017c02d89a7016e014401186590bb216d40fd83a5033e26d4273899d0406082c10b8085019226f2099c11500b6031c02e840512dd045608a80cf018a03cc1ca839302662e545c883cf148904ce05c80a70372045406280f3072a029c00b821f149d0456063803700ca04cc1a581150382031c0798395016a00841a084450535)) (q (ReplayFast.packedGroup 6 0xe6c38b857109d61c3446c44eb893206d427586ab0e851c5e3b987790eea126461486d399f213aa16cc8030ec21ff43ff8499036a1b4a108c2110b0603cc16c85aa8e1b126c62146d38aee2f1a24ec907101a126c3a2870a84230b94108849d10c63464432449d893a0844174839b0da615c438685b511d21af435686db09ba2392386c57111d61dec46b88ef0326165435e86dd1a2e194431786ad0d92153c19b84ef041a2efa369c2110da61eca354cc7f0d8e1aa436d84e10f5912761748211093a1b4c38c870d0ae216d438b470d8b6a1de2369c7b10b62278a24ec7b311d61dec38688e0842308441728753093a21ec1cd856f10ee1af435686db09ba21ca24ec769020e1d4c108856f0da61654317870b093a2022369c1070ade1b4a24ec27b09391da63a982110fa61f342b7839b0d7a1ab436d84dd0f911d4e36182110ade278c2b786dd0d9230a426e87ca893b10cc6c5858b09391bce2b78d7484230ba43a982110d861bca390c1b50a551bce083856f0e421f3c37982e50ed11f3e172886c8e43041c2b786d3120108461748753020e15bc3e782110dba301434f86f11239084610881070ade1b7460287208423041c2b7839b10021b7460282e504221bc43b542118ade1b7434f827b042224766c7876e90032004471c2e510dd200613d839b0f0208462b785950c021b746028107051e0a2c2ab8d1f03e208441068d0317ae04ec17982e28da7165430086d308f51f3e36187538ea61bb63e786ed0f991d761328ca88ea71d4c3ae856f0dba1a7c3d3cd8f0f491d762b787598dba1a7c4f18d8f0f4d1d4e2b787c513c61f0a3a7c1b509361bd23a5c8e31002236c0da84970deb1d7437a46fb91be15c436e8c0510061bec3bc47478afe15b42c747459b3218aa392c6a11b191c86385880c8e1b15c4386471f893206d425a47198b6a23a238bc8df0e1b06d435946ff8aee163a37dc1b50deb09b414446f3836a12f2378c1b5051d1bb62b789e28db7126c28584ea8b1312646b942ab8b120aaa1e2c08307891b562808c968c531b04314828b0cfa1564220436186c212ba369c13b1a1116fe1f785be878310241e046c5862a16142d546c3820e048e0918a668d671264630469d810233da343c5830ad119fe15f82ae8ceb15ac2b687c28cd700543994669802a1c7a05cc1830649009601280b88cc710d401946578afa0bf42ce40b981720eea329c1070c1315c438c454987f6091430442df85be15242a584ef0d0e119a16fc6d71a3e1a0416f464d8b02136a304c20900620eea0a5c18101f6052a303cd9b0775180e24b8d728beb15ec284859a8bbb10c424b826d1975176e2188bf28bb300cc14185cd886e15a22e0c1931b0116fe1fd8544885b124c21685928b7b0bec42145bb820e34422dac57113c516ce08388ec8b6315ac2b787b08b4714246ae452b8ade041c25e45299a0211ea258c56b0961133e00a86fa897b18a414744b19842334a254c0150e4911fe20881b888f7064c0ad4445832621e221fc6db0b3910562b68414883b3014606843f0ab20a2a20ac4991a3d104e2b781070cfd101e675845a82bb064c0ae43cf832606e21e6c451099d001e068800687830da41e043c982ea2fda1d1c1711b39034e06986d4870f0f8c369438180b21b0a053c185014d04ce0c2813286a30bf460e434f8316324a1a5c0c50d650d0e1208bc8868313841c74301898605a216fc55508cd0b1624d8d1e82bb34040ae42ab84f60ac214fc30f1b41087e2f18001001a329210ec0cf02d1083e2b382b483f7313403341c181be02320d2c20d196905a61c385b282cb10040c585a5091104560d18d0481e7120c684404b80960432078c7a3020e2222077c19f04660712065c4a9006503262638dac818f069c5ff40a787f211ac244405189560ec427b403f8a5202fc295403d990e050a01bc0490111008e2618dae802b005401180f3018e017402d8137006e0e4c4b6803f00b60174028896c806f008c09b805d00b6005407980c7006e00f44b6405182b224da01ec05b002a0174063821d007e24da01bc13700ba00dc1ca805103ca2bb457380cd1916172c01e8c5700ba017c57a819f0452071c1c08159143a059456c807301e216c2028c03700ba02e4053805f0856109c09b8533077a01441e780c915ba284c0f581e5018a2b7c56d8213045231a41a840c9879e07946c280c9019a00dc02f805d00ca172c62b8159142e1d1450f40c980ba056450a40518172029c215853300ba04dc05b805f15c62bc406681eb1b0a2bf4589822918de130c2e585d318ae188c3048db10daa2be457481a5161900fe0b2815312d500f60f58b00802f10c421e401581e6031c01181150192032c01e83dd080604dc02f805b002a0d3c4d78077002e07ac4d2401780b6017c09b898502ce03bc01085b904560b7c4d481531ac225da00ac0f3018e008c08a80c9019600f41ee813701de014400a816701aa101c08986f30e9617bc4b985b90c0608a40cb85c30b250056012801706ee0ef41ee80ef017202dc02d8051132601dc1a689ef03d6260c4c4803f033e035c11480150b72197c335817502e635ac1c483a5132e26344cc84c109ce36aa01ec13700b605a401e8159132900f60b4813703d600f20dccc1f092500f602f805b007a05644c2403d807a0204077805b02b2) (q (ReplayFast.packedGroup 6 0x121c2d5425584aa322a0ccc199061e36841a2819b06251e46218849906da12cc1ce879090eb0bfc13882d09043129449c415982b226344c745138a2633ba0acc159131d1f9e43a882105fe1f9a180c3eb060103160628066932700fc29684010b5526466e18c3a82af26440ab8153146926465138159163d263e5188153144526360ab8b1a931335b410049879ada300212acc8d04a9260600d8980930b09c41694983830a0522051c22d01452606017837892ff059c64f811092fb2dfc14e8b96801b00344bdc0130c2110162f7840492ef0ecc239497587f20eda191c50906450c3621583ad07ad06660cc830d068925ce2418cec8eef15b43bb421d845208724b8c17900f6039c632496f82f205224b6c17d18a525ae0298c948797038c02d818b195508161f1834d070906be1028201035e13da07dc0fb0265037e0ba81108117037c1f783cb0116007c1db4969893e13e24b1c9630c95259e28a84f892cb0bd44b049638c72258613782d292bf041c2ee495b8b06018402e843312b5257623b8bd492b7120c22d472d802a1cb24acc05f00ba15942ae82b48a9313d42a446758ae219d24abc0571b89255611f8ce692a70e5c01d80668023183c2e88065000a071a003c007072a2fd435d8011000632924a8c0731bb1084e60886dd0c9630141098336929f041c64145fd8bfa320a28fc24f06650c4e28f8d0682ff08fc0bf431186260c44060494d88f230724a5c4f90686136a197c2fb065d252603c807f07ad251e03d807f08e5251622a882289ab13542b4494383160c92441c88310f5250608c81028eb3162c3ac493f902a151249ec1f319fd24ee28c84f884230e7410849398a2613e22e6c5870b9923ae03f88ea926f0bec16949298866364a490c239047e13e248ec2390401246e0f982d0884f02a421348eb86aa00ca430c8610ebd239e1af83b691b30bcc69045b18ae216c2298c24b0a61217e42f87889107213417a881890fb0bec198486d84e6364a3fec43702051f1e3e387fc8fab0bec3ea40fd856a03f42b448618f3207cc3e6485f922e07cc42648238b161732400c4fd0a3208022c7c27704f200ca2bac56b0aea163a22ac27d1001112622a84490ad1207608c8138902b02ac0568530900309fc01947ff80ae246a3fec82305fe1fa23f1c58b086e09fc2b447cf8b1630aa10fc11b055d016602c821e8f97207417f87e28f8f0bf417d87de81ef03dc07c85688f8b09bc13687d88b470bec2d147c1862a18d23dcc36d0f711efe17e8c230b451ee61b588848f670db43d947b59a7621ca3d9c36b10f91dd624d84ec894f15b43ba40cb8b0e15a425380ca8bb715b42ed475388ee1d4a3d7c1bb037a00ca3d6c56d14ed1eae24285a68d6715b460886d70d661adc3538539041a1e2a3d3c36d06d6220a3c8cc6d0d35107620e86dc8f1f15b4608478b893213b23aac1b50ea90a262b881b50dba301434f82890aae12d23bdc56f0dc91dde35e849918111dd60da8cbe8ed315b43594427817a109a3b3c4350d0d1d861cd8bc28eb310d42b4471f8e3e345a35cc24f0d711d4e28085a68e9709b42ee474788c611dc2d5474588622f12392c01d00620dda16fc39d05bd1c7e2a886f28e2b10c438a459d8afa167238cc8ef11d230c4472470d91e210c446a40b380f201fc05280b31af115d62ba85790aee204a141c49b0a0613b2140c281050600ca37dc6d70d022f12197c32f0b391be610685388db7064c35481608db314241278538851f304c19b421384260a3a369c5771a2d1aae23c859e891f064c24746a98ae2340212ec25d03dd17762b88bea8b8715b42c445bf980a36422dac8070efa16b60da86d489d715ac36c880e893b153c68b415d810605721dcc19318750096271849d004a0ba43d788e90b6a23ac6cb86c50e190b6617e8bd68423142c36d8c411ab90096172849d0bba1aa4012886309c6127436287e31b2e218424d857910be0ba437c8766804b138c2ee86a9093a084417486c50df61b146cb82d9077215e4012850109d500962d6802505e616fc12685c30b191aa627186a9093a177435588ef0ae20e6c622850b0da51aae24e86ab0bb91aa624e86a90bb91b4e27088e48d5713842b886ff0b6a239a354c8e10b6a237a2eec49d0f621aa42ee849d0d8a1e2c6cb87470f591aa624e87b10f660e6c35445dd89c61eaa26ec6db1882166a24ec4e3042213746cb86c5093a1aac2b786d30e32243c40a85dd11ed1c6626e849d1b2e1b1436186aa8da71b0c48446ab8f821f343e387470f21127627186ab0422137438f87190d8a365c2b7839b004a140462281070d861272012c3bb06aa009403f85ad062e0c6406084230a8a03741ec46ab89ba15bc1cd86ab0d8a365c1cd87c30f7e1e3c24d85830b4e140436985908e3f137410883b987721c662c18ce28e2f15bc608459b8a1615ec2cd46ed88621bca155c1d1055510f61b687250cf610f22edc1b51779137626e82110dda041c2b786c31aee23da26ec4e30bb60ba426e81070ade084438b86dd0d3e1c7c48e47178ade35dc47945db8d86137610887170ade0e6c36e86d70d3e1a0435384dd0f4e176a26ec39b09ba1f4c36d87c88e2f15bc3ac856f04220e6c36b868109c6176e3da87c50bb61ee2386c7770e961eba36ac26d0ae232fa355c6d5188918a62b7862889d7) (ReplayFast.packedGroup 6 0x31e1d18a0a814b0e544f2409b89a2135204cc2e9018e0b8a049c9fd046608bc50289ff05ae27f41148a01000e009c11280930466281401080c1045e27fc11a8a11005a082460084f304c21f8c18f4093804227f40528a0d045e27fc1148a010466281411a8a1101260894076802d000e1004507809901360ca44b6832504120a6413f89f906560cf4279848b01fa0ab44bf89f4813708bc4ff823305ae281204cc23514220fec50583ff14120d342008a0f045e27fc1148a010466281404d8099044a03b401685250406082410b82cb05c227ec4fb819f074617e42db803913c9029611a8a11000e0fd42ef40638b2e27e40b3829901860294500800700c603ac50182a9140a08dc19683030c86173c0ea89dc819f08fc63c4069988e0452003c9e500d2033c5068169000e282442489fd017a0e5c5038bdb089613042638453141e28444fa81e1046a072c4a88a05030627da034c0cf141a01a41ef8a0f000e03562258a0880d327940678a0d02d221244fe806900e6000400489f70302060c4fa8a0503f63392034c17913f2033c506816901aa21244fe8163123e27c40348a0f046608a4245806b0ba218145eb819682f3033c506816901aa21244fe816303da05e40be893513ee2814039823300d105a606889e481ab279426080071412058c05e8169071e34dc1a98a0b140e01dc06a4169909227f411981c3140a27cc4f540d5807625aa003c84913fa001c4fa8187140a08cc0678a0d02f627e406a87ff126a0e541ee8169098628440678a0d000e27d40bd89f901aa0f740c089f700e6058c42489fd00ae061c50282330d2e19c40c48a0f09161ffc49a839508320ef420f85330bca1a2c05e80bb098214bc2cb847d08ba117c505896b1b4e00ec50347ff800e04ac4fa4007819e28343ff89f907ba035400389e48fff033c50683dd109227f40f6817902fa24d44fb8a0501a21b2a0f0c3e90ffe2822067c9e5019e28140be8187030627e44fa8d4903c2086e5fa86ba83c3033c502818b141e060c0be89f9019a078450487ff13ee01cc42489fd00ae058c2e88c8b13f6086c2f247ff87da0f9450888651415086e42489fd0452284a0f0c0cf140a060c4fb807302fa27e4066818b141e061c4fa8d49109227f40b183e904361ffc5fa8a010ba2322c0f040cf819e1442432c35b0191033e06789f502f627e4066818113ee01cc0c48a0f017a02a4215884913fa08cc02b81630a6614f40698a1110ca1872067c84913fa0a7411980cf13c227e4066838319c228520f0c1e113f5033e2f98c47109227f414e8163149603bc0678a1593f6284e0f08a008a83150421549f3989a01aa4f8c84913fa058c0c4818b13ea292c50249ef9a6e282a4f6c0cf13c927860bd817913c127ae0c3818313c327844fa49e98ce628124f2c1ed1269278e2298a0893c331644fb49dd991627ea0ecc1d91405275e01c865c846f08ac11b8a01142203a41fa8ca08b33076c500451194020f860f58a0281af284429a83e101ae1304112845313ea01540b981cb13fa09044ff86650d1a14442cc89cc839705cc02a829d0dce31cc63b860d001e072a373c00900161b9a4eac53501ae0894123824313fa27fc0f189fb0d9a2fe439d49d3844a08ec11e89fd140a068c14e8c910395274650889cf87d60fb450489cd8896283a1a7c33d069d07e6113820d04aa31ac0fc4823848e00b407f89cd0ad2208c2c381d2939b00b412384d10ce6074a20fc3df083d272666d8a028cbb280c0ea89fa8cb7196c32e8bf5188e044c32ac00f038d177e114822f1402177c4ff40678e9a280406b803900ce172c32a89c314220fec1028a0a938f08344ff433b87d20cec507474d872a04d449a473b841a095a1afc3f906bd19ce1548a028a6301d439d445993fe34fc4fb441b889e27d20f1c1e30797035c11a839506010cee1f183dd1416283403f83ca83c724d40f18a0282df27d422c8a0e81f70004005874c813b0ef404e8a0502de05cc4fb80fb13e902761fc8091013a058c2d28cc50a620cec192853309ce13d4165841b13fe312c33949c583aa280a4e1ca01045a035c1ca830110e327f4424c1dd140521160968a02903f092c409c5a5198507b60f68a02901f130c1a483eb07110d061a0842a82b3056451245bd8b7a21ba3f3c7e710920bd440947e5901e21c417a88448fb71f6c3f282ff103d1f6e17e82fb0fb51f763f382fd05f61f724e0c451088e15a2441c7c7110526fe43181070f3d21961f68696821b013408647d985f60bf43ec483b81fe05223eac2fd0fa92016402883b05ea21924dec193184d1c6e13882f51add01e60f9807f00f201f403d8083148628841ce813d0e3526464c88350937711dc6c449b983e61dda4dbc56d188913fe03f807d09fd26b604183c6851f064c147461f935a187a4dac0b1015e1c1c18f49b380fe01f427e49838702328c1d14285806200bc142447388e6260c23649b180fa01fc66749af8906325a4d5c2fb12c621f24d4c4771a25269e5f68d3a934b074c0f7495381a2254a4d1c48519c5268608388d48147035c05142d584de07cc16a499f8afa0bfc617499d894a13e24cdc4a51333148c27c447585ea2f5a203c40708e90d7e1af84690775265e6b68202932b14045c7498f9a5234324c6c5010a6d25164a2803282ff10040bf49398b06))))) (q (q (q (ReplayFast.packedGroup 6 0x40407f884513ea024c076802d019a0164508809b01b2074c14c8c7702e6208c502405980b2077c49a80cf02c6282202cc0c7141e033442289f50042009c0038a0d19e20fcc4fc80c102ce038c49a80c7141e006c4fb80cf141221144fa809301da16e402c80770726282c503846b17b103360108027000e030c0b480c107e62832063c871018e27e407e8a01019e28240bd8a11098621144fa80931406037c066819681bf05d400640c781fa28040678a0902f6284426180df108a27d400381c9018e044c14c829d1392281206fc84513ea03b411c823d13fe281414e811501bd07260bd8a1101fa280442289f501da0b2c0e4823d140a0a741828cb301bd07260678a0902f62844261884513ea05d400d89f7012600840638169141a25c4505865b070105ee07e8a01108a27d40ba809301da08fc0bd85b901b3006c4fb802f005a01d403b89ff01b2282a0cbc1e9126905e6261800c81fb27b4063c84513ea05d40678a09003627dc049802f005a00342618a11018e01d403b89ff1416091406cc3fb09ea08240a383ba818f21144fa809302ea008e07685b8801b33d400683888037033c504884513ea0154049807302da21244fe81d91402031c4f684c10036283c1f485e90cbe05e200dc197140a009c0ec8a0101b2008400389ed01fa03040118a11109227f442280cf141227d42d2801b07ba0cec6aa893513f21ad414c8cc28037008c5088197140a169401381d9140203640108007108a04ec017801b03920a6419482810ff90726039884913fa21144fa816d03b228044f680c70982024c0e4419783b2065c50041d98046284442289f500e6033c50480930042009c003823f02f603f406080e9141a0f746ec40fd8046284442289f502da01cc0678a0900aa024c1ed83fb07ea17a45058a0d0cbe03f2063c023142221144fa816d00e6033c5048055012628044f681d90bd2197c06383fb07ea282c50680fd869a02941c240c7940227b442289f502da024c039805503b217a434785e10c2e21244fe80fd14060a74502829901b2008c5088007103e283c06389ff198621244fe81a3108a27d40b68093005e001c2cb848108ba117c50583bb09ce07f41658339063d031e42289f5000e008c5088a0101b203f414c884913fa0a74502881f141e009c01080c113da05b4049807300aa07642f4868f0bc217dc076802f018e165c240845d08be282c27a83ba818f001c40a832909ea0b2c06341d9908a27d442489fd01fa0a745028299140203640118a11019e282400383e91026283a07eca0101b221244fe80cf141221144fa8021004e001c0cb8a0501fa0f6c1ee833b0182355449a86b513f103f650089ed01f9065e06c89ed109227f442289f50d96033c504884513ea0084013800707b60f740608a0d01c6355449a838313f103664f68023142221244fe884513ea05b40678a09012603b40178007017e092c1228a0513fe0a74166819701fa050c1f483e308ba283c50583bb0a4e0362011c84913fa21144fa816d019e282404984c307d6008c0ec8a0113da076c14e81fb1409076601180cf141221244fe84c3108a27d411c89d313fd008e0678a09109227f4261884513ea03b40108027000e076401180c302d227b408980c1141a280414e83f307de28145018a0f14160cf465789828047033c50483eb109227f4261884513ea05b403980550126179c2f48c470cbe008a0edc0cf14120fac42289f502da024c039884913fa130c0e441d9819e28241f5884913fa130c42289f502da01cc04982990392044e0678a09108a27d40768021004e001c0618169018228341f983ef141e0f2450540fd908a27d4039816d01da024c63b40cf81fa076c42289f5005e033c0ba816d141e27dc1fe81d8819f00bc0138021003621144fa80cf053a281404980fd0982044c0fd8299000e280c10b8a01067a0c7c14086bf141a05a429889ff1a7e1ff210bc09313da044c07e84c10a6227fc42289f5019e0a7450281fb01fa132c26280cf053200bc00d8021004e00b400384370bb20c7c176898683f708f41218a0113fe27b4298411393ca025404f80fd098221144fa809301da07ec0894203908a27d40108027000e33540748a0519420a744fe40fd805e0e3c42289f5012603b41ed83fd07ee0fc45078a0b141a05d403b81690b71033e42289f5012603b406783db07fa0fdc1f88a0f141628340ba807702d231da067c9e5019e28040178437071e21144fa80ed0896283c0ba811117ea27b4260884513ea024c00889fd01fa135c07f8a1113ee0fb44a841fb97ea00440edc4cd13f9033e0fd8a0d0042009c00381db01d2033c4e841fb939a05a4017838f098210dc42289f5012603b40ba83df18ee01cc37389f713fa03fc07e41db908a27d4076802f03b608ec11e823913fa28144ff838f0982094408ac5f10229076e42289f5012603b40178021004e001c06080c301ca27e40b38c7700e627dc0ecc0ff02021b820eac3fd07ee283c22f8a0a832f17e430681a3030f0a740e24023832e008a0b8c9f702e2061a0cbc013071106263a683011269061e2278a0e830311bc1dd417b8042009c00380c302d203041fa8a0c82f325ec1c4416383b6270a07ec4d309b215a2049c22501fa2844016809302c613240e9416381260764500822b13d103f6049822d0b31) (ReplayFast.packedGroup 6 0x184288884913fa08a40f6893513da014c0038353004231cc03b8a0b07ee35340608a05048a035c0118a0900ee282c1fb8bda8043006c4ff807d000a28340118a0900c214440038021071e35340608a05048a035a010c60d03da24d4029851113da00f442489fd0452008c50483f7141601dc2f085f707fa283c6b2861d000a28341ff8a110a6a096419580bf003627fc0038021140a018c2cb83271a1e0a6416582e1038a27dc00781d50285018e288884913fa08a44f681ed126a014c01e802314120fdc50580770bd2191c0028a0d07fe284429a8c39041602fc00d89ff0a1e139c2238451132d0086288884913fa08a44f681ed126a014c0118a0907ee282c1fe8a0f1aca18740028a0d07fe284429a80d300c5006e0028a0d007a008c5048511109227f411481ed126a27b4029800700ea068c298866518e6130430c868d0b9e254c50383531a6e36b41c78a0b142202fc2748535014607f4287832b05f632f450240058042008c50481ed126a14444f6801b09822f74503803b000a31743334005804628241f8801b09820e3c1a38069141628440038061000a01ac6a689ff09d200f41d283bd1995006e0348a0b1422008c50483f1000e0184002806b1a9a27fc274884913fa068c01e851104520034366860b0c26185c32c864703fa1434165853308520ef41d3845d027e006a002c069141601dc0028511109227f411489ed00d2282c03b81ed126a014c01e8023141213045ee8a07007630d2002c03d0a2221244fe822903da24d44f680530c22001461a406b940a05cc0bb816e80d3008c504835b07e20d02033c44b13ea05d4507403d87b6008c5048061000e273c508803d141e0f7c1f28a0d1416319c69b851d085500f606a80238046019c4fa844f025200f450740678046059c031c9f9026e280a011c511109227f411489ed004628441f581788047008c0108a0c80470dfc288884913fa08a40f6893513da001c1e58023072a0f74508806313fe01f412280c100ba27d403486ef00cd01a60b9806b1409018e42489fd03da24d428883cb14220dfc0118063140a092c034806b13ea337c03d817080d7092c003816d13ee01ec0db80c080d321244fe807507ba07b449a83950a2208a44f6806780a6178a031c84913fa01d41ee81ed126a0e54288822913da014c2f18173108a27d202ac2270e75008e50489fd004627ec02a8a1107962792011c16903c628441fd8a0b014a07b449a802304090156114824d07f6282c2008a0f014a01dc0b483db03da24d401c806712d600f60b589f8804f127c25f402187c22804501802103ba27f40f280e3126a27ec01389f9007a08a44f6812d13ea1b7c6458009187d00f60f08a0f0026106a014cd6113ed009e07380218a7a0fd4215401b82a227da009c9f9126a025404f80a10036017c00989fd1402280c0108a05069e0a646274021812a027c02f8a4b13f9006e00d8007004208fc656401b801a00a400c802b00fe282c1f18a09098e2fc2009c013001a001c02f806113fa282435a838307c60a645028a0b0b4a04cc1948d4913ee0b2c00d402193f224d4500801307b6001c060802113fa009c502805500c600f202cc4c90a5d00f614c89f9065a24d4009809f07b6001c244803d0b1611742198d4913ee32240d485ed0be617dc322814304620b2c4ff820909e624a41538a0280ab28141968935012a02844e289fb099209545db89c6804f27e449a802113fa1694013803d814e282c1f180d4804f001c2d280131a9227dc00d82cb0ce60ca2010c013000e1ad41c182991026281200dc09f02ca117401e86ba8027092412589fd07062812006c02f019e282400d89f701fe040400683db07d60fa41f18a11141e282c23583bb09e215a42d080a6801b006c4fb884513ea024c0768021004e001c0638a0f00b2003450880d9080203040098a0d1aaa30dc4fc80851401004e02c80c7141e003450880d9019a21144fa809301da004c4fc81670b71004e02c80c7141e03340678a0903da1d3449a80130047197c2ea806a8027033c504802313fa1d340138021001a28440638a0f02fe28040f68935043a130442289f50126015402c80cd01b2178c200801b13ee00bc10283851416004c235809d076d003602c80c7141e008400d89f700d2280461b8a0d019e282401189fd0986033442289f5012600340b389f903da0622034c0cf1412008c4fe84c3018e283c02c80cd108a27d40498021004e00340b389f903da33c449a83cb1419016601189fd019e282442289f501260164034809b1422130c0e58a05047a090c50089ff13aa1b3450686130cbe35ac4078a0b17b2281a034c0bf004627f40638a0f019e282442289f501da02440b489ed141a2804101823f0472044450889ff0be6130c034409b804627f442289f5012603b41258245140a27fc0b9829d194d016601189fd018e283c00d89f7108a27d404980ed08d6282c03b8059013628441258a0502e6326204dc059003627dc0638a0f08d6282c22e802313fa033c504884513ea024c26181cb07522814274824313fd016605f80c7141e21144fa80ed012205a44f68a0d1402080c11f8239022228444ff85ed0cb2006c4fb80cf1412117423583871415008e02c823b140227b442289f5048e28140b9824113fe01d4049802280b3031c507801b13ee)) (q (ReplayFast.packedGroup 6 0x4ec37140c98aea0322009c2ed05d206941778013165a0322009c0131a3210cc23782ed05d20bbc23b820b0b6206a406c82fb0b3e15442e088d50b761ef2094c691091d03662d886dd180a04a2009cb2d05d2004c23b82ed034a0bbc06c89050fa6068c43d40d985d2004c23b813b05da0bbc10581a901b21e7c13781b881b307543de848f032603620eac2fb0ae233220d4c83f17ce1e640d1c1931b0504a64df8c830f3d03263e9884d0ca623ba009c1d5086611b41748ceb08b60d6c1fb8013165a0bb417484330dc206940d4812904d6032409d82ef03461ef43cf87d30f32064c17d89271829068e2b881a3037315c436b8c7512be218c0c388388347241443d88b903260a3c0dc824d080610442a2891880270d6c1fb8ceb00261b840d182ae83ab0bb417481a519d604ec1778d7109be075433a8b2d0f261f4c3cc81d9998e31f20eac2ed05d2082c2b881a503aa076468c884110d6202c4b28c0b0b21076641f865311a907560d286d70b2a1b7463a86510d92164c03ac1d50fbe01d44b041d583aa31f44b2887a83ab21341dc8be683870bd44c241a5890603cc2c185ab034a070a0e5c571083907260c9887c829320ec6038148801b0dac00641c791fe24042cd8904834b10cc24189af01e6069423683fb19d60f3469140d791ae035c3fd41c58bfa050a06bc27101ae0d420e1c183013d06de222890283632edc0e9824912d106a61528320834b10cc24180f30b0616ac34381a3830620ea0d0cd71033f113c6758d08832f1f6c3f241898a2a26ba0c3c2fb12c105fe2428d5681ff03fc0a7412d81d204b2051c583134501962b585710f6d015e02b80650146070c61a40658cbe1754032417b8abe083a0bcc36d131d026e2b5809a82ef15ac36e8d170d3e153c699409b88621b043768689013611820b9c55905a505c659687cc82df1af437986a10aaa12ca06cc0d90d3105b660884110d2214dc3a9848c82d3142429b41678a9630420b2c1931321052e2b78d7681330ac4159814b0131058e09e8bce82a70bcc31f41518ada125c5f68d328287041c0ad4137826e24442858914826f1414284890e8267244c48c8503122d04b61fa8540825309ec07f896e822b15b42b78888822713f427b82450a5d04460ff81b0820309bc14640fd848e074a07dc13d130903e617985ae81df33a427c803985e600e2076c4831b1503ae24180e58866344a06fc0090ac625da06cc65110f9035e37486eb0c4e18e43288c8310fa054c49b40d5997213f2069c7a7111e0da445f40cf862224e418940cd8dd218e43418c2c818f013466840c580923342052c515053d028e1f48388814316042d5409f993616aa04ec2f505fe216204dc3bf0dc9025e0be819d01560c7a04ac1cd0f9d024e0f98282812303e433140858586073c185821e80f713b46bd82d080ef145467440758f8e2062035c2f517721924199405180620804103824500a101a6256800880cf14542d440638a32145a029c273057a042c14b403d84e60af468d403983e20b42014c5511a21008e13982bd0f9d008611182e90a920f5200dc7870efe10343b84013899a34da008c5711279003e2eb85cb0c3a0d2c062840b04ad00360838dbf0885002e0f9887480130ecc27e400787a20adc1eb40058ade35f2001c03f0a5e0fec27e400190e2280c000822903d62802000c0050002003c504800300263552001c00103da006c00280eb0012282c4fc800f141221144fa8935000e27f400185cb0bd6315c69b84c10caa1aea004c84513ea07b41f383e50019000e4fc800713fa21144fa81ed126a006c00280eb0002003c50480c300ca00240018a0717ba130410d8010800f19740f68935003628040108005018602ac0038c8b0b96174c30a8623004627fc0d2800b1409008e0108001001e28242668bb68037000400280e900362832010c001053200844fe801b108a27d400281ed126a28346aa80e913f21ad450040218532027c42289f5000a030c0f68935138a27ec6dd8c8a8037003c504801387be2732007c84513ea00140f683dd07d60fa45068d55001b28440098a0e80030004438400b834207e2000c001108a27d400280c3015607b449a800d000e006c4fd819f0042172c30a8c57038a0a64501800b140207e44ff800f067e27e436f80730051003e0f68935000e006c4fd819f000a030c05580010042172c62b81c5053218540058a0103f227fc0e3884513ea003c69f895702da27da010c01b13f607b449a8039000a030c032401b83ca280a007c84513ea001406181ed126a01d4039809713fe27dc14d8c4e8017000442289f5000a030c0f6893501ca27e40b38c4f14060a6419e800b00ea01cc22c400b908a27d400280e513f2059c06181ed126a014c3a44001800a030c0f6893500a621144fa8a0502e60004639860d0bde002c4fe829d030e003c128400b83da24d44eb884513ea28140b981ed126a014c00280c3000230d2004c1ed126a00ec00d4001940a21144fa8001001600244fd801b0b96315c0c389c513f9006e00280c303da019449a4009801221144fa8a05109227f414e80ef0c1e2fd41284005800a008c50480670046278a002c005141a00f40118a090a2221244fe822903da24d44f6801b140e00ec1cb896b01f601dc26089ee8037006c4ff807d000a283401e80231412) (ReplayFast.packedGroup 6 0x57c0da87a082bf09cc15d8d1d020a031c09e815f07b105d630d86a1042a12d40f8849509f100e64488d5b0fd616543208c110d8e0bbc3d0826f185200e44454021822a008453b889a807702041cd83d28043045404d803b0246054c0bc88b7116a1da40d98857031a1fd40108174831b09c417a8d6f02f7003c3b74153965a22aa091c115024500ee01d8137965a226a01dc115013600ec091813702a605e4458852302e905e608a8a7682a7048c09b86bd0d4210c469d81b30dfe22dc42b80210b0a054a0bac5850862054e2d3847702c5008636085ff0d7a171428086b90a6e14e43b78403049a008404082ef027a340c3d24137886204dc60885950d8e19040a981750b22215a0bacbb903e2356c4cd88b082a71fcc0dc852307362f4423b8d94826f10c424b813704e232ea09bc6d30fe9048e53b882e8077225c09188a503720e6c218803b17a1048e36988aa816f090c0d78123130d015e66c805712cd026e05b809b09c22214369888081f309c42bc86ae81a31bfc445409b8136225c443889b0f661c7a04dc0d1016e045407c813701362234448839d0d821a2437f888b1b2e11dc23085511a2d026e0a98d9708ee1e446cb8477116a026c4504153822a10c41b68153073a12643c88d8d028211dc34d86a10a02169c34086a70ae61d1427782cf0ab5054e30188ae82830e74697413781a202dc08a81371122165432086ff1116365c2898635104211dc1cd82f303e22f442ac82d0826f02dc27080f9022a0db436e869f1a6a37242a78179116103e606880b7022a2224455843101f2229c1ce86fb17a611dc6cb88a50aee126c64782c481f322ac21885150da622946cb85130c6a11dc1cd82f308c2154c34240d19052209c0688824816f02dc44287ad10fd02de05b8115026e221c4128727111a223c391888911220e740a9888b0b0203e4427841503e60bb43b640f9873a1b5c2c48415136e1a0463a836506de07dc0fa85010a0e05d409f86fb08ca156423b80f905a504fe09f814118a905d620782530a75054e258888e826f045405b815302ea0db42c488b50d7a1a8409b4175914e225c218813d0df5054e4168829104e10c421e403b88ee00ea09bc49d1a69048e2af88e7033a337205bc0b717be13944cd84a50a461934007834281a30db437640b78372139205ac08707a9028644887b91155017e00a8cb880bb041c448405b802a06ec3d784ab026d015e25589748077148c6ca40178b0202842d382f30a020b442ab84ec802b015c335801500b6005c02f805d0cfe36f401d82f312ba1cda030c13b0385005e00b80578586005402b873280b7356c38440579ab60054384403b80c2017c02e817b1a45005e334801717d20884082866b002a1bbc030805f00ba016c254872d0d26064c2478ae116be2d2c4c580b509260fa40ba834900761c240688056816b017c02e8153055d005e00b8be90cd60884254810503c2048c267401783ca063433580150e1215e42c686c70cee12a400b872b0cd6005438485790cd2163436886510d9e1a5405b80b500be016c4ad872d064e1cdc17e85c90926078c4e58b7b07960cd20f2c4a90442041433580150e1215e4330858c83c7018402f805d12fa2c3a0f0c95900ba017c0bd886c83b715b430141d989ee13f4122898883530c7449c40cf819e0c4467441a3862a019a0cec46907f2239a057c0af05ce0c920c3c56d0ade237a0bec759128904de2b48133887610e4019410d902e21e417a884a8097012c08684be82530d0c61e82b0822f220445e836b1191038605480bd0855036e0da8126818704dc099403787aa00dc1e84035892e34ca009c5150b4d003e596801303c604a4174800f107e2354478813d020e253c0ed86250c5a20243408c750bfe162c0c3400f965a004c01a812905d220f4137895f001d00d609485710cf2003c0f08128801f078c0c98b2d00260ba44688839027a0ba40098b2d05da078c41c81d9058606a408d82990252082c4d581a316362b5447782f905ee05f40ce80e101b6039c08b80c304be25e45118b330bd62cac01a800e83b3076440141e380260bb459681e310cd057e040815e83c70bb45968863025215c406441e1820e049208fc11f0249077e09e81c282cf15b41b586028253004c1778b2d05d21edc3cc813d03be059c59682ef05da077c3cf81290f79059e341816708c5077e17782ed08ee2cb400987b70f7a11e43e985830b560bcc3cf81931a8a0bbc1748799027a18e4169854d1821076e3858c190385061e4b0818708f60bcc48288f10e1a1d1a0ecc2f50c6e070a0eac11b058634820e2c7d5106106e62918cee82fb05f449c41a981fe05340c18d1a8073148c6d080391339068e4b18330832310442164143827a076206cc13d020e071206bcdbf0249032621885ba80eb1aa40a140138026162c2c3857305da0ba4177820b01ae069406485b101b2069460886d70c9631d40c8859f08ee342409d857500e906462ba87c681b316c406c8c171a321f1a06ccd190f3d035e17682e905de069400985730b0e162c06485b10416035c3de879d0f761e5c37e87010f1a1f64191859f133e30545eb83ed045a05ac0c88c3881af004c2c582e90f8a035c4af883481af004c2c582e90f8a257c009858b05da0bbc17481a50b0e032442e88d50ff61f6406b84771a12))) (q (q (ReplayFast.packedGroup 6 0x346401488e082ef05dc10d8d19118502ee05d80a9017909664748d6f1071095e05581d2847309d40918051047109562b68c60829f0e3c6d68d37017e053a128c80109ed09365f78196848f02ec0548201104213e40e9895503dd02f613489a480b302ec05e820104d213e402c81ee848b13e4120c34303dd08f63a18d3b121d08ee2c185250f5508e62b28233024508de1008002846b26cc0be4233876213f2118c56d0ade2372117c787122a212c40b88ed16f224620abcb8d02ad050e479884302862032115c4cd03dd06760ce822b07260e5c5d8419d975e27641ca8bac82af12940ce41558c3e373c1c98157000208bc0aa8a6a833b17340ce8032845f29ec1c98a7c845b22dc442840d114508ae4ed839113bd08a626481ee8007000c27c4227848a0802112c4f909f601fc02f422391d20d9c4664221906e07cc3b9421f83e61de210ec23f0a59086e1b5816f8ade05ba10bc2490b5108560df8d2d04270b1c692420f84f209dc25f837106e600ca104c1790a8908160f88874840722ec20688d283ff00144494161858205820bfc58302fd07f600288ac830f15ac0c341fb8ae2084a014c547005107e62c3856503f2048a057c0b1015d07e61c684da83ef1c4c21980ca83eb121c64b41ed8fba1f9a0f5c47719d907a601981750eb1079618d85211b41078e2138c24806f0fe401b41e18846108404041af98061f8a0a7c1af09f503161e880c507a903d607a814e838b3624200829e83730c1c15f82aa83430bcc03d4053837a014a064c0c902f9067621a80ca819b0bfc4a68479027a03320ccc1990fea20bc03082eb0f4a067444840618332228c00288ab0ada22e442b882f0fea0bfc2be86ab0dae167c44d8c7508ee0184684419d84e2257a0cccd19000a356c3fb409d83321f840cc809d103506660e282f50faa1fda0c6cd6d040d015e28a805700cd060628a80cf02e7099c60741338b0633ea05bc1f30f15015e05b8056823f264c2d440d1965a22da035c24f00d500ee0558be4800b0014172803a819f028c067405d84c605ca01dc05d0076045444884e101a1023606e808c80bb017442b811f0d861e6a00ac015026505f600a817c82f300543ae40d5802a0352048c0150121032e00a80ca80c7005403140cf802a033a0bac015094505ce00a825a82c300540cc415f802a0c4209fc01512e1049600a88ea824700542c740c9802a1152060c0150f5d020600a80c080670054019405d823e001408a80c911461e94091805d03261b741e78529180a100c09d870b0101048e050805d1a61032601d8005022a1b7460886c90d22164461480c908ee123c3f787c1113d03266cb86c50fe500ee08a80c90075020636085ff02c2020433e8d811a623444092847706c610bc36283d30fda0ecc1d583af0301047e173800481e312ac3b340c9822a032453b8856819300140bc88b70192228a06bc27b062a346a064c7170c96064c16482e90edd00e613d831503a9001600280c90071034e12180668193120c6cb85830341026e127828e8073048c002811502a600e40bc809b09060bb4069409b916e215c24188a30dae31d4608864b0192026c3fa40d38ede10cc075846d116a0e6c0f98414813716142d385ab0a020bcc04d87a505de1dbc0c9851e813733344b081f10276037c238809b1169032636b8c75038604ec079409b873626da01cc115007200ee53b88908073054c01c88b701a61c7a01cc005022a05e444280a111461ac41cd89728043120c6c44005802a026c0108005007600e4412872911121db405180cf0846099c2a285010a2a26e44464039800a008408a803911361b743648c291132146c14f85910fd900e608a8005007603241758039022a008400280c905d610c406b8d5b01e104062b0856504ee03e60338c0112cd03c63c780f902c61b1c28a84771852040201cc8ab0ede1e9402e81b50071035e3d180f101ad032641380c905d61e5207cc0f91376058a07cc6dd02c61b2423b8c291b2e1fcc457849901f100ee1768005804204540028887104a224406886d718ea04f46cb863508ee0bcc0b98bce800b008404d8123022a001444d885100762252002c115000904066cb85a70b0a1fca01dc1930dba360436484771852365c44c40058862001442b88a3027a0f3c37686d70b2a100c1b186810c02119c01d8cf6800b040409e80050dba11dc3648d9718522152080c4310dda1b741b186c9185204042018163079e11dc6cb889e8203165430086d70d0204f40b1846708ee0e6c6cb83d30d3a227a020c4a5129500e608f81008043008401c888911220bac3d082ed0bb61db201cc021022a00e40208179113610c417587a504de0bb43b781b5031a04fc0af87f5036a0bcc0ba418d8ae6160462488b0827f04fc2d4417580ba04f40808c191309057e137829f027f06d43aa8735116a148c45840418f5a20ba01cc021022a225c41488ab115210c4398872f0d7a1b042e2867d0072229c68b854f0af21fc46c4829f08ee140444e800517a214dc29c8b1d024a105c1d0839f044e07dc3768041027d00e66ad87f1053e148c68b85771149008604d8021110e223c42788251112045435e85c5007222342c48363001e1db40f98bbb0ec2105201cc8891122356c3f58585022a1b042ff86bd0b8a00e43b686b91776140420181750366) (ReplayFast.packedGroup 6 0xd0c4cd40578a2a160c0c4805680b3145402bc0570b4d01166638bb8808310cc4d4403b9212232c483890d042223ca00fc2c70007000c17782e705d6138c03081870226007c59682330dba1a7c02c8719055a0dac6e4401f85d60b9c17780030082138c0898061003e0c84270807d009e06ec0de8291008a252414082b707ae0ec401981e7023210dc40e8103007604fa027c2eb052e159c2b0856504ee09e402889b303b200cc1d6806f048e05e40f78bb71276074a020c1310006138c02c82eb05ce0bbc0018105052a0a9408581090526007c1908061030e010459682330e321b74156836b0539010602289490115007e175800305ce0bbc271806100820164046806d003e079c14b801f025604d417382ef0006016403e82eb064201b427180610082010c2b385610aca116c0ec80a70b8d007e17782eb05ce0c84001806d09c60dd403084e10082007c043808d00fa06740f1853d0a8604e440e804f037a0a4402f8448809f013c0f78bb7044901b600184e3026201b203ecd37029e00c4128406d85d60b9c1778059020a0a9403083750216042414a829300060c84046808b00fa01fc03684fa811b061c596826104361c62045c05f1382067429e85430489021e0878aaf0271007e04681c1011e15140ce801f1b5901b629f806d03de09240d581d280db14f44e0819c80b31384001404599a201641ba401b89f20d0c06381ee80070bbc00181bf00360b9c0dd820705d62cb40d9832100c2220c0ff82330d7a2fbc3508743055100be42181f30f01006e0178003052206f40df829505de0b9c175801b008a334402cc37b0aba0142022c1b3008a04540fe86bd0d42016435182b717f9016669d882b0fe6226445980cd113d01160d98045017e0c8414080e1056e03a435180e701c605340aa4045813a065c14c836b049900be00181bf037600bc17782e7040e0bac596832100c2220c091402f85de000c0df8425037a06ec0d982eb05ce0c8400d802f02ce04bc36e869f017e0a040fe811703d900be1bc8981024a12ac153401b852206f40dd81568007006c0598003052e15941078003052e09ac01784e505ce0bac59682ef09be01840c382331106086c12c402f80060a5c13b8565003602cc17782e705d608e4022802f017a08dc27c8921048100be177801b0166000c14b8239008a0b9c2b085670aca07641d980ff04ee09e401782eb00b10116021804500da03a202cc061008202cc19080590092171c01d820117c608a427c405987660eb40278087011601640ce8081124208aa063c921018d044e04e8041832e086c14c400380820bac173832105de000c596803f018608bc44189330e321b5c60882ad17821adc6ae853910f6093c3c44003803602cc1778041025a009c1b9837105d604141b181090066127c098800302260ecc698857502c904b602084e481d30c341ec404185d60b9c26f80610526041419082ef04fe010459682330526086c084810b03ee0592020c4df05d6010403040c7986609a407483d8808312942c384df018e27040988041033a04b4114412f8ada080c118401b85d60b9c19082ef025e0a5c2b3856100362cb40c68883045a137c0308123844608ba017c4df004e06c412f8237008a24840f7401b85ce0bbc09782970aca15842b3827904ee006c11b892109ca06c412f806f03dd006e17382ef025e0a5c2b285610ace07641cd842505d60c8426f8061034e0dd40c3802f04ea2ebc5da801b078a233a017c4df05d60b9c1778425025e0a5c03081a706ea0c84017806f009e0674046822a805f061c17382ef0aca15842b381d900fe09dc091802f02ee050a0d3c061110605dc0cb412f85d60b9c190812f165a220c0d3822d965a109401f80c312662ecc36b822d176a2f0443c89190cae205a0d3c2eb05ce2cb4441842506420bbc26f806106ea08bc13a8bb5175d04be17382ef025e139424f8027009a0ddc3928355054d02fe69b814f06ba0e2c0894003817e02b40018269034e07ba097c2af020a0bac173832109be018412d812e855f041417382eb054b0274152857511050a9626f827e847f0abc41940bd854a08fc05e824903dd0abe42d87f90ee20e6446642ad908e1e14487891316f22042155c5c3121d087e474821f10710aa61b588e884c706fc013423390862434406878104c6237a028c05104650a9e08980bf046d0a9605580ad0a5d09462558250847f08fc13442219a62200a0ffc56d0441059646a816511a211e447741fd914a22a40fe87f10f7e214a08bc4b91a760db408b41ed822a222c44781ff109e1efc3f5416591aa218c47781651005059e0cb8299013a059c0f6429d8d3e372213fc19711060a641b584430cf619f435086cf1a161632097c37500c21094097827584ea09fc46f412f975e2ed409781b716c50986596888304c10a6e421890b10de24342d189068287050c275890c828734640a14299900a1f2c17d82fd0fad070e0e1828f827a2342110c56f1256088446d42038ade080c498426190862034484827104c100be01783b5002a11ca146c275050734ec25b890e8503079c0ce422386ea10945da8baf1716088c13a827f0441089e27e822709ed09fe1b3836b119509d61b4836b1181098e5bc890884c3210c6b7878084b309643bc425f804e04940ec425b8ad6304436381770b1a)) (q (ReplayFast.packedGroup 6 0x2fbc3018171036a1e0a022c1b5008900ce042830f038a24e402e8033010101162b68044809b09f404a402b84f600aa025c51514d2019c2d3818b03c1011e5348515014628cc04540458dba16fc12a4043827a1c5201ec00f05e100ee2c281a28067066c1a24031850a366a015c1cd0221008e18a82f0803f03dc025401b861201da00cc8cb11e60e7448440159ade265458e400781d6160c2198483135e16ac125852d02fe0fec203400591fa064c437400385ce000c00281d10045001600f801505de2cb4175800700320414002801b00610066084810b003e000c252852300c213fc32681f90196115c6ca400785d62cb400182ef000a138400c8007003700cc10d819880330b1c177801f00061294291806109fe19341c68999003209dc13c81f9123a0304037822a8033000c14b85cd0181005617581a4800f242c3c0802f11fa21bc421880d032601aa002c4df00070b9c0018005003e0bbc13980070032138c00d81bb037a005200dc01f0b160aec0508d1c800f0bac002801f05de09cc15d8b2d003200fc061858b0252027c00381b3037e1b7436b869f178208f414d4007800e001400f858b05760282003c005165a0064061801f04e60aec17780031a3a06ec0df81bd035e001c37b87510eb61acc3ab4019800a027400f400585de000c00d82c7000a09cc03f81a9014600ac00c84e3003500ae28a8a3303c2082200ac1af0056001a002c2c700360bac0d2801500762cb4271800480770a54043401580360b1c27182eb0b062cb405e8015000b061c07480330076001200ac2eb0b060054001804f1466040407889670182158c4a0403b86d60332019c1871072200c431821f0089006e177801a806321bc42188f311fa00ec2fd89bc80370b1c0018b2d003609cc076802300a607340188105021200f40c380070e7e35dc3a0400782fa00cc028836106b2001a01ec05304e6000c04884a10ecd00c601181d71a39006e17581a500620a4c1758b2d000600c408282c7008e061c085803d03661af42e285950c82010c05f8583000a334400d877904361e02023c0f50212042c0828293037e2cb417580b302ea12fc3438363085e011c026856f1006218c46888d505ea04f40c98925012e248a026c6dd0b2a303432084411006070c43140479a6220e2018c03109c900f635e85950d42190401e87b510dd010e425810d102e03ec47c403d81fa34ec01dc843101a077c4794031800606fc10982150ace15842b2827704f20dc41b9825f0161006e17580030d722eec280840307a20f640218c33007602240f78031035602b400d83ba8077010c619804703de095c0444015818a034c057400385ce0b1c02680030076005413984330b160bac02f803c802b000c1398929086634740dd81bf002a06bc1b08472802b000c3898d1d037a06ec2c5827305d6029c02d81cf023a0054690403d80060a5403e403b858e0134001803b04e600f43e7403b858e01340018d1d01760bac59680b9007502ee163804d0006162c13981bf052e028603e803d839a073c01e409f8ade087c496403b836600ec03cc275014100ee071803b0b7a2432026c2ef05d606940268b2d00ae01e405d82c704e60384271810505d603e4002809f0f9e014c0e6817d092a031a070cb2d009a015c27180f9058e02ec68e81b3030e00145f6828c813f21cc04f885a818f15b436086bd0bfe1a8469988c7106626f446240bb85d62cb4026805709c603e40638004813f219c43b8869011f0e741e0404d89ca01341638b2d05d606fc04782731a3a069403c87cf00a604240e681e8811f013404780bb14f2027a05dc08f165a013403c809f821604240ba8105037e160c59682eb020612fa047c2eb034a0b1c0df82970aca0bac0268277011e12fc5e680ff026a0562047c58301c202ec0f7809f090a08746a885a8809b0b1c272858305d606fc24f8263009a023a081c36306ae0884698826b11d223944318839043e23b424d850305ea01ea057c515015e019a07ec84711ea077c40840f99196242442188f3005e04f416f40e990de2424421880d0e361e02017c02f121101e63ab871d0dee1ce403c874081c715b407140e78ef2020c46040e397da0a0a070c1d301fa085a06ac2f50ec902c601980b1136a047a066c1db0555031e2b685950d7a1904350823f1a6600d424c890e818b2f2c61e85a8817f219c6bb8862817b05340c181850b5502be66b85a6812306fc15d8d1d0212008c0e680b300650136026849f13621c9410c809104bd023e2c182970ace06940ec823b1b4d00662c5827305d6079405181a9034a181c06281e1003200aa01ec1090b1609cc1758053007a046c057894302fa0244019835d08b500560578015011d02e60eb80a7837a06ec13982eb0b1608d415a82b10956047405780c0813b09cc175803d0046046c04e81cf021210dc08182e7017101f613982b517c201f202fc1cf011e067c690402b80560dec4a4405180be0144019409d80a609cc175803d004602bc0e6805f02f9023e05c894308dd01b603689b2811b00cc1da80d4811707d40bc4087803e145467482eb03ea0c7c1218967095a0b9c28a8087052e042c0988109044a0d0c12e8200810f15842b280f880fb09cc15882eb1a3a0b9c642807c80ff161418d81cf056101f615a812103dd01b62b1894680c3) (q (ReplayFast.packedGroup 6 0x21e2074cb2d0ff10396596877081c72cb43d440e1965a216a06fcb2d0f3d0376596879881b72cb43c940d9965a1ec206bcb2d11d1035659687e881a72cb440140d1965a1de2067cb2d0efd0336596876a81972cb43c440c9965a1bda063cb2d12050316596880881832cb442640bf965a206205ecb2d11dd02ee596883281732cb43b240b5965a212a059cb2d0fbd02c6596883881532cb438e409d965a1f4a049cb2d0ec5022e596875e81072cb4476406d86d201b202ccb2d04da129c0024035965a1f4c04980968063120c032402f81ca019200bc46d00c9004610d8068800f0d9c0344005800a210c04a826f005d001647180170022237c003800500061f0c01a80f28023000c3e1800710de23f400288df020e00843c082e9002100860fd86da8023019400380030f86210c00280d911bd001e01082ed0022001a010c8cb05da1e0404180111216000c3e1867511fa0f0c46f839b020e25cc0a5806480230bb4008801b8b06062404e801b00b1004648482e51086000c3e184e70042019409e801105da1e02010c751019e02a40518583000610cc2418cfd0042365c0a48a490062359a00bc90d002e022c17e880d04f602be17981d48117000c47e8675182d00be4af88de802f210c48688fd01160722003c0030f86237c0c38107015e0014172884302960df436b80650d5a31d40758483000e24240178016815f237c00187c3020e061c2ca860102b604ec0a580a781e60192045c6510116237a04ac0030f85024e282817080fb0da4034407b8a02142405c406580ca138c59688f3165a01ec41e80030f6e234417487210ef901ee001807b024e2cb403e88f3036a029a03ec4e300cb025403e8065165a219a03ec07d0006024c0c9813703221eda049c07d0ae2064c23f813680fb000c0488093011209bc4af807c814f003c3be409984f6026204acb2d11f1024e59688f9165a23c45968093000602d432582e903260b243be409390ce019659682ed05ca019447c883d0126138c47940938efa000c06d87b680cb1df400187b700ca025436b80a70d4e23cc01988f709be016c04982e51079029e36e8c05036a269c640805b037220f204ac2ed165a025447980030f6e0a243be409585ca2cb40018069100e137c02d809500ca20f405380b300ce23c2053c509133d025659680a7012a23cc17685b48157054403440a7965a138c47c4095800601ee59687b680eb093c1974069965a01d403440718ae21efc038407580f6215c2b8807501a2228c04d817a80f70bac3d28891020e1824172882e80eb01a4271800f0ede054c390889080cf160c0b64057800600f2025c843036a1e62023c5a902e6057a01ac13b00e9006600c807d10c6160c0c9803511d2012c198864f0d2a015c47685150b4e11dc2488403008d015e001801910c616c46ac404b8032218c03e80030b0616c41798067013623b201ac01910c601f40c980030f6216c4608809b182a192c47682f3066e33a431a850100b601ac10684e30176237a00cc58304161cfc04a80cf0156099c00c801b0096015a00cc095041623a41728839043e029c31d863d0d3e1ab405888e9015e0bcc00187b104de1cfc067849b00f613bc28089af02e6138c44888c1006a0062057cce90c6a14043ba805a814f000c3d8826f12360b541798133051d025600185b111da1b5c63a86a7012a0b94474858300061ec441c826f011a024c05788de812b000c47687b105ca20e405381b511be000c3d8826f0b621b5c63a849f01de224428080948177125c69d80b70d4a200c31782c31902035c41c40959b0e01f2038c071012902e64ce805a816f06d437a40b580ca3042059cb2d11f502c6270805a815f137c02d4009894a0022039c7a901061d7a038cb2d00e2000c381407180e601c4209873c815b216c0c988c680a301443cc40a78f62049c41c40a18006025a04fc2ff0b39025660886e90c961b7431982fd05b20cc41298094813b28cc0c0402b895a00aa04bcb2d0fa10256136865706a21b5415083ed02d6279a048cb2d0f79023605b899512350226596883e810f1d8c06a876a810b11e4372406d88120f1c337803480d3000c3d2406389c6021c04283b300da037c03484fb011a051428c806303c202d2042cb2d09c20214174809107aa0f4402480950112037449f4095810a25ca048c0850a7a26bc20182e70cea13840f586d717821b940e3408589c20b9c012846b07360b9459684770cea016c07986d71782071c04884dd010a3602048c5c110ed021e04383b3075e02441af82db09c202542b48d6d095d025604383b3089a02461738024810f0b74658408590f6064c482407d965a235202fc5b30fa1016e048878511ca000c3e4805b0e42241c2b8808710e60214423807d0e96204416184e300be244406186b880fb1e1447280030f92016c39089070c5201f42954091810a0ba4423408d828e0232045c56f0b29002e2be800a810f0b94423808580061f24137805b0bb901362b88b1d0aae1772019c2ed093e26c415f82e509c60214019804d09be08da005c00b05fe10fa040c5710979013e2b6804e80ff0dc41b984bb019101f61b181b3004d017e2c2805e80df245c42f891300d7126c58e40619a4e345202fc27b062a01fc08f405d820e23a202dc10711c9014e083877880a304f43db404f8b86) (ReplayFast.packedGroup 6 0x1c008853300060054001800f0002002c00380110a660014007800101ba036400480188017003c001800701ba022c0088533001602742d8801b0066036c2be82ff0dae30bc63a820500f5001e00d80070026003417680b8800f082c0008007002614ac05840078026004405885710d7a19b400b80bb003e001a00bc0130162022401d85710022005c0608c110dd20a1c025820b005a137c01b8029003a008a00bc0130112004405885710b0600b43bd8477131a169a009c57104de004c2ca862f01ea0a2a009c00f002e15c436b8c7518221ba413782cb0ca6034401280131ade008402e40258022003c06880170ae20b2c00d8127036a00140168033004d005e00d82ed0b0615c436b8c75002e00ac23b8571004a058a015c5830ae200442d38501005a14da013c4df00470044299805b018605a40374021802202f401f80d2803f022420680ba8023007c271801100360bb4001800501b20a240684011803e138c008401f80360b9405080b50ca6020a00dc003001a00f2008c01100090066002807902dd005e05380310276258417985aa801b003c000c001001a0a1c00b805301ee017a00bc00d05ca005c000800d0032138c020401981d6031c07880208003006401c82e50086006413d800d0ae20a1c00d8023001a0204021801904f6162c0068287036606d401580051362127c013801f02fa0d8c03f80490c52039c000402385ca010c00c827b0a660034143857100ba1b74602801b0de2001401185710102304435b86f90099006e077811b058623646ac4019801a0b9400c801b0126032c03880cc803700640068287005e006c3a580be805f0034172802f006a034c3908004806b15c435e85c5006a0352017c571050e1b74602807101de1c2a00cc00d05ca15c400c8093018a026c06a4019801a15c4017800d04da257c00c402f80a628f200ec02f003a11dc0304007800e26b200dc01b0179010e0068053002f072c068400d80060b9404585b101be005c0068044802f16c406f801708ee036404e85950e2e1944374835101b609ec0214045812e026c04840438086064c0484043815e0cc2020c0450009002600a808b0596002c04e856d012e024400480d8807f21d404f81f100f500ee08380b0806f15bc042403589be1b6402d402588620064068402389be030a00dc1070139002e01a800a802f02440c9803701ba008c01d8c110d2200fc050800d013a34ac012801b002d009600e8024807f0244007809b011500ee048800f011605740714023827600ec00d80228077003c045809103263044325803b0592025a01dc19318221a440068d2b013900de04881931822192c01b887d013900de0068014805b1044034402388de019200ec3b300c9006e2198064802b16c404b809100ce01a2004c0dd0dae1a045e0800900860192004c20b0012016c02085f480130ecc2528009044e007401681ad03ed002e04e805d01ba002c06d80f300ba037400a805d01e6137c01d401589ce00d404e809700b600fc2bd806b125e01d415f80de802702f406982ff0161003600d800d0026018c0118037008e0054034404789c6025201bc00301c5005600180230122006c006801300c60054007807300d9008e271800f003600340098063000a005424b80ab01ca02dc074401589c2016a009c4e309c201a402d8005002a000c33a80470026169400d800d062e0c64179800f0046054405681e10a8a05e41328036802b006c00784e1000628cc00a401389c6013c1b1800501ae160c009404f992e000c00d800d0a2a009428085150a7a017402382f300ca000c01184e307a219d400280ad00fa0502023c0770b0616a429e850109c60174007800309c2001402789b706c60e6c1e8807880771ddc002402380360b94006401b801e00ec011853f008e0b94271858500360582023c00f0b0a000c178831504f61b1402381dd089e0ae2023c58500760c5409980988047003c0018da1053e008a01dc00f000600ec05282f08037000c02e8005019202a402a80ec802b016c02e8005019203b43a7870e801b0054006805d0036015a00ac2ed00ad00360078003001a022c06e80db04e2139c0798091002a1c1c270805b0936138c00280a30b0603ec034848300ca011c04780e2808f000c06e84e100b6126c023850100a235fa006c583001a138c002805900ab06d4640862b0c4a1ab463a826f0119003600780b909c60014068800d00d1005600780b309c60014070826f002a129c04940158166038400184e30cea003c270805b0a66005404380cd019e15fc13780f9024e30442ca84750e2218c43208195031e0a8c5dc8055080a188200ac26f000619d424d81f30b060052070c00309c619d400780fc8167003c00180dd017203842d680b280b3016405940fd81b60374045871b01bd03ee2d385ab0a02068207cc08b0e96024a070c4e3000902b60568c1501c1035e2e1805d81ae000c0b8805d039503de2718289000903d659689a0812b2cb404a4005965a001203dcb2d00f5012e596804a80332cb400c4073965a01ca056cb2d015901465968050810f2cb4043405f965a017a02dcb2d00b5039e59680e680df2cb403740f3965a2182029cb2d00a50176596805c80f32cb403c40f1965a06da061cb2d018503be59689be81db2cb438240eb965a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20796 : (runProg 6 (evenMask 217) (s20796,get4 s20796 0) p20796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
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
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h61 h64 h76 h84 h94 h107 h108 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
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
  have good : Claims4 f s20796 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5469 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1070,Z6890,Z1070,Z1070⟩,(R u71 Z2023 71),Z3458⟩,⟨⟨Z247,(R Z5658 u100 100),Z247,Z247⟩,⟨(R u121 Z1279 121),Z7077,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2427 u43 43),Z3733⟩,⟨⟨(R u65 Z431 65),(R (R Z5848 u112 112) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1574,Z7243,Z1574,Z1574⟩,Z2825,(R Z4287 u112 112)⟩,⟨⟨(R u71 Z742 71),Z6774,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1768,(R Z7591 u28 28),Z1768,Z1768⟩,(R u121 Z3055 121),(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5516,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 Z1119 94),Z6920,(R u94 Z1119 94),(R u94 Z1119 94)⟩,Z2059,Z3547⟩,⟨⟨(R u7 Z316 7),(R (R Z5689 u100 100) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1363 u28 28),Z7111,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2541 121),Z3780⟩,⟨⟨(R u76 Z574 76),Z6141,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1601,Z7300,Z1601,Z1601⟩,Z2860,(R Z4442 u112 112)⟩,⟨⟨(R u1 Z817 1),Z6801,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,(R Z7747 u28 28),Z1888,Z1888⟩,Z3254,(R (R Z5353 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5571 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1167 71),Z6975,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2161 u46 46),Z3596⟩,⟨⟨(R u71 Z333 71),(R (R Z5715 u106 106) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u76 Z1426 76),Z7146,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2613,Z3839⟩,⟨⟨Z618,Z6720,Z618,Z618⟩,⟨Z1640,Z7402,Z1640,Z1640⟩,Z2914,(R Z4644 u124 124)⟩,⟨⟨Z932,Z6831,Z932,Z932⟩,(R (R Z1945 u46 46) u54 54),Z3331,Z5404⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5612 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1222,Z7052,Z1222,Z1222⟩,(R (R Z2316 u46 46) u61 61),Z3656⟩,⟨⟨(R u71 Z365 71),(R Z5778 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1487,(R Z7192 u28 28),Z1487,Z1487⟩,(R u116 (R u84 Z2699 84) 116),Z3878⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z6741,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z7448 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2957 121),(R Z5212 u106 106)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z6855,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u7 Z1987 7),Z3384,(R Z5431 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5492 u112 112) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1075,Z6894,Z1075,Z1075⟩,Z2041,Z3498⟩,⟨⟨(R Z294 u78 78),(R (R Z5666 u100 100) u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1310 u28 28) u30 30),Z7090,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R Z2451 u112 112),Z3739⟩,⟨⟨(R u76 Z469 76),(R Z5858 u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1583,(R Z7252 u28 28),Z1583,Z1583⟩,Z2830,(R Z4322 u100 100)⟩,⟨⟨(R u71 Z749 71),Z6782,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1791 u43 43),(R Z7647 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u121 Z3059 121),(R Z5312 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5526 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1135 7),Z6925,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2079 u100 100),Z3566⟩,⟨⟨(R u71 Z320 71),(R Z5695 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1372,Z7122,Z1372,Z1372⟩,(R u121 Z2548 121),Z3803⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z6321,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1605,Z7336,Z1605,Z1605⟩,Z2872,(R (R Z4476 u100 100) u106 106)⟩,⟨⟨(R u65 Z851 65),Z6809,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,(R Z7754 u28 28),Z1897,Z1897⟩,(R (R Z3259 u125 125) u128 128),(R Z5371 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5580,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),(R Z6992 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u108 (R u107 Z2219 107) 108),Z3614⟩,⟨⟨(R u7 Z337 7),Z5738,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z7153,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u116 Z2646 116),Z3860⟩,⟨⟨(R Z646 u78 78),Z6725,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1663 1),Z7412,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2935 57),(R Z4662 u112 112)⟩,⟨⟨(R Z942 u20 20),Z6838,(R Z942 u20 20),(R Z942 u20 20)⟩,Z1951,Z3341,(R Z5410 u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5636 u112 112) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1232,Z7059,Z1232,Z1232⟩,Z2332,Z3668⟩,⟨⟨(R u71 Z370 71),(R (R Z5784 u106 106) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7207,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2735,Z3882⟩,⟨⟨(R u7 Z713 7),Z6747,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,Z7462,Z1724,Z1724⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5243⟩,⟨⟨(R u84 Z1013 84),Z6862,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u7 Z1995 7),Z3390,(R Z5441 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5501 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1082,Z6900,Z1082,Z1082⟩,Z2047,Z3505⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5670 u100 100) u106 106) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u94 Z1319 94),Z7099,(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R (R Z2478 u46 46) u64 64),Z3759⟩,⟨⟨(R Z514 u12 12),(R Z5866 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1588,Z7265,Z1588,Z1588⟩,Z2850,Z4372⟩,⟨⟨(R u14 Z772 14),Z6786,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1819,(R Z7689 u28 28),Z1819,Z1819⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),Z5323⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5531 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1143 7),(R Z6936 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2089 57),Z3574⟩,⟨⟨(R u71 Z325 71),(R (R Z5700 u100 100) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1389,(R Z7129 u28 28),Z1389,Z1389⟩,Z2560,Z3823⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z6581,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7356 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2877,(R Z4491 u100 100)⟩,⟨⟨Z859,Z6813,Z859,Z859⟩,⟨Z1903,Z7777,Z1903,Z1903⟩,Z3317,(R (R Z5380 u106 106) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5590 u100 100),Z88,Z88⟩,⟨Z1198,Z7002,Z1198,Z1198⟩,(R u108 (R u107 Z2223 107) 108),Z3619⟩,⟨⟨(R u7 Z341 7),(R (R Z5766 u106 106) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7164,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2652,Z3864⟩,⟨⟨Z651,Z6732,Z651,Z651⟩,⟨(R u1 Z1675 1),Z7418,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z2940 57),(R Z4688 u124 124)⟩,⟨⟨(R u84 Z952 84),(R Z6842 u28 28),(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R Z1971 u110 110) u118 118),Z3355,(R Z5415 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5642,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),Z7069,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2345 u110 110) u125 125),Z3689⟩,⟨⟨(R u1 Z392 1),(R (R Z5821 u112 112) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u94 (R Z1547 u78 78) 94),Z7219,(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,Z2757,Z3931⟩,⟨⟨(R u7 Z720 7),Z6756,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,Z7474,Z1744,Z1744⟩,(R u62 (R u57 Z2972 57) 62),(R Z5266 u124 124)⟩,⟨⟨Z1023,Z6869,Z1023,Z1023⟩,(R u71 Z2010 71),Z3427,(R Z5448 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5508 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 Z1107 94),(R Z6907 u28 28),(R u94 Z1107 94),(R u94 Z1107 94)⟩,Z2052,Z3524⟩,⟨⟨(R u7 Z309 7),(R Z5682 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1341,Z7106,Z1341,Z1341⟩,(R u57 Z2512 57),Z3764⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5872 u124 124),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1595,Z7294,Z1595,Z1595⟩,Z2855,(R Z4396 u112 112)⟩,⟨⟨(R u76 Z790 76),Z6792,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z7735 u28 28),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3231,(R Z5338 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5549 u106 106) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1158 71),Z6940,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2126 121),Z3591⟩,⟨⟨(R u71 Z329 71),(R (R Z5707 u100 100) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1393,(R Z7136 u28 28),Z1393,Z1393⟩,(R (R Z2586 u52 52) u54 54),Z3829⟩,⟨⟨(R u76 Z593 76),Z6715,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u94 Z1633 94),Z7378,(R u94 Z1633 94),(R u94 Z1633 94)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4548 u124 124)⟩,⟨⟨(R Z888 u20 20),Z6822,(R Z888 u20 20),(R Z888 u20 20)⟩,Z1921,Z3322,(R Z5397 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5597 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1207 u20 20),Z7046,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u107 Z2233 107),Z3645⟩,⟨⟨(R u71 Z361 71),(R Z5774 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 Z1476 94),Z7183,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2659,Z3874⟩,⟨⟨(R u14 Z663 14),Z6737,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1695 65),Z7439,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2947 57),(R Z4722 u124 124)⟩,⟨⟨(R u84 Z1001 84),Z6848,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R (R Z1976 u110 110) u118 118),Z3373,(R Z5424 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5650 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1271 121),Z7073,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2404,Z3710⟩,⟨⟨(R u65 Z422 65),(R Z5835 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1556,Z7230,Z1556,Z1556⟩,(R (R Z2767 u118 118) u125 125),Z4260⟩,⟨⟨(R u71 Z733 71),(R Z6769 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1761 u100 100),Z7570,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z3022 57),(R (R Z5275 u106 106) u124 124)⟩,⟨⟨Z1044,Z6886,Z1044,Z1044⟩,(R u71 Z2018 71),Z3445,(R Z5462 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5471 u106 106) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1072,(R Z6891 u28 28),Z1072,Z1072⟩,Z2030,Z3471⟩,⟨⟨(R u14 Z267 14),(R Z5660 u100 100),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u121 Z1280 121),Z7081,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u107 Z2439 107),Z3735⟩,⟨⟨Z436,(R (R Z5850 u112 112) u124 124),Z436,Z436⟩,⟨Z1578,(R Z7249 u28 28),Z1578,Z1578⟩,Z2826,(R Z4307 u124 124)⟩,⟨⟨(R u71 Z745 71),Z6779,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1771,(R Z7592 u28 28),Z1771,Z1771⟩,(R u121 (R u107 Z3056 107) 121),Z5303⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5519 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1125 u118 118),(R Z6922 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2072,Z3550⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1364 u28 28),Z7113,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2542 121),Z3782⟩,⟨⟨(R u76 Z575 76),Z6233,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1602,Z7313,Z1602,Z1602⟩,Z2862,(R (R Z4473 u100 100) u106 106)⟩,⟨⟨(R u1 Z823 1),Z6806,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R Z7749 u28 28),Z1893,Z1893⟩,Z3256,(R Z5357 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5575 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1169 71),Z6976,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2162 u44 44) u46 46),Z3609⟩,⟨⟨Z334,(R Z5716 u106 106),Z334,Z334⟩,⟨(R u84 (R u76 Z1428 76) 84),Z7147,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2632,Z3854⟩,⟨⟨Z625,(R Z6721 u28 28),Z625,Z625⟩,⟨(R u94 Z1646 94),Z7403,(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R u116 Z2923 116),Z4648⟩,⟨⟨Z935,Z6832,Z935,Z935⟩,(R (R Z1948 u46 46) u54 54),Z3333,(R Z5406 u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5615 u106 106) u124 124),Z141,Z141⟩,⟨(R u84 Z1225 84),Z7055,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2318 u46 46) u61 61),Z3661⟩,⟨⟨(R u71 Z367 71),(R Z5779 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1499 u125 125),Z7194,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u116 (R u84 Z2705 84) 116),Z3879⟩,⟨⟨Z705,Z6742,Z705,Z705⟩,⟨Z1712,Z7453,Z1712,Z1712⟩,(R u121 Z2961 121),(R Z5220 u124 124)⟩,⟨⟨(R u84 Z1010 84),Z6857,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u7 Z1990 7),Z3385,(R Z5433 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5493 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,Z6895,Z1076,Z1076⟩,Z2042,Z3500⟩,⟨⟨(R Z295 u78 78),(R (R Z5667 u100 100) u106 106),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1311 u28 28) u30 30),Z7095,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2463,Z3754⟩,⟨⟨(R u76 Z480 76),(R Z5860 u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1584,(R Z7256 u28 28),Z1584,Z1584⟩,Z2836,Z4340⟩,⟨⟨(R u71 Z751 71),(R Z6783 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1802 107),Z7655,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u121 (R u107 Z3060 107) 121),(R Z5317 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5527 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1137 7),Z6932,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2081 u100 100) u112 112),Z3568⟩,⟨⟨(R u71 Z321 71),(R (R Z5696 u100 100) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1374,Z7123,Z1374,Z1374⟩,(R u121 Z2550 121),Z3805⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z6457,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1606,(R Z7343 u28 28),Z1606,Z1606⟩,Z2873,(R Z4482 u100 100)⟩,⟨⟨(R u65 Z853 65),Z6810,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,(R Z7760 u28 28),Z1899,Z1899⟩,(R (R Z3260 u125 125) u128 128),(R Z5376 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5584 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1175 71),(R Z6993 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u108 (R u107 Z2220 107) 108),Z3615⟩,⟨⟨(R u7 Z338 7),(R Z5741 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1447,Z7157,Z1447,Z1447⟩,(R u116 Z2647 116),Z3861⟩,⟨⟨(R Z647 u78 78),Z6726,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1666 1),(R Z7413 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2936 57),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨Z943,(R Z6839 u28 28),Z943,Z943⟩,Z1954,Z3351,Z5411⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5637 u112 112),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1235,Z7060,Z1235,Z1235⟩,Z2336,Z3670⟩,⟨⟨Z386,(R Z5785 u106 106),Z386,Z386⟩,⟨(R u126 (R u94 Z1539 94) 126),Z7208,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,(R (R Z2740 u54 54) u61 61),Z3886⟩,⟨⟨(R u7 Z714 7),Z6748,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,Z7463,Z1726,Z1726⟩,(R u62 (R u57 Z2966 57) 62),(R Z5245 u124 124)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z6863,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u7 Z1996 7),Z3422,(R (R Z5444 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5502,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,Z6902,Z1088,Z1088⟩,Z2048,Z3506⟩,⟨⟨(R u7 Z305 7),(R (R Z5671 u100 100) u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u94 Z1320 94),Z7100,(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3760⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5868 u124 124),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1589,Z7271,Z1589,Z1589⟩,Z2852,(R Z4384 u106 106)⟩,⟨⟨(R u14 Z774 14),Z6787,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1822,(R Z7690 u28 28),Z1822,Z1822⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z5325 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5540 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1146 7),Z6937,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 (R u107 Z2121 107) 121),Z3575⟩,⟨⟨(R u71 Z326 71),(R Z5701 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1390,(R Z7130 u28 28),Z1390,Z1390⟩,(R (R Z2581 u52 52) u54 54),Z3824⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z6597,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7357 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2878,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨Z864,Z6817,Z864,Z864⟩,⟨Z1905,Z7790,Z1905,Z1905⟩,Z3318,(R Z5381 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5592 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1202,Z7040,Z1202,Z1202⟩,(R u108 (R u107 Z2224 107) 108),Z3620⟩,⟨⟨(R u7 Z342 7),(R (R Z5768 u106 106) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7166,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2655,Z3866⟩,⟨⟨(R u14 Z653 14),Z6733,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u65 Z1689 65),Z7427,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2941 57),(R Z4702 u124 124)⟩,⟨⟨Z969,(R Z6843 u28 28),Z969,Z969⟩,(R Z1973 u118 118),Z3357,(R Z5417 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5645 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1265 121),Z7070,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2346 u110 110) u125 125),Z3690⟩,⟨⟨(R u1 Z398 1),(R Z5826 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z7220,Z1553,Z1553⟩,Z2758,(R Z3947 u112 112)⟩,⟨⟨(R u7 Z722 7),Z6757,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R Z7523 u28 28),Z1757,Z1757⟩,Z3018,(R Z5271 u106 106)⟩,⟨⟨Z1032,Z6873,Z1032,Z1032⟩,(R u71 Z2012 71),Z3428,(R Z5449 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5509 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z6910,Z1108,Z1108⟩,Z2053,Z3531⟩,⟨⟨(R u7 Z312 7),(R (R Z5685 u100 100) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1355,Z7107,Z1355,Z1355⟩,(R u57 Z2518 57),Z3775⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5957,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1597,(R Z7297 u28 28),Z1597,Z1597⟩,Z2856,Z4408⟩,⟨⟨(R u76 Z801 76),Z6795,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1871,(R Z7736 u28 28),Z1871,Z1871⟩,(R (R Z3232 u61 61) u64 64),(R Z5340 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5550 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1161 71),Z6941,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2128 121),Z3593⟩,⟨⟨(R u71 Z330 71),(R Z5711 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1422 84),Z7138,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u116 Z2589 116),Z3830⟩,⟨⟨Z599,Z6716,Z599,Z599⟩,⟨(R u94 Z1635 94),Z7398,(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨(R u84 Z892 84),Z6824,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1923,Z3326,(R Z5398 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5606 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1213 84),Z7047,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u107 Z2241 107),Z3647⟩,⟨⟨(R u71 Z362 71),(R Z5775 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1478 94),Z7188,(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2665,Z3875⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R Z6738 u28 28),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R Z7444 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R u57 Z2948 57) u61 61),(R Z4724 u124 124)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z6849,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z1977,Z3375,Z5425⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5652 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1274 121),Z7074,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2423 u43 43),Z3712⟩,⟨⟨(R u65 Z424 65),(R Z5837 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1557,(R Z7238 u28 28),Z1557,Z1557⟩,(R (R Z2769 u118 118) u125 125),(R Z4266 u100 100)⟩,⟨⟨(R u71 Z736 71),Z6771,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7588 u28 28),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u57 Z3029 57),(R Z5276 u106 106)⟩,⟨⟨Z1046,Z6887,Z1046,Z1046⟩,(R u71 Z2019 71),Z3451,(R (R Z5466 u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5472 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1073,Z6892,Z1073,Z1073⟩,Z2035,Z3472⟩,⟨⟨Z270,(R (R Z5661 u100 100) u124 124),Z270,Z270⟩,⟨Z1282,Z7087,Z1282,Z1282⟩,(R u107 Z2444 107),Z3737⟩,⟨⟨Z440,(R (R Z5852 u112 112) u124 124),Z440,Z440⟩,⟨Z1579,(R Z7250 u28 28),Z1579,Z1579⟩,Z2827,(R Z4308 u124 124)⟩,⟨⟨(R u71 Z746 71),Z6780,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u43 43),(R Z7644 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 Z3057 121),(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5522 u100 100) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,Z6923,Z1129,Z1129⟩,(R (R Z2077 u100 100) u112 112),Z3563⟩,⟨⟨(R u71 Z318 71),(R Z5693 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1368,Z7120,Z1368,Z1368⟩,(R u121 Z2544 121),Z3783⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z6257,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1603,(R Z7322 u28 28),Z1603,Z1603⟩,Z2865,(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u65 Z843 65),Z6807,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,(R Z7751 u28 28),Z1894,Z1894⟩,Z3257,(R (R Z5361 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5576,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1171 71),(R Z6982 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u108 (R u107 Z2216 107) 108),Z3611⟩,⟨⟨(R u7 Z335 7),(R Z5730 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u76 Z1432 76),Z7151,(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u116 Z2642 116),Z3858⟩,⟨⟨Z641,Z6723,Z641,Z641⟩,⟨(R Z1657 u128 128),Z7404,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R Z2928 u118 118) u128 128),(R Z4650 u112 112)⟩,⟨⟨(R Z938 u20 20),Z6833,(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R Z1949 u46 46) u54 54),Z3335,Z5407⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5616 u106 106),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1227 84),Z7057,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R Z2319 u46 46) u61 61),Z3663⟩,⟨⟨(R u71 Z368 71),(R (R Z5781 u106 106) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z7195,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R (R u116 (R Z2713 u100 100) 116) u124 124),Z3880⟩,⟨⟨(R u7 Z707 7),Z6743,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1718,Z7454,Z1718,Z1718⟩,(R u121 Z2962 121),(R Z5233 u124 124)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z6858,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u7 Z1992 7),Z3386,Z5437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5497 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1077,Z6896,Z1077,Z1077⟩,Z2044,Z3501⟩,⟨⟨(R Z297 u78 78),(R (R Z5668 u100 100) u106 106),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1312 u28 28),Z7096,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3756⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5862 u124 124),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1585,Z7257,Z1585,Z1585⟩,Z2848,(R Z4342 u112 112)⟩,⟨⟨Z758,Z6784,Z758,Z758⟩,⟨(R u107 Z1805 107),Z7660,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z5320 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5528 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1139 7),Z6933,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2082 u100 100) u112 112),Z3569⟩,⟨⟨(R u71 Z322 71),(R Z5697 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1386,Z7127,Z1386,Z1386⟩,(R u121 Z2551 121),Z3806⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z6489,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1614,(R Z7353 u28 28),Z1614,Z1614⟩,Z2874,(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u65 Z854 65),Z6811,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1900,Z7769,Z1900,Z1900⟩,(R (R Z3261 u125 125) u128 128),(R Z5377 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5586 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,(R Z6994 u28 28),Z1182,Z1182⟩,(R u108 (R u107 Z2221 107) 108),Z3616⟩,⟨⟨(R u7 Z339 7),(R Z5748 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1461,Z7158,Z1461,Z1461⟩,(R u116 Z2649 116),Z3862⟩,⟨⟨(R Z649 u78 78),Z6730,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u1 Z1672 1),Z7415,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2937 57),(R (R Z4668 u112 112) u124 124)⟩,⟨⟨(R u84 Z945 84),(R Z6840 u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1957,Z3352,(R Z5413 u124 124)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5639,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u57 Z1239 57),Z7061,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2342 u110 110) u125 125),Z3675⟩,⟨⟨Z387,(R (R Z5786 u106 106) u124 124),Z387,Z387⟩,⟨(R u126 (R u94 Z1541 94) 126),Z7210,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,(R (R Z2741 u54 54) u61 61),Z3915⟩,⟨⟨(R u7 Z716 7),Z6749,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,Z7467,Z1729,Z1729⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z5248 u100 100) u106 106)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z6866,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u7 Z1997 7),Z3424,(R Z5446 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5504 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6903,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2049,Z3517⟩,⟨⟨(R u7 Z306 7),(R (R Z5680 u100 100) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u94 Z1331 94),Z7101,(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2507,Z3762⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z5869 u124 124),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1592,Z7275,Z1592,Z1592⟩,Z2853,Z4392⟩,⟨⟨Z778,Z6788,Z778,Z778⟩,⟨Z1825,(R Z7692 u28 28),Z1825,Z1825⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z5328 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5544 u106 106) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1148 7),Z6938,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 (R u107 Z2123 107) 121),Z3579⟩,⟨⟨(R u71 Z327 71),(R (R Z5703 u100 100) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1391,(R Z7131 u28 28),Z1391,Z1391⟩,(R (R Z2582 u52 52) u54 54),Z3825⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z6713,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R (R Z1631 u28 28) u64 64),Z7370,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2888,(R (R Z4508 u100 100) u124 124)⟩,⟨⟨Z882,(R Z6819 u28 28),Z882,Z882⟩,Z1914,Z3319,Z5391⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5593 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1203 u20 20),Z7041,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u108 (R u107 Z2225 107) 108),Z3642⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7178 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2657,Z3868⟩,⟨⟨(R u14 Z654 14),Z6734,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u65 Z1692 65),Z7436,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2945 57),(R Z4704 u124 124)⟩,⟨⟨(R u84 Z998 84),(R Z6845 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R Z1974 u110 110) u118 118),Z3359,(R Z5419 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5646,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1268 121),Z7071,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2347 u125 125),Z3696⟩,⟨⟨(R u65 Z418 65),(R Z5830 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,Z7222,Z1554,Z1554⟩,Z2761,Z4238⟩,⟨⟨(R u7 Z723 7),Z6764,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z7524 u28 28),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u57 Z3019 57),(R Z5272 u106 106)⟩,⟨⟨Z1038,Z6884,Z1038,Z1038⟩,(R u71 Z2013 71),Z3430,(R (R Z5452 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5511 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 Z1110 94),Z6912,(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2054,Z3545⟩,⟨⟨(R u7 Z314 7),(R (R Z5687 u100 100) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,(R Z7108 u28 28),Z1358,Z1358⟩,(R u121 Z2535 121),Z3776⟩,⟨⟨(R u107 Z535 107),(R Z5989 u28 28),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1598,Z7298,Z1598,Z1598⟩,Z2858,(R Z4416 u124 124)⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z6796 u28 28),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1879,(R Z7741 u28 28),Z1879,Z1879⟩,(R (R Z3233 u61 61) u64 64),(R Z5345 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5564 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1163 71),(R Z6949 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2157 u44 44) u46 46),Z3594⟩,⟨⟨(R u71 Z331 71),(R Z5712 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1423 76),Z7140,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u116 Z2602 116),Z3833⟩,⟨⟨(R u14 Z609 14),Z6718,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1637,Z7399,Z1637,Z1637⟩,(R u116 Z2910 116),(R (R Z4583 u106 106) u124 124)⟩,⟨⟨(R u84 Z904 84),(R Z6829 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1924,Z3327,(R (R Z5401 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5610 u106 106) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1215 84),Z7048,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2295,Z3649⟩,⟨⟨(R u71 Z363 71),(R Z5776 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1481 94),Z7189,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u116 Z2693 116),Z3876⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z6739,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z7445 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2955 121),(R Z4732 u124 124)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z6850,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u7 Z1984 7),Z3378,Z5426⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5655 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),Z7075,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2425,Z3713⟩,⟨⟨(R u65 Z428 65),(R (R Z5841 u112 112) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1560,Z7240,Z1560,Z1560⟩,(R (R Z2770 u118 118) u125 125),(R Z4285 u112 112)⟩,⟨⟨(R u71 Z739 71),Z6772,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z7589 u28 28),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,(R u57 Z3031 57),(R Z5290 u124 124)⟩,⟨⟨Z1049,Z6888,Z1049,Z1049⟩,(R u71 Z2021 71),Z3454,(R Z5467 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5486 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1074,Z6893,Z1074,Z1074⟩,Z2036,Z3489⟩,⟨⟨Z286,(R (R Z5664 u100 100) u106 106),Z286,Z286⟩,⟨Z1288,Z7088,Z1288,Z1288⟩,(R u107 Z2446 107),Z3738⟩,⟨⟨(R u14 Z459 14),(R Z5855 u124 124),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1580,(R Z7251 u28 28),Z1580,Z1580⟩,Z2828,Z4316⟩,⟨⟨(R u71 Z748 71),Z6781,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,(R Z7645 u28 28),Z1788,Z1788⟩,(R u121 (R u107 Z3058 107) 121),(R Z5310 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5524 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1132 7),Z6924,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2078 u100 100) u112 112),Z3564⟩,⟨⟨(R u71 Z319 71),(R Z5694 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1369,Z7121,Z1369,Z1369⟩,(R u121 Z2547 121),Z3801⟩,⟨⟨(R u76 Z578 76),Z6313,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1604,Z7325,Z1604,Z1604⟩,Z2866,(R (R Z4475 u100 100) u106 106)⟩,⟨⟨(R u65 Z849 65),(R Z6808 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,(R Z7753 u28 28),Z1895,Z1895⟩,(R (R Z3258 u125 125) u128 128),(R Z5362 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5579 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1172 71),Z6985,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u108 (R u107 Z2217 107) 108),Z3613⟩,⟨⟨(R u7 Z336 7),(R (R Z5736 u112 112) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z7152,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u116 Z2645 116),Z3859⟩,⟨⟨Z644,Z6724,Z644,Z644⟩,⟨Z1659,Z7406,Z1659,Z1659⟩,(R u57 Z2933 57),(R Z4654 u112 112)⟩,⟨⟨(R Z940 u20 20),Z6834,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z1950 u46 46) u54 54),Z3339,Z5408⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5630 u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1228,(R Z7058 u28 28),Z1228,Z1228⟩,(R (R Z2320 u46 46) u61 61),Z3665⟩,⟨⟨(R u71 Z369 71),(R Z5782 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7197,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2719,Z3881⟩,⟨⟨(R u7 Z710 7),Z6745,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,Z7461,Z1723,Z1723⟩,(R u121 Z2963 121),(R Z5237 u106 106)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z6860,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u7 Z1993 7),Z3388,Z5438⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5498,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,Z6898,Z1079,Z1079⟩,Z2046,Z3503⟩,⟨⟨(R Z298 u78 78),(R (R Z5669 u100 100) u106 106),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7097 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3757⟩,⟨⟨Z493,(R Z5864 u124 124),Z493,Z493⟩,⟨Z1586,Z7258,Z1586,Z1586⟩,Z2849,(R Z4364 u124 124)⟩,⟨⟨Z768,Z6785,Z768,Z768⟩,⟨(R Z1814 u100 100),Z7666,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z5321⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5530 u100 100) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1141 7),Z6935,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2083,Z3570⟩,⟨⟨(R u71 Z324 71),(R Z5698 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1388,(R Z7128 u28 28),Z1388,Z1388⟩,Z2556,Z3818⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z6565 u28 28),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7355 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2876,(R Z4489 u100 100)⟩,⟨⟨(R u65 Z856 65),Z6812,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,Z7771,Z1902,Z1902⟩,(R Z3263 u125 125),(R Z5378 u106 106)⟩⟩,⟨⟨⟨Z87,(R (R Z5588 u100 100) u106 106),Z87,Z87⟩,⟨Z1197,(R Z6996 u28 28),Z1197,Z1197⟩,(R u108 (R u107 Z2222 107) 108),Z3618⟩,⟨⟨(R u7 Z340 7),(R Z5750 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1464,Z7162,Z1464,Z1464⟩,Z2651,Z3863⟩,⟨⟨(R Z650 u78 78),Z6731,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u1 Z1674 1),Z7416,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z2939 57),(R Z4670 u112 112)⟩,⟨⟨(R u84 Z948 84),(R Z6841 u28 28),(R u84 Z948 84),(R u84 Z948 84)⟩,Z1963,Z3353,Z5414⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5641 u124 124),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u57 Z1242 57),Z7063,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2344 u110 110) u125 125),Z3677⟩,⟨⟨(R u1 Z389 1),(R (R Z5788 u106 106) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z7217 u28 28),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R (R Z2744 u54 54) u61 61),(R Z3927 u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z6754 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1731,Z7471,Z1731,Z1731⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z5256 u100 100) u124 124)⟩,⟨⟨(R u84 Z1017 84),Z6868,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u71 Z2007 71),Z3425,(R (R Z5447 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5506 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1103,Z6904,Z1103,Z1103⟩,Z2050,Z3519⟩,⟨⟨(R u7 Z308 7),(R Z5681 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1338 u122 122),Z7102,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u57 Z2509 57),Z3763⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5871 u124 124),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1594,Z7293,Z1594,Z1594⟩,Z2854,(R Z4394 u112 112)⟩,⟨⟨(R Z783 u12 12),Z6790,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1831,(R Z7734 u28 28),Z1831,Z1831⟩,Z3211,(R Z5333 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5545 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1149 7),Z6939,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 (R u107 Z2125 107) 121),Z3589⟩,⟨⟨(R u71 Z328 71),(R (R Z5705 u100 100) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1392,(R Z7132 u28 28),Z1392,Z1392⟩,(R Z2585 u54 54),Z3827⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z6714,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7377,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4510 u100 100)⟩,⟨⟨(R Z887 u20 20),Z6821,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1919,Z3321,(R Z5395 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5596 u100 100) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u20 20),Z7045,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u107 Z2226 107),Z3644⟩,⟨⟨(R u7 Z344 7),(R (R Z5773 u106 106) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1475 94),Z7181,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2658,Z3873⟩,⟨⟨(R u14 Z657 14),Z6735,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1694 65),Z7437,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2946 57),(R Z4716 u124 124)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z6847 u28 28),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R (R Z1975 u110 110) u118 118),Z3372,(R Z5421 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5648 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1270 121),(R Z7072 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2401,Z3708⟩,⟨⟨(R u65 Z421 65),(R Z5833 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1555,(R Z7228 u28 28),Z1555,Z1555⟩,(R (R Z2766 u118 118) u125 125),(R Z4248 u124 124)⟩,⟨⟨(R u7 Z725 7),Z6766,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z7526 u28 28),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u57 Z3020 57),(R Z5273 u106 106)⟩,⟨⟨Z1041,Z6885,Z1041,Z1041⟩,(R u71 Z2016 71),Z3443,(R Z5453 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5515,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u94 Z1116 94),Z6916,(R u94 Z1116 94),(R u94 Z1116 94)⟩,Z2055,Z3546⟩,⟨⟨(R u7 Z315 7),(R (R Z5688 u100 100) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1361,Z7110,Z1361,Z1361⟩,(R u121 Z2538 121),Z3778⟩,⟨⟨(R u76 Z573 76),Z6029,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1600,Z7299,Z1600,Z1600⟩,Z2859,(R Z4422 u100 100)⟩,⟨⟨(R u1 Z814 1),Z6797,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,(R Z7743 u28 28),Z1885,Z1885⟩,(R (R Z3234 u61 61) u64 64),(R Z5350 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5570 u112 112) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1165 71),Z6964,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2159 u44 44) u46 46),Z3595⟩,⟨⟨(R u71 Z332 71),(R Z5714 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1425 84),Z7145,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R Z2611 u118 118) u122 122),Z3837⟩,⟨⟨Z615,Z6719,Z615,Z615⟩,⟨Z1638,Z7400,Z1638,Z1638⟩,(R u116 Z2911 116),(R (R Z4584 u106 106) u124 124)⟩,⟨⟨(R u84 Z905 84),Z6830,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1925,Z3328,Z5403⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5611 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1220 84),Z7050,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2310,Z3651⟩,⟨⟨(R u71 Z364 71),(R (R Z5777 u106 106) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1485,Z7191,Z1485,Z1485⟩,(R u116 (R u84 Z2696 84) 116),Z3877⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z6740,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z7446 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2956 121),(R Z5206 u124 124)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z6851,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u7 Z1986 7),Z3382,(R Z5429 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5657 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),Z7076,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2426 u43 43),Z3715⟩,⟨⟨(R u65 Z430 65),(R (R Z5845 u112 112) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1566,Z7241,Z1566,Z1566⟩,(R Z2771 u125 125),(R Z4286 u112 112)⟩,⟨⟨(R u71 Z740 71),Z6773,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,(R Z7590 u28 28),Z1765,Z1765⟩,(R u57 Z3033 57),(R (R Z5296 u112 112) u124 124)⟩,⟨⟨Z1067,Z6889,Z1067,Z1067⟩,(R u71 Z2022 71),Z3456,(R Z5468 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20796 ok20796)
